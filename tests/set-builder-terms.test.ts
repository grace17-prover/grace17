// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Set-builders inside statements and proofs: {x ∈ A | P(x)} lifts to a
// content-named Separation definition, σ and sixteen hexadecimal digits,
// whose membership law the tactics read as they read a named set-builder's.
// The same set-builder is the same term everywhere, so two modules that lift
// it independently each define it, and the kernel and the Python, OCaml, and
// Rust checkers admit the identical definition again as a no-op, while a
// redefinition of a σ name with other content is rejected by every one.

import assert from "node:assert/strict";
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { spawnSync } from "node:child_process";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { ensureCheckerBuilt } from "./helpers/checker-build.ts";
import {
  and, app, canonical, compileSeparateKernelModule, compileSetTheoryBootstrap, createZfgFoundationKernel, createZfgKernel,
  exists, forkSurfaceEnvironment, formatFormula, isLiftedSeparation, liftSeparation, loadModuleSourceGraph, pred, replaySeparateKernelModule, v,
  type Kernel, type SeparateCompiledKernelModule, type Term,
} from "../src/index.ts";
import { buildModuleStore, createStoreKernel, loadModuleStore } from "../src/module-store.ts";
import { sha256Hex } from "../src/hash.ts";

const root = fileURLToPath(new URL("..", import.meta.url));
const library = join(root, "lib");
const python = join(root, "checkers/python/g17c_check.py");
const rust = join(root, "build/rust/g17c_check");
const ocaml = join(root, "build/ocaml/g17c_check");
const cargoAvailable = spawnSync("cargo", ["--version"], { encoding: "utf8" }).status === 0;
const ocamlAvailable = spawnSync("ocamlopt", ["-version"], { encoding: "utf8" }).status === 0;
type CheckerName = "python" | "rust" | "ocaml";
const checkers = (): CheckerName[] => {
  const names: CheckerName[] = ["python"];
  if (cargoAvailable) { ensureCheckerBuilt("rust", [join(root, "build/rust/g17check"), rust]); names.push("rust"); }
  if (ocamlAvailable) { ensureCheckerBuilt("ocaml", [join(root, "build/ocaml/g17check"), ocaml]); names.push("ocaml"); }
  return names;
};
const run = (name: CheckerName, args: readonly string[]) => name === "python"
  ? spawnSync("python3", [python, ...args], { cwd: root, encoding: "utf8", timeout: 600_000 })
  : spawnSync(name === "rust" ? rust : ocaml, [...args], { cwd: root, encoding: "utf8", timeout: 600_000 });

const source = `module SetBuilders
import Grace.Cumulus.Set
import Grace.Cumulus.Nat

theorem a (A : Set)
  shows {x ∈ A | Nonempty(x)} ⊆ A
proof
  intros y hy
  obtain ⟨yA, ne⟩ := hy
  exact yA

theorem b (A x : Set)
  requires h : x ∈ {y ∈ A | Nonempty(y)}
  shows Nonempty(x)
proof
  obtain ⟨xA, ne⟩ := h
  exact ne

theorem c (A B : Set)
  shows {x ∈ A | x ∈ B} = A ∩ B
proof
  ext x
  simp

-- Before d, whose statement simp's search would otherwise find.
theorem d_simp (k : Nat)
  shows k + 1 ∈ {n ∈ ℕ | k < n}
proof
  simp
  arith

theorem d (k : Nat)
  shows k + 1 ∈ {n ∈ ℕ | k < n}
proof
  have member : k + 1 ∈ ℕ by typecheck
  have below : k < k + 1 by arith
  exact ⟨member, below⟩

theorem e (A : Set)
  shows {x ∈ A | ∃ y, y ∈ x} ⊆ {z ∈ A | ∃ w, w ∈ z}
proof
  intros t ht
  exact ht
`;

let loaded: Kernel | undefined;
function setBuilderModule(): Kernel {
  if (loaded) return loaded;
  const kernel = createZfgKernel();
  loadModuleSourceGraph(kernel, [{ file: "SetBuilders.g17", source }], [library]);
  return loaded = kernel;
}

const short = (name: string): string => name.slice(name.lastIndexOf(".") + 1);

test("set-builders written in statements check and print back as set-builders", () => {
  const kernel = setBuilderModule();
  for (const name of ["a", "b", "c", "d", "e"]) assert.ok(kernel.theorems.has(`SetBuilders.${name}`), name);
  // Count only the sets this module lifts, not those its imports lift.
  const imported = createZfgKernel();
  loadModuleSourceGraph(imported, [{ file: "Imports.g17", source: "module Imports\nimport Grace.Cumulus.Set\nimport Grace.Cumulus.Nat\n" }], [library]);
  const before = new Set([...imported.functions.keys()].filter(isLiftedSeparation));
  const lifted = [...kernel.functions.keys()].filter(isLiftedSeparation).filter(name => !before.has(name));
  // a and b share {x ∈ A | Nonempty(x)}, and e's two sides are α-variants: four sets.
  assert.equal(lifted.length, 4, lifted.join());
  for (const name of lifted) assert.equal(kernel.definitions.get(name)?.kind, "separation");
  const printed = (name: string): string => formatFormula(kernel.theorems.get(`SetBuilders.${name}`)!, { symbol: short });
  assert.match(printed("a"), /\{x ∈ A \| Nonempty\(x\)\} ⊆ A/u);
  assert.match(printed("b"), /x ∈ \{y ∈ A \| Nonempty\(y\)\}/u);
  assert.match(printed("c"), /\{x ∈ A \| x ∈ B\} = /u);
  // The parameter k of the statement is a parameter of the lifted set.
  assert.match(printed("d"), /k \+ 1 ∈ \{n ∈ ℕ \| k < n\}/u);
  const applications: Term[] = [];
  const visit = (value: unknown): void => {
    if (!value || typeof value !== "object") return;
    const term = value as Term;
    if (term.tag === "app" && isLiftedSeparation(term.fn)) applications.push(term);
    Object.values(value).forEach(visit);
  };
  visit(kernel.theorems.get("SetBuilders.d"));
  assert.equal(applications.length, 1);
  assert.deepEqual(applications[0]!.tag === "app" && applications[0]!.args, [v("k")]);
});

test("the same set-builder lifts to the same term, α-variants included", () => {
  const kernel = setBuilderModule().fork();
  const condition = (element: string, other: string) => exists(other, pred("in", v(other), v(element)));
  const first = liftSeparation(kernel, "x", v("A"), condition("x", "y"));
  const second = liftSeparation(kernel, "z", v("A"), condition("z", "w"));
  assert.equal(first.name, second.name);
  assert.deepEqual(first.term, second.term);
  // A different bound is a different set.
  assert.notEqual(liftSeparation(kernel, "x", v("B"), condition("x", "y")).term, first.term);
  // The variable cannot occur in the bound.
  assert.throws(() => liftSeparation(kernel, "x", v("x"), condition("x", "y")), /cannot mention its variable/u);
});

test("the kernel admits an identical lifted separation again as a no-op, and nothing else", () => {
  const kernel = createZfgKernel();
  const name = `σ${"0123456789abcdef"}`;
  const condition = exists("y", and(pred("in", v("y"), v("x")), pred("in", v("y"), v("a"))));
  kernel.defineSubset(name, ["a"], "x", v("a"), condition);
  const digest = kernel.digest();
  // Identical, and α-equal under other variable names: no-ops.
  kernel.defineSubset(name, ["a"], "x", v("a"), condition);
  kernel.defineSubset(name, ["b"], "t", v("b"), exists("u", and(pred("in", v("u"), v("t")), pred("in", v("u"), v("b")))));
  assert.equal(kernel.digest(), digest);
  // Other content under the same name is a duplicate symbol.
  assert.throws(() => kernel.defineSubset(name, ["a"], "x", v("a"), exists("y", pred("in", v("x"), v("y")))), /already declared/u);
  assert.throws(() => kernel.defineSubset(name, ["a"], "x", app("singleton", v("a")), condition), /already declared/u);
  assert.throws(() => kernel.defineSubset(name, ["a", "b"], "x", v("a"), condition), /already declared/u);
  // A name not of a lifted separation is never admitted twice, even identically.
  kernel.defineSubset("ordinary", ["a"], "x", v("a"), condition);
  assert.throws(() => kernel.defineSubset("ordinary", ["a"], "x", v("a"), condition), /already declared/u);
  // Nor is a lifted lambda's name defined by Separation again.
  const lambda = `λ${"0123456789abcdef"}`;
  kernel.defineSubset(lambda, ["a"], "x", v("a"), condition);
  assert.throws(() => kernel.defineSubset(lambda, ["a"], "x", v("a"), condition), /already declared/u);
  assert.equal(kernel.digest() === digest, false);
});

// Two modules lift the same set-builder, each without the other, and a third
// imports both. Built into a module store, each artifact is compiled over its
// own closure, so the third's base replays both definitions: the second is a
// no-op in the kernel, and the Rust checker's closure check reaches the same
// environment. The Python and OCaml checkers replay a linear prefix, so the
// second and third artifacts are rebased on the modules before them and
// replayed in sequence to the same digest. A second module whose σ
// definition has other content is rejected by every checker.
test("a set-builder lifted by two modules is one definition in the kernel and every checker", () => {
  const directory = mkdtempSync(join(tmpdir(), "g17-set-builders-"));
  const sources = join(directory, "src"), store = join(directory, "store"), output = join(directory, "out");
  mkdirSync(sources); mkdirSync(output);
  writeFileSync(join(sources, "First.g17"), `module First

theorem first (A : Set)
  shows ∀ z, z ∈ {x ∈ A | ∃ y, y ∈ x} → z ∈ A
proof
  intros z hz
  obtain ⟨zA, ne⟩ := hz
  exact zA
`);
  writeFileSync(join(sources, "Second.g17"), `module Second

theorem second (A t : Set)
  requires h : t ∈ {x ∈ A | ∃ y, y ∈ x}
  shows ∃ y, y ∈ t
proof
  obtain ⟨tA, ne⟩ := h
  exact ne
`);
  writeFileSync(join(sources, "Third.g17"), `module Third
import First
import Second

theorem third (A t : Set)
  requires h : t ∈ {w ∈ A | ∃ u, u ∈ w}
  shows t ∈ A ∧ ∃ y, y ∈ t
proof
  have inA := First.first at A, t with h
  have ne := Second.second at A, t with h
  exact ⟨inA, ne⟩
`);
  const report = buildModuleStore(["Third"], { roots: [sources], store, verify: true });
  const artifact = (name: string) => report.artifacts.get(name)!;
  const [first, second, third] = ["First", "Second", "Third"].map(name => artifact(name).compiled);
  const defines = (compiled: SeparateCompiledKernelModule) => compiled.events.filter(item =>
    item.kind === "admission" && item.event.operation === "defineSubset" &&
    isLiftedSeparation((item.event.payload as { name: string }).name));
  assert.equal(defines(first!).length, 1);
  assert.equal(defines(second!).length, 1);
  assert.equal(defines(third!).length, 0, "the third module finds the set its imports define");

  // The kernel: the third module's closure, both definitions replayed.
  const { kernel } = loadModuleStore(createStoreKernel(store, "ZFG"), ["Third"], store);
  assert.ok(kernel.theorems.has("Third.third"));
  assert.equal([...kernel.functions.keys()].filter(isLiftedSeparation).length, 1);
  assert.equal(kernel.digest(), third!.resultEnvironment);

  // Rust: the store's closure, merged, to the same environment.
  const names = checkers();
  if (names.includes("rust")) {
    const closure = run("rust", [join(store, "Third.g17a"), "--foundation", join(store, "foundation.ZFG.g17f"),
      "--closure", store, "--json"]);
    assert.equal(closure.status, 0, closure.stderr);
    assert.equal(JSON.parse(closure.stdout).environment, third!.resultEnvironment);
  }

  // A linear prefix for the checkers that replay one: the bootstrap, then
  // First and Second each compiled over the bootstrap alone, Second rebased
  // on First, and Third compiled over both.
  const foundation = createZfgFoundationKernel();
  const { compiled: bootstrap, base } = compileSetTheoryBootstrap(foundation);
  const dependency = (item: SeparateCompiledKernelModule) => ({ module: item.module, digest: item.digest });
  const text = (name: string): string => readFileSync(join(sources, `${name}.g17`), "utf8");
  const compileOver = (over: Kernel, surface: Kernel, name: string, dependencies: readonly SeparateCompiledKernelModule[]) => {
    const kernel = over.fork();
    forkSurfaceEnvironment(surface, kernel);
    const checkpoint = kernel.admissionCheckpoint();
    loadModuleSourceGraph(kernel, [{ file: `${name}.g17`, source: text(name) }], []);
    return compileSeparateKernelModule(foundation, over, kernel, checkpoint, { module: name, dependencies: dependencies.map(dependency) });
  };
  const linearFirst = compileOver(base, base, "First", [bootstrap]);
  const linearSecond = compileOver(base, base, "Second", [bootstrap]);
  assert.equal(defines(linearSecond).length, 1);
  const redigest = (value: Record<string, unknown>): SeparateCompiledKernelModule => {
    const { digest: _, ...body } = value;
    return { ...body, digest: sha256Hex(canonical(body)) } as SeparateCompiledKernelModule;
  };
  const withFirst = replaySeparateKernelModule(base, linearFirst);
  const rebase = (resultEnvironment: string) => redigest({ ...linearSecond,
    dependencies: [dependency(bootstrap), dependency(linearFirst)], baseEnvironment: withFirst.digest(), resultEnvironment });
  // Second's definition is a no-op over First: the environment admits the
  // set once, and is the closure environment the store built Third over.
  const merged = replaySeparateKernelModule(withFirst, rebase(linearSecond.resultEnvironment)).digest();
  assert.equal(merged, third!.baseEnvironment);
  const rebasedSecond = rebase(merged);
  const withBoth = replaySeparateKernelModule(withFirst, rebasedSecond);
  assert.equal([...withBoth.functions.keys()].filter(isLiftedSeparation).length, 1);
  // Third reads its imports through a surface that loaded both modules.
  const surface = base.fork();
  forkSurfaceEnvironment(base, surface);
  loadModuleSourceGraph(surface, ["First", "Second"].map(name => ({ file: `${name}.g17`, source: text(name) })), []);
  assert.equal(surface.digest(), withBoth.digest());
  const linearThird = compileOver(withBoth, surface, "Third", [bootstrap, linearFirst, rebasedSecond]);
  const withThird = replaySeparateKernelModule(withBoth, linearThird);
  assert.ok(withThird.theorems.has("Third.third"));
  assert.equal(withThird.digest(), third!.resultEnvironment);

  // The second module with its σ definition's condition changed: ∃ y, x ∈ y.
  const forged = structuredClone(rebasedSecond) as unknown as { events: { kind: string; event?: { operation: string; payload: {
    condition: { body: { args: unknown[] } } } } }[] };
  const event = forged.events.find(item => item.event?.operation === "defineSubset")!.event!;
  event.payload.condition.body.args.reverse();
  const forgedSecond = redigest(forged as unknown as Record<string, unknown>);
  assert.throws(() => replaySeparateKernelModule(withFirst, forgedSecond), /already declared/u);

  const file = (name: string, value: unknown): string => {
    const path = join(output, `${name}.g17c`);
    writeFileSync(path, canonical(value));
    return path;
  };
  const files = {
    bootstrap: file("Bootstrap", bootstrap), first: file("First", linearFirst), second: file("Second", rebasedSecond),
    third: file("Third", linearThird), forged: file("Forged", forgedSecond),
  };
  const prefix = ["--foundation", "ZFG", "--dependency", files.bootstrap, "--dependency", files.first];
  for (const name of names) {
    const accepted = run(name, [files.third, ...prefix, "--dependency", files.second, "--json"]);
    assert.equal(accepted.status, 0, `${name}: ${accepted.stderr}`);
    assert.equal(JSON.parse(accepted.stdout).environment, withThird.digest(), name);
    const rejected = run(name, [files.forged, ...prefix, "--json"]);
    assert.equal(rejected.status, 1, `${name} accepted a σ name redefined with other content`);
    assert.match(rejected.stderr + rejected.stdout, /duplicate/iu, name);
  }
});

test("simp opens an inline set-builder by itself, and a named one only when it is named", () => {
  const source = (proof: string) => `module Opening
import Grace.Cumulus.Set
import Grace.Cumulus.Nat

def above (k : Nat) : Set := { n ∈ ℕ | k < n }

theorem named (k : Nat)
  shows k + 1 ∈ above(k)
proof
${proof}
`;
  const attempt = (proof: string): string => {
    try {
      loadModuleSourceGraph(createZfgKernel(), [{ file: "Opening.g17", source: source(proof) }], [library]);
      return "";
    } catch (error) { return (error as Error).message; }
  };
  // Plain simp leaves the named set closed; arith then has nothing to read.
  assert.match(attempt("  simp\n  arith"), /above\(k\)/u);
  // Named, it opens.
  assert.equal(attempt("  simp [above]\n  exact ⟨by typecheck, by arith⟩"), "");
});
