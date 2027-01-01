// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Lambdas compute: each lifted lambda's value law, ∀ ā ∀ t, t ∈ A →
// λ(ā)(t) = e[t], is registered as a computation rule, so a closed
// application inside the domain reduces and one outside it is a value. The
// certificates replay in the Python, Rust, and OCaml checkers, and two
// modules that lift the same lambda independently register its rule once.

import assert from "node:assert/strict";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { spawnSync } from "node:child_process";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { ensureCheckerBuilt } from "./helpers/checker-build.ts";
import {
  app, canonical, compileProofModule, compileSeparateKernelModule, compileSetTheoryBootstrap, compute,
  createZfgFoundationKernel, createZfgKernel, encodeProofMachineBinary, eq, exportKernelEnvironment, exportTheorem,
  forkSurfaceEnvironment, isLiftedSymbol, loadModuleGraph, loadModuleSourceGraph, nat, replaySeparateKernelModule,
  type Kernel, type SeparateCompiledKernelModule, type Term,
} from "../src/index.ts";
import { sha256Hex } from "../src/hash.ts";

const root = fileURLToPath(new URL("..", import.meta.url));
const library = join(root, "lib");
const python = { tape: join(root, "checkers/python/g17check.py"), module: join(root, "checkers/python/g17c_check.py") };
const rust = { tape: join(root, "build/rust/g17check"), module: join(root, "build/rust/g17c_check") };
const ocaml = { tape: join(root, "build/ocaml/g17check"), module: join(root, "build/ocaml/g17c_check") };
const cargoAvailable = spawnSync("cargo", ["--version"], { encoding: "utf8" }).status === 0;
const ocamlAvailable = spawnSync("ocamlopt", ["-version"], { encoding: "utf8" }).status === 0;
type CheckerName = "python" | "rust" | "ocaml";
const checkers = (): CheckerName[] => {
  const names: CheckerName[] = ["python"];
  if (cargoAvailable) { ensureCheckerBuilt("rust", [rust.tape, rust.module]); names.push("rust"); }
  if (ocamlAvailable) { ensureCheckerBuilt("ocaml", [ocaml.tape, ocaml.module]); names.push("ocaml"); }
  return names;
};
const run = (name: CheckerName, kind: "tape" | "module", args: readonly string[]) => {
  const binary = { python, rust, ocaml }[name][kind];
  return name === "python"
    ? spawnSync("python3", [binary, ...args], { cwd: root, encoding: "utf8", timeout: 600_000 })
    : spawnSync(binary, [...args], { cwd: root, encoding: "utf8", timeout: 600_000 });
};

const source = `module LambdaCompute
import Grace.Cumulus.Nat
import Grace.Cumulus.Nat.BigSum

theorem identityAtZero
  shows (k ∈ ℕ ↦ k)(0) = 0
proof
  compute

theorem additionOnPairs
  shows call2(natAddition, 1, 2) = 3
proof
  compute

theorem sumBelowOne
  shows ∑ k < 1, k = 0
proof
  compute

theorem sumUpToThree
  shows ∑ k ≤ 3, k = 6
proof
  compute
`;

let loaded: Kernel | undefined;
function lambdaModule(): Kernel {
  if (loaded) return loaded;
  const kernel = createZfgKernel();
  loadModuleSourceGraph(kernel, [{ file: "LambdaCompute.g17", source }], [library]);
  return loaded = kernel;
}

/** The lifted lambda among a compute certificate's rules, and the certificate's rule names. */
function computeRules(kernel: Kernel, theorem: string): string[] {
  const found: string[] = [];
  const visit = (value: unknown): void => {
    if (!value || typeof value !== "object") return;
    if ((value as { rule?: string }).rule === "compute") found.push(...(value as { definitions: string[] }).definitions);
    else Object.values(value).forEach(visit);
  };
  visit(kernel.theoremProofs.get(theorem) ?? kernel.theoremMachineProofs.get(theorem));
  return found;
}

test("a lambda applied inside its domain computes by its value law", () => {
  const kernel = lambdaModule();
  for (const name of ["identityAtZero", "additionOnPairs", "sumBelowOne", "sumUpToThree"]) {
    assert.equal(kernel.theorems.has(`LambdaCompute.${name}`), true, name);
  }
  // Every lifted lambda's value law is a computation rule of apply.
  const rules = (kernel.computationRules.get("apply") ?? []).map(rule => rule.theorem);
  const lifted = [...kernel.functions.keys()].filter(isLiftedSymbol);
  assert.ok(lifted.length > 0);
  for (const name of lifted) assert.ok(rules.includes(`${name}.value`), name);
  // Registered again, a lifted lambda's rule is a no-op; any other rule is a duplicate.
  const again = kernel.fork();
  const before = again.digest();
  again.registerComputationRule(`${lifted[0]}.value`);
  assert.equal(again.digest(), before);
  assert.throws(() => again.registerComputationRule("Grace.Cumulus.Set.Tuple.fst.pair"), /Duplicate computation rule/u);
  // The sum's certificate names the rules of both lambdas it reduces.
  const sum = computeRules(kernel, "LambdaCompute.sumUpToThree");
  assert.equal(sum.filter(name => isLiftedSymbol(name.split(".")[0]!)).length, 2);
});

test("a lambda applied outside its domain does not compute", () => {
  const kernel = lambdaModule();
  const identity = (kernel.computationRules.get("apply") ?? [])
    .find(rule => rule.right.tag === "var" && rule.guards[0]?.tag === "pred" &&
      rule.guards[0].args[1]?.tag === "app" && rule.guards[0].args[1].fn === "omega")!;
  assert.ok(identity, "the rule of (k ∈ ℕ ↦ k)");
  const lambda = identity.left.args[0] as Term;
  const omega = app("omega");
  // ω ∉ ω: the guard fails, so λ(ω) is a value and differs from ω.
  assert.throws(() => kernel.proveComputation(app("apply", lambda, omega), omega), /different normal forms/u);
  // A certificate that claims the rule applied is rejected: the guard is decided, never assumed.
  assert.throws(() => kernel.checkProof(compute(app("apply", lambda, omega), omega, [identity.theorem])));
  // Inside the domain the same rule computes.
  assert.equal(kernel.checkProof(compute(app("apply", lambda, nat(7)), nat(7), [identity.theorem])).tag, "eq");
  // And so in a proof: compute leaves λ(ω) standing.
  const outside = createZfgKernel();
  assert.throws(() => loadModuleSourceGraph(outside, [{ file: "Outside.g17", source: `module Outside
import Grace.Cumulus.Set.Lambda

theorem outside
  shows (k ∈ ℕ ↦ succ(k))(ℕ) = succ(ℕ)
proof
  compute
` }], [library]), /different normal forms/u);
});

test("the independent tape checkers accept the lambda computations", () => {
  const kernel = lambdaModule();
  const names = [...kernel.theorems.keys()].filter(name => name.startsWith("LambdaCompute."));
  assert.equal(names.length, 4);
  const directory = mkdtempSync(join(tmpdir(), "g17-lambda-compute-"));
  const machine = join(directory, "module.g17m");
  const environment = join(directory, "module.g17env");
  writeFileSync(machine, encodeProofMachineBinary(compileProofModule(names.map(name => exportTheorem(kernel, name)))));
  writeFileSync(environment, `${JSON.stringify(exportKernelEnvironment(kernel), null, 2)}\n`);
  for (const name of checkers()) {
    const checked = run(name, "tape", [machine, "--environment", environment]);
    assert.equal(checked.status, 0, `${name}: ${checked.stderr}`);
  }
});

// Two modules over the same library lift the same lambda and compute with
// it, each without the other, so each admits the lambda's definition, laws,
// and rule. Replayed one after the other, the second module's admissions of
// them are no-ops in every checker. A forged certificate that applies the
// rule outside the domain is rejected by every checker.
test("a lambda lifted by two modules registers its rule once, and every checker decides its guard", () => {
  const foundation = createZfgFoundationKernel();
  const { compiled: bootstrap, base } = compileSetTheoryBootstrap(foundation);
  const lib = base.fork();
  forkSurfaceEnvironment(base, lib);
  const libraryCheckpoint = lib.admissionCheckpoint();
  loadModuleGraph(lib, [join(library, "Grace/Cumulus/Set/Lambda.g17")], [library]);
  const dependency = (item: SeparateCompiledKernelModule) => ({ module: item.module, digest: item.digest });
  const lambdas = compileSeparateKernelModule(foundation, base, lib, libraryCheckpoint, {
    module: "Lambdas", dependencies: [dependency(bootstrap)],
  });
  const withLibrary = replaySeparateKernelModule(base, lambdas);
  const side = (name: string): SeparateCompiledKernelModule => {
    const kernel = withLibrary.fork();
    forkSurfaceEnvironment(lib, kernel);
    const checkpoint = kernel.admissionCheckpoint();
    loadModuleSourceGraph(kernel, [{ file: `${name}.g17`, source: `module ${name}
import Grace.Cumulus.Set.Lambda

theorem two
  shows (k ∈ ℕ ↦ succ(k))(2) = 3
proof
  compute
` }], [library]);
    return compileSeparateKernelModule(foundation, withLibrary, kernel, checkpoint, {
      module: name, dependencies: [dependency(bootstrap), dependency(lambdas)],
    });
  };
  const first = side("First");
  const second = side("Second");
  const operations = second.events.map(item => item.kind === "admission" ? item.event.operation : item.kind);
  assert.ok(operations.includes("defineReplacement") && operations.includes("registerComputationRule"), operations.join());

  // The second module, compiled without the first, replayed after it.
  const withFirst = replaySeparateKernelModule(withLibrary, first);
  const withBoth = replaySeparateKernelModule(withFirst, second);
  const rule = withBoth.computationRules.get("apply")!.map(item => item.theorem);
  assert.equal(new Set(rule).size, rule.length);
  const redigest = (value: Record<string, unknown>): SeparateCompiledKernelModule => {
    const { digest: _, ...body } = value;
    return { ...body, digest: sha256Hex(canonical(body)) } as SeparateCompiledKernelModule;
  };
  const rebased = redigest({
    ...second, dependencies: [dependency(bootstrap), dependency(lambdas), dependency(first)],
    baseEnvironment: withFirst.digest(), resultEnvironment: withBoth.digest(),
  });

  // The first module's computation, moved outside the domain: λ(ω) = succ(ω)
  // with the value law as its only rule. Only an assumed guard accepts it.
  const forged = structuredClone(first) as unknown as {
    events: { kind: string; machine: { symbols: string[]; terms: number[][]; formulas: number[][]; code: number[][] };
      statements: { name: string; statement: unknown }[] }[];
  };
  const batch = forged.events.at(-1)!;
  const { symbols, terms, formulas, code } = batch.machine;
  const computation = code.find(instruction => instruction[0] === 28)!;
  const claim = formulas[computation[1]!]!;
  const left = terms[claim[1]!]!;
  assert.equal(symbols[terms[left[3]!]![1]!], "2");
  const omega = terms.findIndex(term => term.length === 2 && term[0] === 2 && symbols[term[1]!] === "omega");
  const succ = symbols.indexOf("succ");
  assert.ok(omega >= 0 && succ >= 0);
  left[3] = omega;
  terms[claim[2]!] = [2, succ, omega];
  const theorem = batch.statements.find(item => item.name.endsWith(".two"))!;
  const lambdaTerm = (theorem.statement as { left: { args: unknown[] } }).left.args[0];
  theorem.statement = eq(app("apply", lambdaTerm as Term, app("omega")), app("succ", app("omega")));
  const outside = redigest(forged as unknown as Record<string, unknown>);
  assert.throws(() => replaySeparateKernelModule(withLibrary, outside));

  const directory = mkdtempSync(join(tmpdir(), "g17-lambda-diamond-"));
  const file = (name: string, value: unknown): string => {
    const path = join(directory, `${name}.g17c`);
    writeFileSync(path, canonical(value));
    return path;
  };
  const files = {
    bootstrap: file("Bootstrap", bootstrap), lambdas: file("Lambdas", lambdas), first: file("First", first),
    second: file("Second", rebased), outside: file("Outside", outside),
  };
  const prefix = ["--foundation", "ZFG", "--dependency", files.bootstrap, "--dependency", files.lambdas];
  for (const name of checkers()) {
    const accepted = run(name, "module", [files.second, ...prefix, "--dependency", files.first, "--json"]);
    assert.equal(accepted.status, 0, `${name}: ${accepted.stderr}`);
    assert.equal(JSON.parse(accepted.stdout).environment, withBoth.digest(), name);
    const rejected = run(name, "module", [files.outside, ...prefix, "--json"]);
    assert.equal(rejected.status, 1, `${name} accepted a computation outside the lambda's domain`);
    assert.match(rejected.stderr, /normal form|dependenc/iu, name);
  }
});
