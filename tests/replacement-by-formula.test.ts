// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// `defimage F (p) := {y | x ∈ A, R(x, y)}`: the Replacement schema by a
// formula. The obligation is functionality on A, at most one value for each
// x ∈ A; the kernel's Replacement event over F.domain, its membership law,
// and the stated law over A are checked, and the independent checkers
// replay them.

import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { ensureCheckerBuilt } from "./helpers/checker-build.ts";
import {
  compileSeparateKernelModule, compileSetTheoryBootstrap, createZfKernel, createZfgFoundationKernel,
  describeFoundation, forkSurfaceEnvironment, loadModuleGraph, loadModuleSourceGraph, theoremDependencies,
} from "../src/index.ts";
import { formatFormula } from "../src/pretty.ts";
import { shadowedProperties } from "../src/workbench.ts";

const root = fileURLToPath(new URL("..", import.meta.url));
const library = join(root, "lib");

const images = `module ImageTest
import Grace.Cumulus.Set.Basic
namespace ImageTest

defimage successors (A : Set) := {y | x ∈ A, y = x ∪ {x}}
proof
  intros x member y first y' second
  rw first
  rw second

defimage leastCovers (A F : Set) := {m | x ∈ A, m ∈ F ∧ x ⊆ m ∧ ∀ n ∈ F, x ⊆ n → m ⊆ n}
proof
  intros x member m first m' second
  obtain ⟨mF, xm, mLeast⟩ := first
  obtain ⟨m'F, xm', m'Least⟩ := second
  have forward := mLeast at m' with m'F, xm'
  have backward := m'Least at m with mF, xm
  ext z
  simp

theorem successors.self (A x : Set)
  requires member : x ∈ A
  shows x ∪ {x} ∈ successors(A)
proof
  apply successors.membership.backward
  witness x
  refine ⟨member, rfl⟩

theorem leastCovers.subset (A F : Set)
  shows leastCovers(A, F) ⊆ F
proof
  intros m member
  obtain ⟨x, _, mF, _⟩ := leastCovers.membership.forward with member
  exact mF

theorem successors.empty
  shows successors(∅) = ∅
proof
  ext y
  simp [successors]

theorem successors.shape (A y : Set)
  requires h : y ∈ successors(A)
  shows ∃ x ∈ A, y = x ∪ {x}
proof
  unfold successors at h
  exact h

end ImageTest
`;

const load = (source: string, extra: readonly { file: string; source: string }[] = []) => {
  const kernel = createZfKernel();
  const loaded = loadModuleSourceGraph(kernel, [{ file: "ImageTest.g17", source }, ...extra], ["lib"]);
  return { kernel, loaded };
};
const check = (source: string, extra: readonly { file: string; source: string }[] = []) => load(source, extra).kernel;

/** A one-definition module with the given declaration. */
const single = (declaration: string) => `module ImageTest
import Grace.Cumulus.Set.Basic
${declaration}
`;

test("defimage checks a term image and a formula image, with its laws, in ZF", () => {
  const { kernel, loaded } = load(images);
  // F.membership states the law over A in place of the kernel's law over
  // F.domain; that is the design, not a shadowed restatement.
  assert.deepEqual(shadowedProperties(kernel, loaded), []);
  const record = kernel.definitions.get("ImageTest.leastCovers");
  assert.equal(record?.kind, "replacement");
  assert.equal(kernel.definitions.get("ImageTest.leastCovers.domain")?.kind, "separation");
  // The obligation is the ZF schema's: at most one value at each x ∈ A.
  assert.equal(formatFormula(kernel.theorems.get("ImageTest.leastCovers.functional")!),
    "∀ A F, ∀ x ∈ A, ∀ m, (m ∈ F ∧ x ⊆ m ∧ ∀ n ∈ F, x ⊆ n → m ⊆ n) → " +
    "∀ m', (m' ∈ F ∧ x ⊆ m' ∧ ∀ n ∈ F, x ⊆ n → m' ⊆ n) → m = m'");
  assert.equal(formatFormula(kernel.theorems.get("ImageTest.leastCovers.membership")!),
    "∀ A, ∀ F, ∀ m, m ∈ leastCovers(A, F) ↔ ∃ x ∈ A, m ∈ F ∧ x ⊆ m ∧ ∀ n ∈ F, x ⊆ n → m ⊆ n");
  assert.equal(formatFormula(kernel.theorems.get("ImageTest.successors.functional")!),
    "∀ A, ∀ x ∈ A, ∀ y, y = union2(x, {x}) → ∀ y', y' = union2(x, {x}) → y = y'");
  for (const name of ["successors.functional", "successors.membership", "leastCovers.functional", "leastCovers.membership",
    "successors.self", "leastCovers.subset", "successors.empty", "successors.shape"]) {
    const full = `ImageTest.${name}`;
    kernel.checkProof(kernel.theoremProofs.get(full)!);
    assert.ok(theoremDependencies(kernel, full).axioms.every(axiom => !/choice/i.test(axiom)), name);
  }
});

test("the membership law opens an image in an importing module", () => {
  const user = `module ImageUse
import ImageTest
namespace ImageUse

theorem unfolded (A y : Set)
  requires h : y ∈ ImageTest.successors(A)
  shows ∃ x ∈ A, y = x ∪ {x}
proof
  unfold ImageTest.successors at h
  exact h

theorem obtained (A F m : Set)
  requires h : m ∈ ImageTest.leastCovers(A, F)
  shows ∃ x ∈ A, x ⊆ m
proof
  obtain ⟨x, member, _, covers, _⟩ := ImageTest.leastCovers.membership.forward with h
  witness x
  exact ⟨member, covers⟩

end ImageUse
`;
  const kernel = check(images, [{ file: "ImageUse.g17", source: user }]);
  assert.ok(kernel.theorems.has("ImageUse.unfolded"));
  assert.ok(kernel.theorems.has("ImageUse.obtained"));
});

test("a relation that is not functional leaves an obligation no proof discharges", () => {
  // Every subset of x relates to x: the obligation y = y' is false.
  const parts = (steps: string) => single(`defimage parts (A : Set) := {y | x ∈ A, y ⊆ x}
proof
${steps}`);
  assert.throws(() => check(parts("  intros x member y first y' second\n  ext z\n  simp")),
    /line 7: defimage parts needs a checked functionality proof: simplification did not close/);
  assert.throws(() => check(parts("  intros x member y first y' second\n  rfl")),
    /defimage parts needs a checked functionality proof/);
  assert.throws(() => check(parts("  tauto")), /defimage parts needs a checked functionality proof/);
});

test("defimage errors name the form and what is wrong", () => {
  const form = /expected `defimage F \(parameters\) := \{y \| x ∈ A, R\(x, y\)\}`/;
  assert.throws(() => check(single("defimage f (A : Set) := {y | x ∈ A, y = x}")), /the proof block is missing/);
  assert.throws(() => check(single("defimage f (A : Set) := {y | x ∈ A}\nproof\n  tauto")), form);
  assert.throws(() => check(single("defimage f (A : Set) := {y | y = A}\nproof\n  tauto")), form);
  assert.throws(() => check(single("defimage f (A : Set) := y = A\nproof\n  tauto")), form);
  assert.throws(() => check(single("defimage f (A : Set) := {y | x ∈ A, y = x}\nrequires h : A = A\nproof\n  tauto")),
    /a defimage takes no requires clauses/);
  assert.throws(() => check(single("defimage f (n : Nat) := {y | x ∈ n, y = x}\nproof\n  tauto")),
    /defimage parameters are sets/);
  assert.throws(() => check(single("defimage f (A : Set) := {A | x ∈ A, A = x}\nproof\n  tauto")),
    /the image variable A must be an identifier distinct from the parameters/);
  assert.throws(() => check(single("defimage f (A : Set) := {x | x ∈ A, x = x}\nproof\n  tauto")),
    /the input and the value of a defimage need distinct names/);
  assert.throws(() => check(single("defimage f (A : Set) := {y | x ∈ A, y = x}\nproof\n")),
    /needs a functionality proof body/);
});

test("the Python and Rust module checkers replay a defimage from the ZFG axioms", () => {
  const directory = mkdtempSync(join(tmpdir(), "g17-defimage-"));
  try {
    const file = join(directory, "ImageTest.g17");
    writeFileSync(file, images);
    const foundationKernel = createZfgFoundationKernel();
    const { compiled: compiledBootstrap, base } = compileSetTheoryBootstrap(foundationKernel);
    const completed = base.fork();
    forkSurfaceEnvironment(base, completed);
    const checkpoint = completed.admissionCheckpoint();
    loadModuleGraph(completed, [file], [library, directory]);
    const compiled = compileSeparateKernelModule(foundationKernel, base, completed, checkpoint, {
      module: "ImageTest",
      dependencies: [{ module: compiledBootstrap.module, digest: compiledBootstrap.digest }],
    });
    const receipt = join(directory, "ZFG.g17f");
    const bootstrap = join(directory, "Bootstrap.g17c");
    const artifact = join(directory, "ImageTest.g17c");
    writeFileSync(receipt, JSON.stringify(describeFoundation("ZFG")));
    writeFileSync(bootstrap, JSON.stringify(compiledBootstrap));
    writeFileSync(artifact, JSON.stringify(compiled));
    const arguments_ = [artifact, "--foundation", "ZFG", "--dependency", bootstrap, "--json"];
    const python = spawnSync("python3", [join(root, "checkers/python/g17c_check.py"), ...arguments_],
      { cwd: root, encoding: "utf8", timeout: 600_000 });
    assert.equal(python.status, 0, python.stderr);
    assert.equal(JSON.parse(python.stdout).environment, compiled.resultEnvironment);
    if (spawnSync("cargo", ["--version"], { encoding: "utf8" }).status === 0) {
      const rust = join(root, "build/rust/g17c_check");
      ensureCheckerBuilt("rust", [join(root, "build/rust/g17check"), rust]);
      const run = spawnSync(rust, arguments_, { cwd: root, encoding: "utf8", timeout: 600_000 });
      assert.equal(run.status, 0, run.stderr);
      assert.equal(JSON.parse(run.stdout).environment, compiled.resultEnvironment);
    }
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});
