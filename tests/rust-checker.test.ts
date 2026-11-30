// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The independent Rust checkers: built from source when a Rust toolchain is
// present, then run over the conformance corpus, freshly compiled proof
// tapes, a compiled module replayed from the bare ZFG axioms, and every
// module of a module store replayed over its own closure.

import assert from "node:assert/strict";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { spawnSync } from "node:child_process";
import test from "node:test";
import { fileURLToPath } from "node:url";
import {
  compileSeparateKernelModule, compileSetTheoryBootstrap, createZfgFoundationKernel, describeFoundation,
  forkSurfaceEnvironment, loadModuleGraph,
} from "../src/index.ts";

const root = fileURLToPath(new URL("..", import.meta.url));
const library = join(root, "lib");
const cargo = spawnSync("cargo", ["--version"], { encoding: "utf8" });
const available = cargo.status === 0;
const tape = join(root, "build/rust/g17check");
const modules = join(root, "build/rust/g17c_check");

function ensureBuilt(): void {
  if (existsSync(tape) && existsSync(modules)) return;
  const build = spawnSync("bash", ["checkers/rust/build.sh"], { cwd: root, encoding: "utf8", timeout: 900_000 });
  assert.equal(build.status, 0, build.stderr);
}

test("the Rust checkers build and pass the conformance corpus", { skip: !available && "cargo is not installed" }, () => {
  ensureBuilt();
  const corpus = spawnSync("python3", ["checkers/rust/check_conformance.py"], { cwd: root, encoding: "utf8", timeout: 300_000 });
  assert.equal(corpus.status, 0, corpus.stderr);
  assert.match(corpus.stdout, /30 accepted, 36 rejected, 0 unsupported/);
});

test("the Rust tape checker accepts freshly compiled modules and rejects mutations", { skip: !available && "cargo is not installed" }, () => {
  ensureBuilt();
  for (const source of ["examples/Arithmetic.g17", "examples/Sets.g17", "lib/Grace/Core/Data.g17"]) {
    const directory = mkdtempSync(join(tmpdir(), "g17-rust-"));
    const machine = join(directory, "module.g17m");
    const environment = join(directory, "module.g17env");
    const compile = spawnSync(process.execPath, ["bin/g17.ts", "compile", source,
      "--out", machine, "--environment", environment, "--module-root", "lib"],
    { cwd: root, encoding: "utf8" });
    assert.equal(compile.status, 0, compile.stderr);
    const checked = spawnSync(tape, [machine, "--environment", environment, "--json"], { cwd: root, encoding: "utf8" });
    assert.equal(checked.status, 0, checked.stderr);
    const result = JSON.parse(checked.stdout);
    assert.equal(result.ok, true);
    assert.equal(result.checker, "grace17-rust");
    const bytes = readFileSync(machine);
    const damaged = Buffer.from(bytes);
    damaged[damaged.length - 1] ^= 1;
    writeFileSync(machine, damaged);
    const rejected = spawnSync(tape, [machine, "--environment", environment, "--json"], { cwd: root, encoding: "utf8" });
    assert.equal(rejected.status, 1);
    assert.match(rejected.stderr, /"ok":false/);
  }
});

test("the Rust module checker constructs ZFG and replays a compiled module with its bootstrap", { skip: !available && "cargo is not installed" }, () => {
  ensureBuilt();
  const foundationKernel = createZfgFoundationKernel();
  const { compiled: compiledBootstrap, base } = compileSetTheoryBootstrap(foundationKernel);
  const completed = base.fork();
  forkSurfaceEnvironment(base, completed);
  const checkpoint = completed.admissionCheckpoint();
  loadModuleGraph(completed, [join(root, "lib/Grace/Cumulus/Relation/QuotientMap.g17")], [library]);
  const compiled = compileSeparateKernelModule(foundationKernel, base, completed, checkpoint, {
    module: "Grace.Cumulus.Relation.QuotientMap",
    dependencies: [{ module: compiledBootstrap.module, digest: compiledBootstrap.digest }],
  });
  const directory = mkdtempSync(join(tmpdir(), "g17-rust-g17c-"));
  const receipt = join(directory, "ZFG.g17f");
  const bootstrap = join(directory, "Bootstrap.g17c");
  const artifact = join(directory, "Module.g17c");
  writeFileSync(receipt, JSON.stringify(describeFoundation("ZFG")));
  writeFileSync(bootstrap, JSON.stringify(compiledBootstrap));
  writeFileSync(artifact, JSON.stringify(compiled));
  for (const foundation of ["ZFG", receipt]) {
    const run = spawnSync(modules, [artifact, "--foundation", foundation, "--dependency", bootstrap, "--json"],
      { cwd: root, encoding: "utf8", timeout: 600_000 });
    assert.equal(run.status, 0, run.stderr);
    const result = JSON.parse(run.stdout);
    assert.equal(result.ok, true);
    assert.equal(result.module, "Grace.Cumulus.Relation.QuotientMap");
    assert.equal(result.environment, compiled.resultEnvironment);
  }
  const bypass = spawnSync(modules, [artifact, "--foundation", "ZFG", "--json"], { cwd: root, encoding: "utf8", timeout: 600_000 });
  assert.notEqual(bypass.status, 0);
  assert.match(bypass.stderr, /missing dependency artifact Grace\.Bootstrap/);
  const wrongProfile = spawnSync(modules, [artifact, "--foundation", "ZF", "--dependency", bootstrap, "--json"],
    { cwd: root, encoding: "utf8", timeout: 600_000 });
  assert.notEqual(wrongProfile.status, 0);
});

// A module store brought up to date by `g17 build`: one artifact per module,
// each compiled over its own import closure, and the foundation image the
// prelude compiles to. The build runs in its own process and checks the
// library module by module, so no process holds the whole library's proofs
// at once, and it reuses every artifact that is already current.
function buildStore(entry: string, store = mkdtempSync(join(tmpdir(), "g17-rust-store-"))): { store: string; modules: string[] } {
  const build = spawnSync(process.execPath, ["bin/g17.ts", "build", entry, "--artifacts", store, "--json"],
    { cwd: root, encoding: "utf8", timeout: 1_800_000, maxBuffer: 64 * 1024 * 1024 });
  assert.equal(build.status, 0, build.stderr || build.stdout);
  const report = JSON.parse(build.stdout) as { built: string[]; reused: string[] };
  return { store, modules: [...report.built, ...report.reused] };
}

function checkClosure(store: string, module: string, foundation = join(store, "foundation.ZFG.g17f")) {
  return spawnSync(modules, [join(store, `${module}.g17a`), "--foundation", foundation, "--closure", store, "--json"],
    { cwd: root, encoding: "utf8", timeout: 1_800_000, maxBuffer: 64 * 1024 * 1024 });
}

test("the Rust module checker replays a module store closure from the ZFG axioms and rejects gaps", { skip: !available && "cargo is not installed" }, () => {
  ensureBuilt();
  const module = "Grace.Cumulus.Relation.QuotientMap";
  const { store, modules: built } = buildStore("lib/Grace/Cumulus/Relation/QuotientMap.g17");
  const run = checkClosure(store, module);
  assert.equal(run.status, 0, run.stderr);
  const result = JSON.parse(run.stdout);
  assert.equal(result.ok, true);
  assert.equal(result.module, module);
  assert.deepEqual(result.modules.map((item: { module: string }) => item.module).sort(), [...built].sort());
  // The store's modules name the foundation with its prelude, which the
  // bare axioms alone do not reach.
  const bare = checkClosure(store, module, "ZFG");
  assert.equal(bare.status, 1);
  assert.match(bare.stderr, /G17C foundation mismatch/);
  const missing = built.find(name => name !== module)!;
  rmSync(join(store, `${missing}.g17a`));
  const gap = checkClosure(store, module);
  assert.equal(gap.status, 1);
  assert.match(gap.stderr, new RegExp(`missing dependency artifact ${missing.replaceAll(".", "\\.")}`));
});

// Every Cumulus module, as `g17 build` compiles it into the library's store
// (`npm run build:modules`), is replayed by the Rust checker over its own
// closure from the bare ZFG axioms and the prelude's foundation image, and
// reaches the result environment its artifact names. The store is a cache of
// untrusted output: the checker replays every artifact in it.
test("the Rust module checker replays the complete Cumulus from the ZFG axioms", { skip: !available && "cargo is not installed" }, () => {
  ensureBuilt();
  const { store, modules: built } = buildStore("lib/Grace/Cumulus.g17", join(root, "build/modules"));
  const run = checkClosure(store, "Grace.Cumulus");
  assert.equal(run.status, 0, run.stderr);
  const result = JSON.parse(run.stdout);
  assert.equal(result.ok, true);
  assert.equal(result.module, "Grace.Cumulus");
  const replayed = result.modules as { module: string; digest: string; environment: string }[];
  assert.deepEqual(replayed.map(item => item.module).sort(), [...built].sort());
  for (const item of replayed) {
    const artifact = JSON.parse(readFileSync(join(store, `${item.module}.g17a`), "utf8"));
    assert.equal(item.digest, artifact.compiled.digest, item.module);
    assert.equal(item.environment, artifact.compiled.resultEnvironment, item.module);
  }
  assert.equal(result.environment, replayed.at(-1)!.environment);
});
