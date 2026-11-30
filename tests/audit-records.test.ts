// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Audit records: the audit of a theorem combined from the per-module records
// of an artifact store equals the audit of the loaded closure, the records
// are read back without checking anything again, and a changed dependency
// makes the records of its dependents stale.

import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { auditTheoremAxioms, createSetTheoryKernel, loadModuleGraph } from "../src/index.ts";
import { auditRecordPath, readAuditRecord } from "../src/audit-records.ts";
import { artifactPath, buildModuleStore, storeAuditor } from "../src/module-store.ts";
import { handleMachineRequest } from "../src/machine-interface.ts";

const project = fileURLToPath(new URL("..", import.meta.url));
const library = join(project, "lib");

function write(root: string, name: string, source: string): void {
  const file = join(root, ...name.split("."));
  mkdirSync(join(file, ".."), { recursive: true });
  writeFileSync(`${file}.g17`, source);
}

// A diamond: D imports B and C, both import A, which uses Choice through a
// library theorem. C admits one theorem with sorry; D uses both sides.
function diamond(root: string, aProof = "exact choose.member with h"): void {
  write(root, "Audit.A", `module Audit.A
import Grace.Cumulus.Set.Choice

theorem picked (x : Set)
  requires h : Nonempty(x)
  shows choose(x) ∈ x
proof
  ${aProof}

theorem plain
  shows ∅ = ∅
proof
  rfl
`);
  write(root, "Audit.B", `module Audit.B
import Audit.A

theorem picked.again (x : Set)
  requires h : Nonempty(x)
  shows choose(x) ∈ x
proof
  exact picked with h
`);
  write(root, "Audit.C", `module Audit.C
import Audit.A

theorem admitted
  shows ∅ = ∅
proof
  sorry

theorem plain.again
  shows ∅ = ∅
proof
  exact plain
`);
  write(root, "Audit.D", `module Audit.D
import Audit.B
import Audit.C

theorem both (x : Set)
  requires h : Nonempty(x)
  shows choose(x) ∈ x ∧ ∅ = ∅
proof
  constructor
  . exact picked.again with h
  . exact admitted
`);
}

function monolithic(root: string) {
  const kernel = createSetTheoryKernel({ profile: "ZFG" });
  loadModuleGraph(kernel, [join(root, "Audit", "D.g17")], [root, library]);
  return kernel;
}

test("the audit from store records equals the audit of the loaded closure for every theorem", t => {
  const directory = mkdtempSync(join(tmpdir(), "g17-audit-records-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const root = join(directory, "src");
  const store = join(directory, "modules");
  diamond(root);
  const auditor = storeAuditor(["Audit.D"], { roots: [root, library], store })!;
  assert.ok(auditor);
  const kernel = monolithic(root);
  // Every theorem of the closure, the library's included.
  for (const name of kernel.theorems.keys()) assert.deepEqual(auditor.audit(name), auditTheoremAxioms(kernel, name), name);
  const both = auditor.audit("Audit.D.both")!;
  assert.ok(both.hereditary.includes("set.globalChoice"));
  assert.ok(both.hereditary.some(name => name.startsWith("sorry.Audit.C.admitted")));
  assert.equal(auditor.audit("Audit.D.missing"), undefined);
  assert.equal(auditor.resolve("D.both"), "Audit.D.both");
  assert.equal(auditor.resolve("nowhere.at.all"), null);
});

// The modules a store audit checked: built into the store, or elaborated from source.
function audited(roots: readonly string[], store: string, theorem = "Audit.D.both") {
  const lines: string[] = [];
  const auditor = storeAuditor(["Audit.D"], { roots, store, log: line => lines.push(line) })!;
  const checked = lines.flatMap(line => /^(?:built|elaborated) (Audit\.\S+)/.exec(line)?.[1] ?? []);
  return { audit: auditor.audit(theorem)!, checked, lines };
}

const record = (store: string, module: string) => JSON.parse(readFileSync(auditRecordPath(store, module), "utf8"));

test("audit records survive a reload and nothing is checked again", t => {
  const directory = mkdtempSync(join(tmpdir(), "g17-audit-records-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const root = join(directory, "src");
  const store = join(directory, "modules");
  diamond(root);
  const roots = [root, library];
  // A and B have artifacts; C admits a theorem and D imports it, so both are elaborated from source.
  const first = audited(roots, store);
  assert.deepEqual(first.checked, ["Audit.A", "Audit.B", "Audit.C", "Audit.D"]);
  assert.ok(first.lines.some(line => line.startsWith("elaborated Audit.C from source")));
  assert.equal(record(store, "Audit.D").module, "Audit.D");
  assert.equal(readAuditRecord(auditRecordPath(store, "Audit.D"), record(store, "Audit.D").key, "ZFG")?.module, "Audit.D");
  // Read back, the records answer without checking anything.
  const second = audited(roots, store);
  assert.deepEqual(second.lines, []);
  assert.deepEqual(second.audit, first.audit);
  // A record that belongs to another key, or is corrupted, is not read; only its module is checked again.
  assert.equal(readAuditRecord(auditRecordPath(store, "Audit.D"), "0".repeat(64), "ZFG"), undefined);
  writeFileSync(auditRecordPath(store, "Audit.B"), readFileSync(auditRecordPath(store, "Audit.B"), "utf8").replace("picked", "pucked"));
  const repaired = audited(roots, store);
  assert.deepEqual(repaired.checked, ["Audit.B"]);
  assert.deepEqual(repaired.audit, first.audit);
  // A store built without records has its modules checked again for them.
  const plain = join(directory, "plain");
  buildModuleStore(["Audit.B"], { roots, store: plain });
  const rebuilt = audited(roots, plain);
  assert.deepEqual(rebuilt.checked, ["Audit.A", "Audit.B", "Audit.C", "Audit.D"]);
  assert.deepEqual(rebuilt.audit, first.audit);
});

test("a stale dependency makes its dependents' records stale", t => {
  const directory = mkdtempSync(join(tmpdir(), "g17-audit-records-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const root = join(directory, "src");
  const store = join(directory, "modules");
  diamond(root);
  const roots = [root, library];
  const before = audited(roots, store).audit;
  const staleKey = record(store, "Audit.D").key;
  const staleArtifact = JSON.parse(readFileSync(artifactPath(store, "Audit.B"), "utf8")).digest;
  // A now admits its theorem: every module over it is checked again, and
  // A and its dependents lose their artifacts' place to source elaboration.
  diamond(root, "sorry");
  const after = audited(roots, store);
  assert.deepEqual(after.checked, ["Audit.A", "Audit.B", "Audit.C", "Audit.D"]);
  assert.ok(after.lines.every(line => !line.startsWith("built Audit.")));
  assert.notEqual(record(store, "Audit.D").key, staleKey);
  assert.equal(readAuditRecord(auditRecordPath(store, "Audit.D"), staleKey, "ZFG"), undefined);
  assert.deepEqual(after.audit, auditTheoremAxioms(monolithic(root), "Audit.D.both"));
  assert.ok(before.hereditary.includes("set.globalChoice"));
  assert.ok(!after.audit.hereditary.includes("set.globalChoice"));
  assert.ok(after.audit.hereditary.some(name => name.startsWith("sorry.Audit.A.picked")));
  // Restoring A's proof brings back its artifact, unchanged, and its record.
  diamond(root);
  const restored = audited(roots, store);
  assert.deepEqual(restored.checked, ["Audit.A", "Audit.B", "Audit.C", "Audit.D"]);
  assert.equal(JSON.parse(readFileSync(artifactPath(store, "Audit.B"), "utf8")).digest, staleArtifact);
  assert.deepEqual(restored.audit, before);
});

test("the audit method with an artifact store answers as the loaded workspace does", t => {
  const directory = mkdtempSync(join(tmpdir(), "g17-audit-records-"));
  t.after(() => rmSync(directory, { recursive: true, force: true }));
  const root = join(directory, "src");
  const store = join(directory, "modules");
  diamond(root);
  const files = [{ name: join(root, "Audit", "D.g17") }];
  const params = { files, moduleRoots: [root], theorems: ["Audit.D.both", "D.both", "Audit.C.admitted", "Audit.D.missing"] };
  const loaded = handleMachineRequest({ id: 1, method: "audit", params });
  const stored = handleMachineRequest({ id: 1, method: "audit", params: { ...params, artifacts: store } });
  assert.equal(loaded.ok, true, JSON.stringify(loaded));
  assert.deepEqual(stored, loaded);
  assert.ok(readFileSync(auditRecordPath(store, "Audit.D"), "utf8").length > 0);
  // The command line reads the store the settings name.
  const cli = spawnSync(process.execPath, ["--disable-warning=ExperimentalWarning", "bin/g17.ts", "audit", "--artifacts", store,
    "--module-root", root, files[0]!.name, "--theorem", "Audit.D.both"], { cwd: project, encoding: "utf8" });
  assert.equal(cli.status, 0, cli.stderr);
  assert.deepEqual(JSON.parse(cli.stdout).result, { foundation: "ZFG", ...(loaded as { result: { audits: unknown[] } }).result.audits[0] as object });
});
