// Report the state of a blueprint: for each of its modules, the theorems it
// states and how many are still admitted with sorry. With --write, the table
// replaces the status block of the blueprint's README.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore
import { spawnSync } from "node:child_process";
import { readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { join, relative, resolve } from "node:path";

const args = process.argv.slice(2);
const write = args.includes("--write");
const root = resolve(args.find(item => !item.startsWith("--")) ?? "blueprints/CycleDoubleCover");
const blueprintRoot = resolve("blueprints");

function walk(directory: string): string[] {
  return readdirSync(directory).flatMap(name => {
    const path = join(directory, name);
    return statSync(path).isDirectory() ? walk(path) : name.endsWith(".g17") ? [path] : [];
  }).sort();
}

const files = walk(root);
// A large blueprint is checked in a few batches of whole top-level
// directories (G17_STATUS_BATCHES, default 4; 1 checks everything in one
// run), so the heap a run needs is bounded by its batch's import closure
// rather than by the whole blueprint; the reports are merged by file.
function batches(): string[][] {
  const groups = new Map<string, string[]>();
  for (const file of files) {
    const key = relative(root, file).split("/")[0];
    groups.set(key, [...(groups.get(key) ?? []), file]);
  }
  const count = Math.max(1, Number(process.env.G17_STATUS_BATCHES ?? "4"));
  const target = Math.ceil(files.length / count);
  const result: string[][] = [];
  for (const group of groups.values()) {
    const last = result.at(-1);
    if (last && last.length + group.length <= target) last.push(...group);
    else result.push([...group]);
  }
  return result;
}
interface Checked { file: string; module: string; theorems: string[]; sorries: { theorem: string }[] }
interface Failure { file: string; line?: number; message: string }
const checked = new Map<string, Checked>();
const failures = new Map<string, Failure>();
for (const batch of batches()) {
  // The table needs each module's theorems and admissions, not the proof
  // states, which for a large blueprint run to hundreds of megabytes
  // (G17_STATUS_HEAP, in megabytes, sets the heap of each run).
  const run = spawnSync("node", ["--disable-warning=ExperimentalWarning", "bin/g17.ts", "check", "--json", "--continue", "--quiet", "--no-states",
    "--heap", process.env.G17_STATUS_HEAP ?? "6144",
    "--module-root", blueprintRoot, "--module-root", "lib", ...batch], { encoding: "utf8", maxBuffer: 1 << 30 });
  if (run.status !== 0 && !run.stdout.trim().startsWith("{")) {
    console.error(run.stderr || run.stdout);
    process.exit(1);
  }
  const part = JSON.parse(run.stdout) as { checked?: Checked[]; failures?: Failure[] };
  for (const item of part.checked ?? []) checked.set(item.file, item);
  for (const item of part.failures ?? []) failures.set(`${item.file}:${item.line ?? ""}`, item);
}
const report = { checked: [...checked.values()].sort((a, b) => a.file.localeCompare(b.file)), failures: [...failures.values()] };
const rows = (report.checked ?? []).filter(item => item.file.startsWith(root)).map(item => {
  const admitted = new Set(item.sorries.map(sorry => sorry.theorem)).size;
  return { module: relative(blueprintRoot, item.file).replace(/\.g17$/u, "").replaceAll("/", "."), theorems: item.theorems.length, admitted, proved: item.theorems.length - admitted };
});
const total = rows.reduce((sum, row) => ({ theorems: sum.theorems + row.theorems, admitted: sum.admitted + row.admitted, proved: sum.proved + row.proved }), { theorems: 0, admitted: 0, proved: 0 });
const failed = (report.failures ?? []).filter(item => item.file.startsWith(root));
const lines = [
  "| module | theorems | proved | admitted |",
  "|---|---:|---:|---:|",
  ...rows.map(row => `| ${row.module} | ${row.theorems} | ${row.proved} | ${row.admitted} |`),
  `| **total** | **${total.theorems}** | **${total.proved}** | **${total.admitted}** |`,
  ...failed.map(item => `| ${relative(blueprintRoot, item.file)} | failed | | line ${item.line ?? "?"}: ${item.message.slice(0, 80)} |`),
];
console.log(lines.join("\n"));
if (write) {
  const readme = join(root, "README.md");
  const text = readFileSync(readme, "utf8");
  const begin = "<!-- blueprint-status -->";
  const end = "<!-- /blueprint-status -->";
  const start = text.indexOf(begin);
  const stop = text.indexOf(end);
  if (start < 0 || stop < 0) throw new Error(`${readme} has no status block`);
  writeFileSync(readme, `${text.slice(0, start + begin.length)}\n${lines.join("\n")}\n${text.slice(stop)}`);
  console.log(`updated ${relative(process.cwd(), readme)}`);
}
process.exit(failed.length ? 1 : 0);
