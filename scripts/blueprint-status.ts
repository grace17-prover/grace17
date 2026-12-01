// Report the state of a blueprint: for each of its modules, the theorems it
// states and how many are still admitted with sorry. With --write, the table
// replaces the status block of the blueprint's README.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore
import { spawn } from "node:child_process";
import { readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { join, relative, resolve } from "node:path";
import { createInterface } from "node:readline";

const args = process.argv.slice(2);
const write = args.includes("--write");
const root = resolve(args.find(item => !item.startsWith("--")) ?? "blueprints/CycleDoubleCover");
const blueprintRoot = resolve("blueprints");
const project = resolve(import.meta.dirname, "..");

function walk(directory: string): string[] {
  return readdirSync(directory).flatMap(name => {
    const path = join(directory, name);
    return statSync(path).isDirectory() ? walk(path) : name.endsWith(".g17") ? [path] : [];
  }).sort();
}

const files = walk(root);
// A large blueprint can be checked in batches of whole top-level
// directories (G17_STATUS_BATCHES, default 1: everything in one run), so the
// heap a run needs is bounded by its batch's import closure rather than by
// the whole blueprint; the reports are merged by file.
function batches(): string[][] {
  if (files.length === 0) return [];
  const groups = new Map<string, string[]>();
  for (const file of files) {
    const key = relative(root, file).split("/")[0]!;
    groups.set(key, [...(groups.get(key) ?? []), file]);
  }
  const count = Math.max(1, Number(process.env.G17_STATUS_BATCHES ?? "1"));
  const target = Math.ceil(files.length / count);
  const result: string[][] = [];
  for (const group of groups.values()) {
    const last = result.at(-1);
    if (last && last.length + group.length <= target) last.push(...group);
    else result.push([...group]);
  }
  return result;
}

interface Checked { file: string; theorems: string[]; admitted: string[] }
interface Failure { file: string; line?: number; message: string }

/**
 * Check one batch with the line-per-module summary of `g17 check`, reading
 * the records as they arrive, so neither process holds the whole report.
 * A run that ends without its summary record, by a signal, a crash, or an
 * exhausted heap, is an error: the table it would leave is incomplete.
 */
async function checkBatch(batch: readonly string[], index: number, count: number, checked: Map<string, Checked>, failures: Map<string, Failure>): Promise<void> {
  // G17_STATUS_HEAP, in megabytes, sets the heap of each run (default 8192,
  // the heap g17 asks for by default). The run is started with that heap,
  // so the launcher need not start a second process.
  const heap = process.env.G17_STATUS_HEAP ?? "8192";
  const child = spawn(process.execPath, [`--max-old-space-size=${heap}`, "--disable-warning=ExperimentalWarning", join(project, "bin", "g17.ts"),
    "check", "--json-lines", "--summary", "--continue", "--quiet", "--heap", heap,
    "--module-root", blueprintRoot, "--module-root", join(project, "lib"), ...batch], { stdio: ["ignore", "pipe", "pipe"] });
  // The last of standard error, for the message if the run dies.
  let errors = "";
  child.stderr.setEncoding("utf8");
  child.stderr.on("data", (chunk: string) => { errors = (errors + chunk).slice(-8192); });
  const exited = new Promise<{ code: number | null; signal: NodeJS.Signals | null }>((done, fail) => {
    child.once("error", fail);
    child.once("close", (code, signal) => done({ code, signal }));
  });
  let summary: { ok?: boolean } | undefined;
  let unreadable: string | undefined;
  for await (const line of createInterface({ input: child.stdout, crlfDelay: Infinity })) {
    if (!line.trim()) continue;
    let record: { type?: string; file?: string; theorems?: string[]; admitted?: string[]; line?: number; message?: string; ok?: boolean };
    try { record = JSON.parse(line); } catch { unreadable ??= line.slice(0, 200); continue; }
    if (record.type === "module" && record.file) checked.set(record.file, { file: record.file, theorems: record.theorems ?? [], admitted: record.admitted ?? [] });
    else if (record.type === "failure" && record.file) failures.set(`${record.file}:${record.line ?? ""}`, { file: record.file, line: record.line, message: record.message ?? "" });
    else if (record.type === "summary") summary = record;
  }
  const { code, signal } = await exited;
  // Status 1 is a check with failures, reported in the table; anything else
  // without a summary record, or a summary of a run that did not finish, is
  // the run dying.
  const finished = summary !== undefined && !unreadable && signal === null && (code === 0 || code === 1)
    && !(summary.ok === false && !("modules" in summary));
  if (!finished) {
    const how = signal ? `was killed by ${signal}` : `exited with status ${code}`;
    const why = unreadable ? `printed a line that is not JSON: ${unreadable}`
      : summary === undefined ? "ended without its summary record" : `stopped: ${JSON.stringify(summary).slice(0, 400)}`;
    throw new Error(`blueprint-status: the check of batch ${index + 1} of ${count} (${batch.length} modules, from ${relative(project, batch[0]!)}) ${how} and ${why}${errors.trim() ? `\n${errors.trim()}` : ""}`);
  }
}

const checked = new Map<string, Checked>();
const failures = new Map<string, Failure>();
const groups = batches();
try {
  for (const [index, batch] of groups.entries()) await checkBatch(batch, index, groups.length, checked, failures);
} catch (error) {
  console.error(error instanceof Error ? error.message : String(error));
  console.error("blueprint-status: the table is incomplete; nothing was written");
  process.exit(2);
}
const rows = [...checked.values()].filter(item => item.file.startsWith(root)).sort((a, b) => a.file.localeCompare(b.file)).map(item => {
  const admitted = item.admitted.length;
  return { module: relative(blueprintRoot, item.file).replace(/\.g17$/u, "").replaceAll("/", "."), theorems: item.theorems.length, admitted, proved: item.theorems.length - admitted };
});
const total = rows.reduce((sum, row) => ({ theorems: sum.theorems + row.theorems, admitted: sum.admitted + row.admitted, proved: sum.proved + row.proved }), { theorems: 0, admitted: 0, proved: 0 });
const failed = [...failures.values()].filter(item => item.file.startsWith(root));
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
