// Measure the GRH proof by tier: the modules reachable by imports from
// blueprints/GRH/Proof/Main.g17, sorted into the argument (Proof/*), the
// GRH-specific library (the layer-4 groups that port the source's
// src/Lib), the general background the port adds (layers 2 and 3, bound
// for Cumulus), and the Cumulus modules the proof uses. For each tier it
// counts modules, code lines (non-blank, non-comment), theorems,
// definitions, and the theorems proved and admitted (from the status table
// in blueprints/GRH/README.md).
//
// Usage: node scripts/grh-size.ts [--root blueprints/GRH/Proof/Main.g17] [--out FILE]
// Writes Markdown to stdout (or FILE).
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { readFileSync, readdirSync, statSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const args = process.argv.slice(2);
function option(name: string, fallback: string): string {
  const index = args.indexOf(name);
  return index >= 0 && index + 1 < args.length ? args[index + 1] : fallback;
}
const rootFile = option("--root", "blueprints/GRH/Proof/Main.g17");
const outFile = option("--out", "");

// The layer-4 groups: the port of the source's src/Lib.
const layer4 = new Set([
  "Weil", "Adelic", "Analytic", "DiscreteSeries", "GLn", "CM", "General", "ClassField",
  "LocalGL", "Cyclotomic", "SiegelWeil", "GaloisRep", "Shimura", "Cohomology",
  "PadicHodge", "PadicComparison",
]);

function walk(directory: string, files: string[] = []): string[] {
  for (const entry of readdirSync(directory)) {
    const path = join(directory, entry);
    if (statSync(path).isDirectory()) walk(path, files);
    else if (entry.endsWith(".g17")) files.push(path);
  }
  return files;
}

interface Module { file: string; name: string; imports: string[]; code: number; theorems: number; definitions: number }

function parse(file: string): Module {
  const text = readFileSync(file, "utf8");
  let name = "";
  const imports: string[] = [];
  let code = 0;
  let theorems = 0;
  let definitions = 0;
  for (const raw of text.split("\n")) {
    const line = raw.trim();
    if (line === "" || line.startsWith("--")) continue;
    code++;
    const module = /^module\s+(\S+)/.exec(line);
    if (module) name = module[1];
    const imported = /^import\s+(\S+)/.exec(line);
    if (imported) imports.push(imported[1]);
    if (/^\s*theorem\s/.test(raw)) theorems++;
    if (/^\s*(def|defgraph|defunique|defchoose|predicate|structure)\s/.test(raw)) definitions++;
  }
  return { file, name, imports, code, theorems, definitions };
}

// A module's full name is the one its path denotes (a Cumulus file may
// declare its short name only), and imports resolve against full names.
function fullName(file: string): string {
  const stem = file.slice(0, -".g17".length);
  return (stem.startsWith("lib/") ? stem.slice(4) : stem.slice("blueprints/".length)).replaceAll("/", ".");
}
const modules = new Map<string, Module>();
for (const file of [...walk("blueprints/GRH"), ...walk("lib")]) {
  const parsed = parse(file);
  parsed.name = fullName(file);
  modules.set(parsed.name, parsed);
}

// An import is read relative to the importing module, innermost first,
// starting with the module's own namespace (a root module imports its
// children by their short names).
function resolve(from: string, target: string): string | undefined {
  const parts = from.split(".");
  for (let depth = parts.length; depth >= 0; depth--) {
    const candidate = [...parts.slice(0, depth), target].join(".");
    if (modules.has(candidate)) return candidate;
  }
  return modules.has(target) ? target : undefined;
}

const rootModule = fullName(rootFile);
const reached = new Set<string>([rootModule]);
const queue = [rootModule];
const unresolved = new Set<string>();
while (queue.length) {
  const current = queue.pop()!;
  for (const target of modules.get(current)?.imports ?? []) {
    const name = resolve(current, target);
    if (!name) { unresolved.add(target); continue; }
    if (!reached.has(name)) {
      reached.add(name);
      queue.push(name);
    }
  }
}

// Theorems proved and admitted, from the status table.
const status = new Map<string, { theorems: number; proved: number }>();
for (const line of readFileSync("blueprints/GRH/README.md", "utf8").split("\n")) {
  const row = /^\| (GRH\.\S+) \| (\d+) \| (\d+) \| (\d+) \|$/.exec(line);
  if (row) status.set(row[1], { theorems: Number(row[2]), proved: Number(row[3]) });
}

type Tier = "argument" | "library" | "background" | "cumulus";
function tier(module: Module): Tier {
  if (module.file.startsWith("lib/")) return "cumulus";
  const rest = module.file.slice("blueprints/GRH/".length);
  const top = rest.split("/")[0];
  if (top === "Proof" || rest === "Statements.g17") return "argument";
  if (layer4.has(top)) return "library";
  return "background";
}

const totals = new Map<Tier, { modules: number; code: number; theorems: number; definitions: number; proved: number; tracked: number }>();
const seenFiles = new Set<string>();
for (const name of reached) {
  const module = modules.get(name);
  if (!module || seenFiles.has(module.file)) continue;
  seenFiles.add(module.file);
  const key = tier(module);
  const entry = totals.get(key) ?? { modules: 0, code: 0, theorems: 0, definitions: 0, proved: 0, tracked: 0 };
  entry.modules++;
  entry.code += module.code;
  entry.definitions += module.definitions;
  const row = status.get(module.name);
  if (row) { entry.proved += row.proved; entry.tracked += row.theorems; entry.theorems += row.theorems; }
  else entry.theorems += module.theorems;
  totals.set(key, entry);
}

const labels: [Tier, string, string][] = [
  ["argument", "1. The argument", "Proof/*, Statements (src/New)"],
  ["library", "2. GRH-specific library", "layer-4 groups (src/Lib)"],
  ["background", "3. General background", "layers 2 and 3, bound for Cumulus"],
  ["cumulus", "4. Cumulus as it was", "lib/ modules the proof uses"],
];
const format = (value: number) => value.toLocaleString("en-US");
const lines = [
  "# The size of the GRH proof",
  "",
  `Generated by \`node scripts/grh-size.ts --out blueprints/GRH/SIZE.md\` from \`${rootFile}\`:`,
  "only the modules `New.grh` reaches by imports count. Code lines are",
  "non-blank lines that are not comments. Proved and admitted come from the",
  "status table in README.md (Cumulus has no admitted theorems).",
  "",
  "| tier | what | modules | code lines | theorems | proved | admitted | definitions |",
  "|---|---|---:|---:|---:|---:|---:|---:|",
];
let modulo = { code: 0, theorems: 0, proved: 0 };
for (const [key, label, what] of labels) {
  const entry = totals.get(key) ?? { modules: 0, code: 0, theorems: 0, definitions: 0, proved: 0, tracked: 0 };
  const proved = key === "cumulus" ? entry.theorems : entry.proved;
  const admitted = key === "cumulus" ? 0 : entry.tracked - entry.proved;
  lines.push(`| ${label} | ${what} | ${format(entry.modules)} | ${format(entry.code)} | ${format(entry.theorems)} | ${format(proved)} | ${format(admitted)} | ${format(entry.definitions)} |`);
  if (key === "argument" || key === "library") {
    modulo = { code: modulo.code + entry.code, theorems: modulo.theorems + entry.theorems, proved: modulo.proved + proved };
  }
}
lines.push(
  "",
  `The GRH proof modulo background (tiers 1 and 2): ${format(modulo.code)} code lines, ${format(modulo.theorems)} theorems (${format(modulo.proved)} proved).`,
  "For comparison, the Lean source measures about 25,000 lines in src/New and 51,000 in src/Lib (README, Size).",
);
if (unresolved.size) lines.push("", `Imports not resolved: ${[...unresolved].sort().join(", ")}.`);
const output = lines.join("\n") + "\n";
if (outFile) writeFileSync(outFile, output);
else process.stdout.write(output);
