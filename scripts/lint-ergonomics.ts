// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Flag statements in .g17 sources that Grace17 can now write more as a
// mathematician would. The lint is lexical: it reads the source and never
// elaborates, so a finding is a candidate for a person to look at, not an
// error. Run it over an area to make that area's worklist:
//
//   node scripts/lint-ergonomics.ts lib/Grace/Cumulus/Set
//   node scripts/lint-ergonomics.ts --summary lib/Grace/Cumulus
//
// Findings:
//   unused-requires-name   requires h : P whose name the proof never uses
//   structure-binder       (G : Set) with requires P(G) where (G : P) works
//   abs-call               abs(t) in a statement, written |t| on paper
//   relation-call          relates(rationalLess, a, b) in a statement, written a < b
//   membership-order       1 ∈ n or d ∈ n over naturals, which is 1 < n
//   chained-comparison     requires a ≤ v and requires v ≤ b: a ≤ v ≤ b, when the
//                          ends a and b share a variable (a window around v)
//   nat-quantifier         ∀ x, Nat(x) → …, written ∀ x ∈ ℕ, …
//   numeral-annotation     (0:R), (1:N), … in a statement; inference may
//                          now read the numeral without it
//
// With --fix, the findings that need no judgement are rewritten in place:
// unused-requires-name drops the name, requires P.

import { readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { join, relative } from "node:path";

export interface Finding {
  readonly file: string;
  readonly line: number;
  readonly kind: string;
  readonly text: string;
  readonly suggestion: string;
}

const DECLARATION = /^(?:private\s+)?(theorem|lemma|instance)\s+(\S+)/u;
const TOP_LEVEL = /^(?:private\s+|local\s+)?(?:theorem|lemma|instance|def|defgraph|defunique|defchoose|defimage|predicate|structure|datatype|class|notation|register|section|end|variable|hypothesis|import|module|namespace|open|export|tactic|define)\b/u;

function sources(path: string): string[] {
  if (statSync(path).isFile()) return path.endsWith(".g17") ? [path] : [];
  return readdirSync(path).sort().flatMap(entry => sources(join(path, entry)));
}

/** The soft types the library itself writes as binder types, (G : Group), learned from the sources. */
export function binderSoftTypes(files: readonly string[]): Set<string> {
  const types = new Set<string>();
  for (const file of files) {
    for (const match of readFileSync(file, "utf8").matchAll(/\(\s*[\p{L}_][\p{L}\p{N}_' ]*:\s*([A-Z][\p{L}\p{N}_]*)\s*\)/gu)) {
      if (!["Set", "Nat", "Class", "Real"].includes(match[1]!)) types.add(match[1]!);
    }
  }
  return types;
}

export function lintSource(file: string, source: string, softTypes: ReadonlySet<string>): Finding[] {
  const findings: Finding[] = [];
  const lines = source.split("\n");
  for (let start = 0; start < lines.length; start += 1) {
    const declaration = DECLARATION.exec(lines[start]!);
    if (!declaration) continue;
    let proofAt = -1;
    let end = lines.length;
    for (let index = start + 1; index < lines.length; index += 1) {
      if (proofAt < 0 && lines[index] === "proof") proofAt = index;
      if (index > start && TOP_LEVEL.test(lines[index]!) && !/^\s/u.test(lines[index]!)) { end = index; break; }
    }
    const headerEnd = proofAt >= 0 ? proofAt : end;
    const header = lines.slice(start, headerEnd);
    const proof = proofAt >= 0 ? lines.slice(proofAt + 1, end).join("\n") : "";
    const add = (offset: number, kind: string, suggestion: string): void => {
      findings.push({ file, line: start + offset + 1, kind, text: lines[start + offset]!.trim(), suggestion });
    };
    const requires = header.map((text, offset) => ({ text, offset, match: /^\s*requires\s+([\p{L}_][\p{L}\p{N}_']*)\s*:\s*(.+?)\s*$/u.exec(text) }))
      .filter(item => item.match);
    // unused-requires-name, for a theorem with a proof block: a proof
    // written in place after := may use any of the names. A formula that
    // begins with its own `x :`, f : A → B, keeps its name, since
    // `requires f : A → B` would name the requirement f.
    for (const item of proofAt < 0 ? [] : requires) {
      const name = item.match![1]!;
      if (/^[\p{L}_][\p{L}\p{N}_']*\s*:(?!=)/u.test(item.match![2]!)) continue;
      if (!new RegExp(`(?<![\\p{L}\\p{N}_'.])${name.replace(/'/gu, "\\'")}(?![\\p{L}\\p{N}_'])`, "u").test(proof)) {
        add(item.offset, "unused-requires-name", `requires ${item.match![2]}`);
      }
    }
    // structure-binder
    const binderLine = header[0]!;
    for (const item of requires) {
      const applied = /^([A-Z][\p{L}\p{N}_]*)\(([\p{L}_][\p{L}\p{N}_']*)\)$/u.exec(item.match![2]!);
      if (!applied || !softTypes.has(applied[1]!)) continue;
      const variable = applied[2]!;
      if (new RegExp(`\\((?:[^():]*\\s)?${variable}(?:\\s[^():]*)?:\\s*Set\\)`, "u").test(binderLine)) {
        add(item.offset, "structure-binder", `(${variable} : ${applied[1]}) in the binders`);
      }
    }
    // chained-comparison
    const comparisons = requires.map(item => ({ item, parts: /^(.+?)\s*(≤|<)\s*(.+)$/u.exec(item.match![2]!) })).filter(item => item.parts);
    for (const first of comparisons) {
      for (const second of comparisons) {
        if (first === second || first.parts![3]!.trim() !== second.parts![1]!.trim()) continue;
        // a ≤ b and b ≤ a is antisymmetry, a cycle rather than a chain.
        if (first.parts![1]!.trim() === second.parts![3]!.trim()) continue;
        // A chain is a window around one quantity, whose ends share a
        // variable: y - b ≤ x ≤ y + b, b ^ k ≤ n < b ^ (k + 1). Unrelated
        // ends, x ≤ y and y < z or 0 ≤ x and x ≤ y, are the separate facts
        // of a transitivity or monotonicity law, applied one by one.
        const names = (text: string): Set<string> => new Set(text.match(/[\p{L}_][\p{L}\p{N}_']*/gu) ?? []);
        const left = names(first.parts![1]!), right = names(second.parts![3]!);
        if (![...left].some(name => right.has(name))) continue;
        add(first.item.offset, "chained-comparison",
          `requires ${first.parts![1]} ${first.parts![2]} ${first.parts![3]} ${second.parts![2]} ${second.parts![3]}`);
      }
    }
    // statement-level patterns
    header.forEach((text, offset) => {
      if (/(?<![\p{L}\p{N}_.])abs\(/u.test(text)) add(offset, "abs-call", "write |t| for abs(t)");
      const relation = /relates\((integer|rational|real)(Less|Le)\s*,/u.exec(text);
      if (relation) add(offset, "relation-call", `write a ${relation[2] === "Less" ? "<" : "≤"} b for relates(${relation[1]}${relation[2]}, a, b)`);
      // Only over a natural: for ordinals, membership is the order as set
      // theory writes it.
      const member = /(?<![\p{L}\p{N}_])[01] ∈ ([\p{Ll}][\p{L}\p{N}_']*)(?![\p{L}\p{N}_'(])/u.exec(text);
      if (member && new RegExp(`\\((?:[^():]*\\s)?${member[1]}(?:\\s[^():]*)?:\\s*Nat\\)`, "u").test(binderLine)) {
        add(offset, "membership-order", "write 1 < n (or 0 < n) for 1 ∈ n");
      }
      if (/∀\s*([\p{L}_][\p{L}\p{N}_']*),\s*Nat\(\1\)\s*→/u.test(text)) add(offset, "nat-quantifier", "write ∀ x ∈ ℕ, … (or ∀ x < n, …)");
      if (/\((?:\d+|[\p{L}_][\p{L}\p{N}_']*):[RNZQ]\)/u.test(text)) add(offset, "numeral-annotation", "check whether the annotation is still needed");
    });
  }
  return findings;
}

function main(): void {
  const args = process.argv.slice(2);
  const summary = args.includes("--summary");
  const fix = args.includes("--fix");
  const roots = args.filter(item => !item.startsWith("--"));
  if (!roots.length) roots.push("lib/Grace/Cumulus");
  const files = roots.flatMap(sources);
  const softTypes = binderSoftTypes(sources("lib"));
  const findings = files.flatMap(file => lintSource(file, readFileSync(file, "utf8"), softTypes));
  if (fix) {
    let fixed = 0;
    for (const file of files) {
      const lines = readFileSync(file, "utf8").split("\n");
      for (const finding of findings) {
        if (finding.file !== file || finding.kind !== "unused-requires-name") continue;
        const before = lines[finding.line - 1]!;
        const after = before.replace(/^(\s*requires\s+)[\p{L}_][\p{L}\p{N}_']*\s*:\s*/u, "$1");
        if (after !== before) { lines[finding.line - 1] = after; fixed += 1; }
      }
      writeFileSync(file, lines.join("\n"));
    }
    console.log(`dropped ${fixed} unused requires name${fixed === 1 ? "" : "s"}`);
    return;
  }
  if (summary) {
    const byArea = new Map<string, Map<string, number>>();
    for (const finding of findings) {
      const area = relative("lib/Grace/Cumulus", finding.file).split("/")[0]!.replace(/\.g17$/u, "");
      const kinds = byArea.get(area) ?? new Map<string, number>();
      kinds.set(finding.kind, (kinds.get(finding.kind) ?? 0) + 1);
      byArea.set(area, kinds);
    }
    for (const [area, kinds] of [...byArea].sort((a, b) => a[0].localeCompare(b[0]))) {
      const total = [...kinds.values()].reduce((a, b) => a + b, 0);
      console.log(`${area.padEnd(22)} ${String(total).padStart(5)}  ${[...kinds].map(([kind, count]) => `${kind} ${count}`).join(", ")}`);
    }
    console.log(`${"total".padEnd(22)} ${String(findings.length).padStart(5)}`);
    return;
  }
  for (const finding of findings) {
    console.log(`${finding.file}:${finding.line}  ${finding.kind}  ${finding.text}\n    → ${finding.suggestion}`);
  }
  console.log(`${findings.length} finding${findings.length === 1 ? "" : "s"}`);
}

if (process.argv[1] && import.meta.url.endsWith(process.argv[1].split("/").at(-1)!)) main();
