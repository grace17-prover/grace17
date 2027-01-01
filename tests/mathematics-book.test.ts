// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Every Grace17 example in the book Mathematics in Grace17 checks, wrapped
// as the site wraps it for its Try in Workbench button: a block with a
// module line as written, a block of declarations in a scratch module with
// the imports its fence names. An example proves its theorems completely;
// an exercise checks with the sorry the reader replaces.

import test from "node:test";
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const chapters = ["mathematics.md", ...readdirSync("docs").filter(name => /^math-.*\.md$/u.test(name)).sort()];
const DECLARATION = /^(theorem|lemma|def|predicate|class|datatype|structure|eval|notation|instance|noncomputable)\b/mu;

interface Block { readonly chapter: string; readonly line: number; readonly options: Record<string, string>; readonly text: string }

function blocks(chapter: string): Block[] {
  const lines = readFileSync(`docs/${chapter}`, "utf8").split("\n");
  const found: Block[] = [];
  for (let index = 0; index < lines.length; index += 1) {
    const fence = /^```(g17|grace17)(?:\s+(.*))?$/u.exec(lines[index]!);
    if (!fence) continue;
    const end = lines.findIndex((line, at) => at > index && line === "```");
    const options = Object.fromEntries((fence[2] ?? "").split(/\s+/u).filter(Boolean).map(item => item.split("=") as [string, string]));
    found.push({ chapter, line: index + 1, options, text: lines.slice(index + 1, end).join("\n") });
    index = end;
  }
  return found;
}

for (const chapter of chapters) {
  test(`every example in docs/${chapter} checks`, () => {
    for (const block of blocks(chapter)) {
      if ("fragment" in block.options) continue;
      const wrapped = /^\s*module\s+\S+/mu.test(block.text) ? block.text
        : DECLARATION.test(block.text)
          ? `module Scratch\n${(block.options.import || "Grace.Cumulus.Main").split(",").map(name => `import ${name}`).join("\n")}\n\n${block.text}\n`
          : undefined;
      if (!wrapped) continue;
      const where = `docs/${block.chapter}:${block.line}`;
      let result: ReturnType<typeof checkWorkbenchFiles>;
      try { result = checkWorkbenchFiles([{ name: "Scratch.g17", source: wrapped }], "ZFG", ["Scratch.g17"], { includeKernelDetails: false }); }
      catch (error) { assert.fail(`${where}: ${error instanceof Error ? error.message : String(error)}`); }
      assert.equal(result.ok, true, `${where} does not check`);
      const sorries = result.theorems.flatMap((theorem: { sorries?: unknown[] }) => theorem.sorries ?? []).length;
      if ("exercise" in block.options) assert.ok(sorries > 0, `${where} is an exercise without a sorry to replace`);
      else assert.equal(sorries, 0, `${where} is an example with a sorry; mark it exercise or finish it`);
    }
  });
}
