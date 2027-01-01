// The ModelTheory blueprint elaborates: every module checks, with its
// theorems admitted until proved, so a change to the elaborator that breaks
// a definition or a statement of the blueprint is caught before its proving
// campaign meets it.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore
import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readdirSync } from "node:fs";
import { join } from "node:path";

const root = "blueprints/ModelTheory";

test("every module of the ModelTheory blueprint elaborates", () => {
  const modules = readdirSync(root).filter(name => name.endsWith(".g17")).map(name => join(root, name));
  assert.ok(modules.length >= 29, `the blueprint has ${modules.length} modules`);
  const result = spawnSync(process.execPath, [
    "--max-old-space-size=8192", "--disable-warning=ExperimentalWarning", "bin/g17.ts",
    "check", "--continue", "--quiet", "--module-root", "blueprints", ...modules,
  ], { encoding: "utf8", timeout: 900_000 });
  const output = `${result.stdout}${result.stderr}`;
  assert.equal(result.status, 0, output.slice(-3000));
  assert.match(output, / 0 failed, 0 skipped/u, output.slice(-3000));
});
