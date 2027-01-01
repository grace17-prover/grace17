// The ModelTheory blueprint elaborates: every module that remains checks,
// with its theorems admitted until proved, so a change to the elaborator
// that breaks a definition or a statement of the blueprint is caught before
// its proving campaign meets it; and every module the README marks as
// promoted is a Cumulus module and no longer a blueprint module.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore
import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";

const root = "blueprints/ModelTheory";

test("every module of the ModelTheory blueprint elaborates", () => {
  const modules = readdirSync(root).filter(name => name.endsWith(".g17")).map(name => join(root, name));
  assert.ok(modules.length >= 12, `the blueprint has ${modules.length} modules`);
  const result = spawnSync(process.execPath, [
    "--max-old-space-size=8192", "--disable-warning=ExperimentalWarning", "bin/g17.ts",
    "check", "--continue", "--quiet", "--module-root", "blueprints", ...modules,
  ], { encoding: "utf8", timeout: 900_000 });
  const output = `${result.stdout}${result.stderr}`;
  assert.equal(result.status, 0, output.slice(-3000));
  assert.match(output, / 0 failed, 0 skipped/u, output.slice(-3000));
});

test("every promoted module of the ModelTheory blueprint is a Cumulus module", () => {
  const readme = readFileSync(join(root, "README.md"), "utf8");
  const rows = readme.match(/^\| \w+(?: \(optional\))? \| \d \| promoted: [^|]+ \|.*$/gmu) ?? [];
  assert.ok(rows.length >= 28, `the module table has ${rows.length} promoted rows`);
  for (const row of rows) {
    const cells = row.split("|").map(cell => cell.trim());
    const name = cells[1]!.split(" ")[0]!;
    const module = cells[3]!.slice("promoted: ".length);
    assert.ok(existsSync(join("lib/Grace/Cumulus", `${module}.g17`)), `${module} is a Cumulus module`);
    assert.ok(!existsSync(join(root, `${name}.g17`)), `${name} is no longer a blueprint module`);
  }
});
