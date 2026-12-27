// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";

// The files in examples/ are published on the website, one page each, and
// the docs link to them, so every one of them must keep checking against
// the library. Test inputs live in tests/fixtures instead.
const examples = readdirSync("examples").filter(file => file.endsWith(".g17")).sort().map(file => `examples/${file}`);

test("every example checks against the library", () => {
  const run = spawnSync(process.execPath, ["--disable-warning=ExperimentalWarning", "bin/g17.ts", "check",
    "--module-root", "lib", "--continue", "--quiet", ...examples], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  const failures = run.stdout.split("\n").filter(line => line.startsWith("failed ")).join("\n");
  assert.equal(run.status, 0, failures || run.stderr);
});

test("every example says what it shows on its first line", () => {
  for (const file of examples) {
    const first = readFileSync(file, "utf8").split("\n")[0]!;
    assert.match(first, /^-- \S/u, file);
    assert.doesNotMatch(first, /^-- (Part of|Copyright|All results)/u, `${file}: the first line is the summary its page shows`);
  }
});
