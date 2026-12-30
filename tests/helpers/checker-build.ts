// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The compiled independent checkers, rebuilt whenever a source file is newer
// than a binary. A test that only checks that the binaries exist replays the
// library with whatever checker an earlier build left behind, so a rule
// added to the checker's source since then is missing from the run.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, readdirSync, statSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("../..", import.meta.url));

/** The newest modification time among the files under a directory, skipping build output. */
function newestSource(directory: string): number {
  let newest = 0;
  for (const entry of readdirSync(directory, { withFileTypes: true })) {
    if (entry.name === "target" || entry.name.startsWith(".")) continue;
    const path = join(directory, entry.name);
    newest = Math.max(newest, entry.isDirectory() ? newestSource(path) : statSync(path).mtimeMs);
  }
  return newest;
}

/** Build checkers/<kind> unless every binary exists and is newer than every source file. */
export function ensureCheckerBuilt(kind: "rust" | "ocaml", binaries: readonly string[]): void {
  const sources = newestSource(join(root, "checkers", kind));
  if (binaries.every(binary => existsSync(binary) && statSync(binary).mtimeMs >= sources)) return;
  const build = spawnSync("bash", [`checkers/${kind}/build.sh`], { cwd: root, encoding: "utf8", timeout: 900_000 });
  assert.equal(build.status, 0, build.stderr);
}
