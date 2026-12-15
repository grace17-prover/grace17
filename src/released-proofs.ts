// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// What a batch check keeps of a theorem whose proof it released
// (Kernel.releaseTheoremProofs): what the proof cites, so the dependencies
// of a theorem that cites it, and its audit, are those its proof gives.
// The record is untrusted provenance, as a tactic trace is; nothing the
// kernel checks reads it.

import type { DeclarationFacts } from "./axiom-audit.ts";
import type { ProofDependencies } from "./export.ts";
import type { Kernel } from "./kernel.ts";

export interface ReleasedTheorem {
  /**
   * The axioms, definition properties, and theorems the proof cites itself,
   * without those of the theorems it cites.
   */
  readonly cites: ProofDependencies;
  /** The theorems the proof cites by name, whose dependencies are its own. */
  readonly merges: readonly string[];
  /** The theorem's facts for an audit, kept when audits are asked for. */
  readonly audit?: DeclarationFacts;
}

const registries = new WeakMap<Kernel, ReadonlyMap<string, ReleasedTheorem>>();

/** The released theorems of a kernel, by name. */
export function releasedTheorems(kernel: Kernel): ReadonlyMap<string, ReleasedTheorem> | undefined {
  return registries.get(kernel);
}

/**
 * Attach the records of released theorems to a kernel. A continued check
 * attaches the same records to each fork it keeps, so the kernel it ends
 * with holds them all.
 */
export function attachReleasedTheorems(kernel: Kernel, released: ReadonlyMap<string, ReleasedTheorem>): void {
  registries.set(kernel, released);
}
