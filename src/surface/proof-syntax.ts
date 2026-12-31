// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The syntax of a proof expression, read into its parts: an inline script
// `by tactics` with an optional `: P`, a parenthesized application with
// projections `(thm with h).left`, an anonymous constructor `⟨a, b⟩`, and
// an application `thm{x := t}.forward at a, b with h, *`.

import { closingBracket } from "./declaration-syntax.ts";
import { splitAtFirstWord } from "./tactic-syntax.ts";

/** `by tactics` or `by tactics : P`. */
export interface ScriptProofSyntax {
  readonly kind: "script";
  /** The whole text after `by`. */
  readonly body: string;
  readonly script: string;
  /** The proposition after the last top-level ` : `, when one is written. */
  readonly ascription?: string;
}

/** `(application).left.forward` with an optional ` with …` or ` at …` after it. */
export interface ProjectedProofSyntax {
  readonly kind: "projected";
  /** The leading group, parentheses included. */
  readonly head: string;
  readonly projections: readonly ("left" | "right" | "forward" | "backward")[];
  /** The text from the ` with` or ` at` that follows, leading space included. */
  readonly rest?: string;
}

export interface ApplicationProofSyntax {
  readonly kind: "application";
  /** The reference with its direction, `thm.forward`. */
  readonly reference: string;
  readonly direction?: "forward" | "backward";
  readonly name: string;
  /** The text between the braces of `thm{x := t}`. */
  readonly implicit?: string;
  /** The text after ` at `. */
  readonly at?: string;
  /** The text after ` with `. */
  readonly with?: string;
}

export type ProofSyntax = ScriptProofSyntax | ProjectedProofSyntax | { readonly kind: "anonymous" } | ApplicationProofSyntax;

const PROJECTIONS = ["left", "right", "forward", "backward"] as const;

/** Read a proof expression whose outer parentheses are already removed. */
export function parseProofSyntax(source: string): ProofSyntax | undefined {
  const text = source.trim();
  if (/^by\s/u.test(text)) {
    const body = text.slice(2).trim();
    let depth = 0, cut = -1;
    for (let index = 0; index < body.length; index += 1) {
      const character = body[index]!;
      if ("([{⟨".includes(character)) depth += 1;
      else if (")]}⟩".includes(character)) depth -= 1;
      else if (depth === 0 && body.startsWith(" : ", index)) cut = index;
    }
    return cut > 0 ? { kind: "script", body, script: body.slice(0, cut), ascription: body.slice(cut + 3).trim() } : { kind: "script", body, script: body };
  }
  if (text.startsWith("(")) {
    const close = closingBracket(text, 0);
    if (close > 0) {
      let after = text.slice(close + 1);
      const projections: ProjectedProofSyntax["projections"][number][] = [];
      for (;;) {
        const part = PROJECTIONS.find(name => after.startsWith(`.${name}`) && !/[\p{L}\p{N}_']/u.test(after[name.length + 1] ?? ""));
        if (!part) break;
        projections.push(part);
        after = after.slice(part.length + 1);
      }
      if (!after && projections.length) return { kind: "projected", head: text.slice(0, close + 1), projections };
      if (/^\s+(?:with|at)\s+\S/u.test(after)) return { kind: "projected", head: text.slice(0, close + 1), projections, rest: after };
    }
  }
  if (text.startsWith("⟨") && text.endsWith("⟩")) return { kind: "anonymous" };
  const withSplit = splitAtFirstWord(text, "with");
  const application = withSplit ? withSplit.before : text;
  const atSplit = splitAtFirstWord(application, "at");
  const reference = (atSplit ? atSplit.before : application).trim();
  const direction = reference.endsWith(".forward") ? "forward" : reference.endsWith(".backward") ? "backward" : undefined;
  const undirected = direction ? reference.slice(0, -(direction.length + 1)) : reference;
  const brace = undirected.indexOf("{");
  const name = brace < 0 ? undirected : undirected.slice(0, brace);
  if (!name || /\s/u.test(name)) return undefined;
  if (brace >= 0 && closingBracket(undirected, brace) !== undirected.length - 1) return undefined;
  return {
    kind: "application", reference, ...(direction ? { direction } : {}), name,
    ...(brace >= 0 ? { implicit: undirected.slice(brace + 1, -1) } : {}),
    ...(atSplit ? { at: atSplit.after } : {}),
    ...(withSplit ? { with: withSplit.after } : {}),
  };
}
