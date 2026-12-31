// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The syntax of the formula forms that bind or apply, read token by token
// rather than matched by patterns: a quantifier with its bound names and
// the operator that decides its form, and a predicate application.

import { closingBracket } from "./declaration-syntax.ts";

/** How a quantifier binds its names. */
export type QuantifierForm =
  /** `∀ (a b ∈ A) (f : a ⟶ b), φ`: binder groups. */
  | "groups"
  /** `∀ f : A → B, φ`. */
  | "typed"
  /** `∀ k < n, φ` and `∀ k ≤ n, φ`. */
  | "ordered"
  /** `∀ X ⊆ V, φ`. */
  | "subset"
  /** `∀ a b ∈ A, φ` and `∀ a in A, φ`. */
  | "member"
  /** `∀ x, φ`. */
  | "plain";

export interface QuantifierSyntax {
  readonly universal: boolean;
  /** The keyword as written, `∀` or `forall`. */
  readonly keyword: string;
  readonly form: QuantifierForm;
  readonly names: readonly string[];
  /** `≤` or `<` for an ordered quantifier. */
  readonly relation?: "≤" | "<";
  /**
   * The text after the deciding operator: the binder groups for `groups`,
   * and for the others the bound (or type) and the body, `n, φ`, which the
   * caller divides at the top-level comma.
   */
  readonly rest: string;
}

const NAME = /^[\p{L}_][\p{L}\p{M}\p{N}_']*/u;

/** Read a quantifier at the start of a formula; undefined when it does not begin with one. */
export function quantifierSyntax(source: string): QuantifierSyntax | undefined {
  const keyword = ["forall", "exists", "∀", "∃"].find(word => source.startsWith(word) &&
    (word.length === 1 || !/[\p{L}\p{N}_']/u.test(source[word.length] ?? "")));
  if (!keyword) return undefined;
  const universal = keyword === "forall" || keyword === "∀";
  let at = keyword.length;
  const skip = (): void => { while (/\s/u.test(source[at] ?? "")) at += 1; };
  skip();
  if (source[at] === "(") return { universal, keyword, form: "groups", names: [], rest: source.slice(at) };
  const names: string[] = [];
  for (;;) {
    const match = NAME.exec(source.slice(at));
    if (!match) break;
    // `in` after a name is the membership word, not another name.
    if (names.length && match[0] === "in" && /\s/u.test(source[at + 2] ?? "")) break;
    names.push(match[0]);
    at += match[0].length;
    const before = at;
    skip();
    if (at === before) break;
  }
  if (!names.length) return undefined;
  const rest = (length: number): string => source.slice(at + length).trim();
  const next = source[at];
  if (next === ":" && source[at + 1] !== "=") return { universal, keyword, form: "typed", names, rest: rest(1) };
  if (next === "≤" || next === "<") return { universal, keyword, form: "ordered", names, relation: next, rest: rest(1) };
  if (next === "⊆") return { universal, keyword, form: "subset", names, rest: rest(1) };
  // A membership operator follows whitespace after the names.
  if (/\s/u.test(source[at - 1] ?? "") && next === "∈") return { universal, keyword, form: "member", names, rest: rest(1) };
  if (/\s/u.test(source[at - 1] ?? "") && source.startsWith("in", at) && /\s/u.test(source[at + 2] ?? "")) {
    return { universal, keyword, form: "member", names, rest: rest(2) };
  }
  if (next === "," && names.length === 1) return { universal, keyword, form: "plain", names, rest: rest(1) };
  return undefined;
}

/** A predicate application, `P(a, b)` or `P{A := X}(a)`: its name, implicit arguments, and arguments. */
export interface ApplicationSyntax {
  readonly name: string;
  readonly implicit?: string;
  readonly args: string;
}

/** Read a whole formula as an application, `Finite (ω)` with a space included. */
export function applicationSyntax(source: string): ApplicationSyntax | undefined {
  const name = /^[^\s({]+/u.exec(source)?.[0];
  if (!name) return undefined;
  let at = name.length;
  const skip = (): void => { while (/\s/u.test(source[at] ?? "")) at += 1; };
  skip();
  let implicit: string | undefined;
  if (source[at] === "{") {
    const end = closingBracket(source, at);
    if (end < 0) return undefined;
    implicit = source.slice(at + 1, end);
    at = end + 1;
    skip();
  }
  if (source[at] !== "(" || closingBracket(source, at) !== source.length - 1) return undefined;
  return { name, ...(implicit !== undefined ? { implicit } : {}), args: source.slice(at + 1, -1) };
}
