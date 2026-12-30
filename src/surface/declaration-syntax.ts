// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The syntax of declaration headings, read into a tree rather than matched
// by patterns: `defgraph f (A : Set) (x y ∈ A) : B := value` is a keyword,
// a name, binder groups, a result type, and a value, each with the offsets
// of its text in the heading.

/** A stretch of the heading: its text and where it starts and ends. */
export interface HeadingText {
  readonly text: string;
  readonly start: number;
  readonly end: number;
}

/** A parenthesized or braced group, `(A B : Set)` or `{R : Ring}` or `(x y ∈ A)`. */
export interface BinderGroupSyntax {
  readonly open: "(" | "{";
  /** The text between the brackets. */
  readonly inner: HeadingText;
  /** The whole group, brackets included. */
  readonly whole: HeadingText;
  /** For a group `(x y ∈ A)`: the bound names and the domain. */
  readonly member?: { readonly names: readonly string[]; readonly domain: HeadingText };
  /** For a group `(x y : T)`: the bound names and the type. */
  readonly typed?: { readonly names: readonly string[]; readonly type: HeadingText };
}

/** A declaration heading: `keyword name groups [: type] [:= value]`. */
export interface DeclarationHeading {
  readonly modifiers: readonly string[];
  readonly keyword: string;
  readonly name?: HeadingText;
  readonly groups: readonly BinderGroupSyntax[];
  /** The text after the groups and before `:` or `:=` that no group took. */
  readonly between?: HeadingText;
  readonly resultType?: HeadingText;
  readonly value?: HeadingText;
}

const MODIFIERS = new Set(["private", "noncomputable", "transfinite", "foundation", "well-founded"]);
const OPENING: Readonly<Record<string, string>> = { "(": ")", "{": "}", "[": "]", "⟨": "⟩" };
const CLOSING = new Set(Object.values(OPENING));
const IDENTIFIER = /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u;

/**
 * The offset of the bracket closing the one at `start`, over nested brackets
 * of every kind and quoted strings; -1 when it is not closed.
 */
export function closingBracket(text: string, start: number): number {
  const stack: string[] = [];
  for (let index = start; index < text.length; index += 1) {
    const char = text[index]!;
    if (char === "\"") {
      const end = text.indexOf("\"", index + 1);
      if (end < 0) return -1;
      index = end;
      continue;
    }
    if (OPENING[char]) stack.push(OPENING[char]!);
    else if (CLOSING.has(char)) {
      if (stack.pop() !== char) return -1;
      if (!stack.length) return index;
    }
  }
  return -1;
}

/**
 * The offset of `token` at bracket depth zero from `from` on, or -1. A `:`
 * is not found inside `:=`, and `:=` is found only whole.
 */
export function topLevelIndex(text: string, token: string, from = 0): number {
  for (let index = from; index < text.length; index += 1) {
    const char = text[index]!;
    if (char === "\"") {
      const end = text.indexOf("\"", index + 1);
      if (end < 0) return -1;
      index = end;
      continue;
    }
    if (OPENING[char]) {
      const end = closingBracket(text, index);
      if (end < 0) return -1;
      index = end;
      continue;
    }
    if (text.startsWith(token, index)) {
      if (token === ":" && text[index + 1] === "=") { index += 1; continue; }
      return index;
    }
  }
  return -1;
}

const slice = (text: string, start: number, end: number): HeadingText => {
  let from = start, to = end;
  while (from < to && /\s/u.test(text[from]!)) from += 1;
  while (to > from && /\s/u.test(text[to - 1]!)) to -= 1;
  return { text: text.slice(from, to), start: from, end: to };
};

/** The names before a top-level separator, `x y` in `x y ∈ A`, if they are all identifiers. */
function boundNames(text: string): string[] | undefined {
  const names = text.trim().split(/\s+/u).filter(Boolean);
  return names.length && names.every(name => IDENTIFIER.test(name)) ? names : undefined;
}

function binderGroup(heading: string, start: number, end: number): BinderGroupSyntax {
  const open = heading[start] as "(" | "{";
  const inner = slice(heading, start + 1, end);
  const whole = { text: heading.slice(start, end + 1), start, end: end + 1 };
  const member = topLevelIndex(inner.text, "∈");
  if (member >= 0) {
    const names = boundNames(inner.text.slice(0, member));
    if (names) return { open, inner, whole, member: { names, domain: slice(heading, inner.start + member + 1, inner.end) } };
  }
  const colon = topLevelIndex(inner.text, ":");
  if (colon >= 0) {
    const names = boundNames(inner.text.slice(0, colon));
    if (names) return { open, inner, whole, typed: { names, type: slice(heading, inner.start + colon + 1, inner.end) } };
  }
  return { open, inner, whole };
}

/**
 * Read a heading: the modifiers, the keyword, the name, the binder groups,
 * then `: type` and `:= value` at bracket depth zero.
 */
export function parseDeclarationHeading(heading: string): DeclarationHeading {
  const modifiers: string[] = [];
  let at = 0;
  const word = (): HeadingText | undefined => {
    while (/\s/u.test(heading[at] ?? "")) at += 1;
    const match = /^[^\s(){}[\]⟨⟩:]+/u.exec(heading.slice(at));
    if (!match) return undefined;
    const result = { text: match[0], start: at, end: at + match[0].length };
    at += match[0].length;
    return result;
  };
  let keyword = word();
  while (keyword && MODIFIERS.has(keyword.text)) { modifiers.push(keyword.text); keyword = word(); }
  const name = word();
  const groups: BinderGroupSyntax[] = [];
  for (;;) {
    while (/\s/u.test(heading[at] ?? "")) at += 1;
    const open = heading[at];
    if (open !== "(" && open !== "{") break;
    const end = closingBracket(heading, at);
    if (end < 0) break;
    groups.push(binderGroup(heading, at, end));
    at = end + 1;
  }
  const define = topLevelIndex(heading, ":=", at);
  const typeEnd = define >= 0 ? define : heading.length;
  const colon = topLevelIndex(heading.slice(0, typeEnd), ":", at);
  const betweenEnd = colon >= 0 ? colon : typeEnd;
  const between = slice(heading, at, betweenEnd);
  return {
    modifiers, keyword: keyword?.text ?? "",
    ...(name ? { name } : {}),
    groups,
    ...(between.text ? { between } : {}),
    ...(colon >= 0 ? { resultType: slice(heading, colon + 1, typeEnd) } : {}),
    ...(define >= 0 ? { value: slice(heading, define + 2, heading.length) } : {}),
  };
}

/** A clause `requires name : formula` or `requires formula`. */
export interface RequiresClause {
  readonly name?: string;
  readonly formula: string;
}

/**
 * Read a requires clause. A leading identifier followed by `:` names the
 * premise; otherwise the whole text after `requires` is the formula.
 */
export function requiresClause(text: string): RequiresClause | undefined {
  const keyword = /^requires\s+/u.exec(text);
  if (!keyword) return undefined;
  const rest = text.slice(keyword[0].length);
  const named = /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*:(?!=)\s*/u.exec(rest);
  if (named) return { name: named[1]!, formula: rest.slice(named[0].length) };
  return rest ? { formula: rest } : undefined;
}

/** The name a requires clause gives its premise, if any. */
export function requiresName(text: string): string | undefined {
  return requiresClause(text)?.name;
}
