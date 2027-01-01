// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The syntax of a term, read into a tree before any sort is decided. The
// notation in scope fixes the tokens and their precedences, but not which
// declaration of a token is meant: that is elaboration's choice. A form
// whose meaning depends on sorts, t[…] as a ring numeral or an
// application, is one neutral node here.

import type { Token } from "./formula-parser.ts";
import { QUALIFIED_IDENTIFIER } from "./syntax.ts";

/** Token offsets of a node: the first token and one past the last. */
export interface TokenSpan {
  readonly first: number;
  readonly last: number;
}

export type TermSyntax = TokenSpan & (
  | { readonly kind: "name"; readonly text: string }
  | { readonly kind: "numeral"; readonly text: string }
  | { readonly kind: "empty" }
  /** `(t)`, `(a, b)`, and `(t : R)`. */
  | { readonly kind: "group"; readonly head: TermSyntax; readonly second?: TermSyntax; readonly annotation?: string }
  /** `if c then a else b`, read as a whole by the conditional reader. */
  | { readonly kind: "conditional" }
  /** `(x ∈ A ↦ e)`. */
  | { readonly kind: "lambda"; readonly variable: string; readonly domain?: TermSyntax; readonly body: TermSyntax }
  | { readonly kind: "list"; readonly items: readonly TermSyntax[] }
  | { readonly kind: "finiteSet"; readonly items: readonly TermSyntax[] }
  | { readonly kind: "union"; readonly operand: TermSyntax }
  | { readonly kind: "integral"; readonly lower: TermSyntax; readonly upper: TermSyntax; readonly integrand: TermSyntax }
  | { readonly kind: "equivalenceClass"; readonly representative: TermSyntax; readonly carrier: TermSyntax; readonly relation: TermSyntax }
  /** `∑ k < n, body`. */
  | { readonly kind: "binder"; readonly token: string; readonly variable: string; readonly relation: string;
      readonly bound: TermSyntax; readonly body: TermSyntax }
  | { readonly kind: "constant"; readonly token: string }
  | { readonly kind: "prefix"; readonly token: string; readonly operand: TermSyntax }
  /** `f(a, b)` and `f{A := X}(a)` for a name `f`. */
  | { readonly kind: "call"; readonly name: string; readonly implicit?: readonly { readonly name?: string; readonly value: TermSyntax }[];
      readonly args?: readonly TermSyntax[] }
  /** `t(a)` and `t(a, b)` after a term that is not a name. */
  | { readonly kind: "apply"; readonly fn: TermSyntax; readonly args: readonly TermSyntax[] }
  /** `t[i]`, `t[i, j]`, a subscript, and a ring numeral `R[2]`. */
  | { readonly kind: "index"; readonly base: TermSyntax; readonly items: readonly TermSyntax[] }
  | { readonly kind: "postfix"; readonly token: string; readonly operand: TermSyntax; readonly index?: TermSyntax }
  | { readonly kind: "infix"; readonly token: string; readonly left: TermSyntax; readonly right: TermSyntax }
);

/** What the notation in scope says about tokens: their fixity and precedence. */
export interface TermGrammar {
  /** Infix tokens; `exponent` is true inside a ring power's exponent. */
  readonly infix: (token: string, exponent: boolean) => { readonly precedence: number; readonly associativity: "left" | "right" | "none"; readonly ringPower: boolean } | undefined;
  readonly prefix: (token: string, exponent: boolean) => number | undefined;
  readonly postfix: (token: string) => number | undefined;
  /** Indexed postfix tokens, `⁽_⁾`: their halves and precedence. */
  readonly indexedPostfix: (token: string) => { readonly open: string; readonly close: string; readonly precedence: number } | undefined;
  readonly constant: (token: string) => boolean;
  /** Big operators, `∑`: the precedence their body extends to. */
  readonly binder: (token: string) => number | undefined;
}

export class TermSyntaxError extends Error {
  readonly token: number;
  constructor(message: string, token: number) { super(message); this.token = token; }
}

const IDENTIFIER = /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u;

/** Read a whole token list as one term. */
export function parseTermSyntax(tokens: readonly Token[], grammar: TermGrammar): TermSyntax {
  let cursor = 0;
  let exponentDepth = 0;
  const peek = (offset = 0): string | undefined => tokens[cursor + offset]?.text;
  const take = (expected?: string): string => {
    const token = tokens[cursor];
    if (!token || (expected !== undefined && token.text !== expected)) {
      throw new TermSyntaxError(expected ? `expected ${expected}` : "unexpected end of term", cursor);
    }
    cursor += 1;
    return token.text;
  };
  const node = <T extends object>(first: number, value: T): T & TokenSpan => ({ first, last: cursor, ...value });
  const list = (close: string): TermSyntax[] => {
    const items: TermSyntax[] = [];
    if (peek() !== close) {
      for (;;) {
        items.push(expression(0));
        if (peek() !== ",") break;
        take(",");
      }
    }
    take(close);
    return items;
  };
  // A lambda, (x ∈ A ↦ e): a fresh name and ∈ open the group, and ↦ at its
  // top level separates the domain from the body. Without the domain,
  // (x ↦ y) is the maplet, the pair x ↦ y of a graph; a lambda that takes
  // its domain from its position is written fun x => e or λ x, e.
  const lambdaAhead = (): boolean => {
    if (!IDENTIFIER.test(peek(1) ?? "")) return false;
    if (peek(2) !== "∈") return false;
    let depth = 0;
    let arrow = false;
    for (let index = cursor + 3; index < tokens.length; index += 1) {
      const item = tokens[index]!.text;
      if (item === "(" || item === "[" || item === "{" || item === "⟦") depth += 1;
      else if (item === ")" || item === "]" || item === "}" || item === "⟧") {
        if (depth === 0) return arrow;
        depth -= 1;
      } else if (item === "↦" && depth === 0) arrow = true;
    }
    return false;
  };
  const primary = (stop?: string): TermSyntax => {
    const first = cursor;
    const token = peek();
    if (token === undefined) throw new TermSyntaxError("unexpected end of term", cursor);
    const binderPrecedence = grammar.binder(token);
    if (binderPrecedence !== undefined) {
      take();
      const variable = take();
      if (!IDENTIFIER.test(variable)) throw new TermSyntaxError(`${token} binds a name`, cursor - 1);
      const relation = take();
      if (relation !== "<" && relation !== "≤") throw new TermSyntaxError(`expected < or ≤ after ${token} ${variable}`, cursor - 1);
      const bound = expression(0);
      take(",");
      const body = expression(binderPrecedence, stop);
      return node(first, { kind: "binder", token, variable, relation, bound, body });
    }
    // A conditional extends to the end of the group it stands in.
    if (token === "if") {
      let depth = 0;
      while (cursor < tokens.length) {
        const item = tokens[cursor]!.text;
        if (item === "(" || item === "[" || item === "{" || item === "⟦") depth += 1;
        else if (item === ")" || item === "]" || item === "}" || item === "⟧" || (item === "," && depth === 0)) {
          if (depth === 0) break;
          depth -= 1;
        }
        cursor += 1;
      }
      return node(first, { kind: "conditional" });
    }
    if (grammar.constant(token)) { take(); return node(first, { kind: "constant", token }); }
    const prefix = grammar.prefix(token, exponentDepth > 0);
    if (prefix !== undefined) {
      take();
      const operand = expression(prefix, stop);
      return node(first, { kind: "prefix", token, operand });
    }
    if (token === "⋃") {
      take();
      const operand = atom();
      return node(first, { kind: "union", operand });
    }
    if (token === "∫") {
      take();
      take("[");
      const lower = expression(0);
      take(",");
      const upper = expression(0);
      take("]");
      const integrand = expression(90, stop);
      return node(first, { kind: "integral", lower, upper, integrand });
    }
    if (token === "⟦") {
      take();
      const representative = expression(0);
      take("⟧");
      take("[");
      const carrier = expression(0);
      take(",");
      const relation = expression(0);
      take("]");
      return node(first, { kind: "equivalenceClass", representative, carrier, relation });
    }
    // |t| is the absolute value, as on paper: the bars close at the next
    // bar the term inside does not use. A library declares it per sort as
    // the prefix notation "|·|", integerAbs for Integer and abs for Real;
    // with no declaration in scope it is abs(t).
    if (token === "|") {
      take();
      const inner = expression(0, "|");
      take("|");
      if (grammar.prefix("|·|", false) !== undefined) return node(first, { kind: "prefix", token: "|·|", operand: inner });
      return node(first, { kind: "call", name: "abs", args: [inner] });
    }
    // λ x ∈ A, e and fun x ∈ A => e: the same lambda, with the domain
    // optional; the body runs to the end of the enclosing group.
    if ((token === "λ" || token === "fun") && IDENTIFIER.test(peek(1) ?? "") &&
        ["∈", ",", "=>", "↦"].includes(peek(2) ?? "")) {
      take();
      const variable = take();
      const arrows = token === "λ" ? [","] : ["=>", "↦"];
      // The arrow this lambda uses: the first of its arrows at the top level.
      let stop = arrows[0]!;
      for (let index = cursor, depth = 0; index < tokens.length; index += 1) {
        const item = tokens[index]!.text;
        if (item === "(" || item === "[" || item === "{" || item === "⟦") depth += 1;
        else if (item === ")" || item === "]" || item === "}" || item === "⟧") { if (depth === 0) break; depth -= 1; }
        else if (depth === 0 && arrows.includes(item)) { stop = item; break; }
      }
      let domain: TermSyntax | undefined;
      if (peek() === "∈") { take("∈"); domain = expression(0, stop); }
      if (!arrows.includes(peek() ?? "")) throw new TermSyntaxError(`expected ${arrows.join(" or ")} after the variable of ${token}`, cursor);
      take();
      const body = expression(0);
      return node(first, { kind: "lambda", variable, ...(domain ? { domain } : {}), body });
    }
    if (token === "[") { take(); return node(first, { kind: "list", items: list("]") }); }
    if (token === "{") { take(); return node(first, { kind: "finiteSet", items: list("}") }); }
    if (token === "(") {
      if (lambdaAhead()) {
        take("(");
        const variable = take();
        let domain: TermSyntax | undefined;
        if (peek() === "∈") { take("∈"); domain = expression(0, "↦"); }
        take("↦");
        const body = expression(0);
        take(")");
        return node(first, { kind: "lambda", variable, ...(domain ? { domain } : {}), body });
      }
      take("(");
      const firstTerm = /^\d+$/u.test(peek() ?? "") && peek(1) === ":"
        ? (() => { const start = cursor; return node(start, { kind: "numeral" as const, text: take() }); })()
        : expression(0);
      if (peek() === ",") {
        take(",");
        const second = expression(0);
        take(")");
        return node(first, { kind: "group", head: firstTerm, second });
      }
      if (peek() === ":") {
        take(":");
        const annotation = take();
        take(")");
        return node(first, { kind: "group", head: firstTerm, annotation });
      }
      take(")");
      return node(first, { kind: "group", head: firstTerm });
    }
    take();
    if (token === "∅") return node(first, { kind: "empty" });
    if (/^\d+$/u.test(token)) return node(first, { kind: "numeral", text: token });
    if (!QUALIFIED_IDENTIFIER.test(token)) throw new TermSyntaxError(`unexpected token ${token}`, first);
    let implicit: { name?: string; value: TermSyntax }[] | undefined;
    if (peek() === "{") {
      take("{");
      implicit = [];
      if (peek() !== "}") {
        for (;;) {
          let name: string | undefined;
          if (peek(1) === ":=") { name = take(); take(":="); }
          implicit.push({ ...(name !== undefined ? { name } : {}), value: expression(0) });
          if (peek() !== ",") break;
          take(",");
        }
      }
      take("}");
    }
    if (peek() === "(") {
      take("(");
      const args = list(")");
      return node(first, { kind: "call", name: token, ...(implicit ? { implicit } : {}), args });
    }
    if (implicit) return node(first, { kind: "call", name: token, implicit });
    return node(first, { kind: "name", text: token });
  };
  const atom = (): TermSyntax => applied(primary());
  const applied = (base: TermSyntax): TermSyntax => {
    let result = base;
    while (peek() === "[" || peek() === "(") {
      const first = result.first;
      if (peek() === "(") {
        take("(");
        const args = [expression(0)];
        if (peek() === ",") { take(","); args.push(expression(0)); }
        take(")");
        result = node(first, { kind: "apply", fn: result, args });
        continue;
      }
      take("[");
      const items = [expression(0)];
      if (peek() === ",") { take(","); items.push(expression(0)); }
      take("]");
      result = node(first, { kind: "index", base: result, items });
    }
    return result;
  };
  const expression = (minimum: number, stop?: string): TermSyntax => {
    let left = applied(primary(stop));
    for (;;) {
      const token = peek();
      if (token === undefined || token === stop) break;
      const indexed = grammar.indexedPostfix(token);
      if (indexed && indexed.precedence >= minimum) {
        take(indexed.open);
        const index = expression(0);
        take(indexed.close);
        left = applied(node(left.first, { kind: "postfix", token, operand: left, index }));
        continue;
      }
      const postfix = grammar.postfix(token);
      if (postfix !== undefined && postfix >= minimum) {
        take();
        left = applied(node(left.first, { kind: "postfix", token, operand: left }));
        continue;
      }
      const infix = grammar.infix(token, exponentDepth > 0);
      if (!infix || infix.precedence < minimum) break;
      take();
      if (infix.ringPower) exponentDepth += 1;
      let right: TermSyntax;
      try {
        right = expression(infix.ringPower ? infix.precedence : infix.associativity === "left" ? infix.precedence + 1 : infix.precedence, stop);
      } finally { if (infix.ringPower) exponentDepth -= 1; }
      left = node(left.first, { kind: "infix", token, left, right });
    }
    return left;
  };
  const result = expression(0);
  if (cursor !== tokens.length) throw new TermSyntaxError(`unexpected token ${tokens[cursor]!.text}`, cursor);
  return result;
}
