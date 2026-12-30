// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { parseTermSyntax, type TermGrammar, type TermSyntax } from "../src/surface/term-syntax.ts";
import { tokenize } from "../src/surface/term-parser.ts";

const infix: Record<string, { precedence: number; associativity: "left" | "right" | "none" }> = {
  "+": { precedence: 65, associativity: "left" }, "-": { precedence: 65, associativity: "left" },
  "*": { precedence: 70, associativity: "left" }, "^": { precedence: 75, associativity: "right" },
  "↦": { precedence: 72, associativity: "right" }, "choose": { precedence: 80, associativity: "none" },
};
const grammar: TermGrammar = {
  infix: token => infix[token] ? { ...infix[token]!, ringPower: false } : undefined,
  prefix: token => token === "-" ? 75 : undefined,
  postfix: token => token === "!" ? 90 : undefined,
  indexedPostfix: () => undefined,
  constant: () => false,
  binder: token => token === "∑" ? 70 : undefined,
};
const operators = [...Object.keys(infix), "!", "∑", "↦", "∈", "<"];
const read = (text: string): TermSyntax => parseTermSyntax(tokenize(text, 1, operators), grammar);
/** The tree written back with every operator application parenthesized. */
const show = (term: TermSyntax): string => {
  switch (term.kind) {
    case "name": case "numeral": return term.text;
    case "infix": return `(${show(term.left)} ${term.token} ${show(term.right)})`;
    case "prefix": return `(${term.token}${show(term.operand)})`;
    case "postfix": return `(${show(term.operand)}${term.token})`;
    case "group": return term.second ? `⟨${show(term.first)}, ${show(term.second)}⟩` : term.annotation ? `${show(term.first)}:${term.annotation}` : show(term.first);
    case "call": return `${term.name}(${(term.args ?? []).map(show).join(", ")})`;
    case "apply": return `${show(term.fn)}@(${term.args.map(show).join(", ")})`;
    case "index": return `${show(term.base)}[${term.items.map(show).join(", ")}]`;
    case "lambda": return `λ${term.variable}∈${show(term.domain)}.${show(term.body)}`;
    case "binder": return `∑${term.variable}${term.relation}${show(term.bound)}.${show(term.body)}`;
    case "finiteSet": return `{${term.items.map(show).join(", ")}}`;
    default: return term.kind;
  }
};

test("precedence and associativity come from the grammar", () => {
  assert.equal(show(read("a + b * c ^ d ^ e")), "(a + (b * (c ^ (d ^ e))))");
  assert.equal(show(read("a - b - c")), "((a - b) - c)");
  assert.equal(show(read("-a * b")), "((-a) * b)");
  assert.equal(show(read("n! + 1")), "((n!) + 1)");
});

test("groups, pairs, annotations, applications, and indices", () => {
  assert.equal(show(read("f(a, b)(c)[i]")), "f(a, b)@(c)[i]");
  assert.equal(show(read("(a, b)")), "⟨a, b⟩");
  assert.equal(show(read("(x - 1 : R)")), "(x - 1):R");
  assert.equal(show(read("{a, b}")), "{a, b}");
});

test("a lambda's domain stops at the maplet, and a big operator's body at its precedence", () => {
  assert.equal(show(read("(x ∈ A ↦ x + 1)")), "λx∈A.(x + 1)");
  assert.equal(show(read("∑ k < n, u(k) * v(k) + w")), "(∑k<n.(u(k) * v(k)) + w)");
});
