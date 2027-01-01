// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

/**
 * Set-builders by lifting. ZFC has no binders in terms, so a set-builder
 * `{x ∈ A | P(x)}` written inside a statement or a proof is a definitional
 * extension: a fresh operation symbol whose parameters are the parts of `A`
 * and `P` that mention neither `x` nor a variable `P` binds, defined by
 * Separation as `{x ∈ A | P}` over those parameters. The symbol is named by
 * the digest of that content, so the same set-builder is the same term in
 * every module, and the kernel admits an identical definition again as a
 * no-op. Its one law is the kernel's membership property of a Separation
 * definition,
 *
 *   σh.membership  ∀ā ∀x, x ∈ σh(ā) ↔ x ∈ A ∧ P[x]
 *
 * which every tactic already reads for a named set-builder; nothing about a
 * set-builder is trusted beyond the Separation event itself.
 */

import { and, app, eq, exists, forall, formulaEquals, freeTermVariables, iff, imp, or, pred, v, type Formula, type Term } from "./ast.ts";
import { sha256Hex } from "./hash.ts";
import { isLiftedSeparation, KernelError, liftedSeparationListeners, type Kernel } from "./kernel.ts";
import { registerSeparationDisplay } from "./pretty.ts";

// Record how each lifted separation reads, whether lifted here or replayed.
liftedSeparationListeners.push(({ name, parameters, element, bound, condition }) => {
  registerSeparationDisplay(name, parameters, element, bound, condition);
});

/** The variables of a lifted definition, chosen so no library binder captures them. */
const ELEMENT = "σx";
const parameterName = (index: number): string => `σa${index + 1}`;
/** The condition's own binders, named by their depth, so α-variants agree. */
const binderName = (depth: number): string => `σb${depth + 1}`;

export interface LiftedSeparation {
  /** The lifted symbol, `σ` and sixteen hexadecimal digits. */
  readonly name: string;
  /** The set-builder as a term: the symbol applied to the parts it abstracts. */
  readonly term: Term;
  /** The parts abstracted, in parameter order. */
  readonly arguments: readonly Term[];
  /** The bound and condition over the canonical parameters and element. */
  readonly bound: Term;
  readonly condition: Formula;
}

const termKey = (term: Term): string => term.tag === "var" ? `v:${term.name}` : term.tag === "nat" ? `n:${term.value}`
  : `a:${term.fn}(${term.args.map(termKey).join(",")})`;

const formulaKey = (formula: Formula): string => {
  switch (formula.tag) {
    case "bottom": return "⊥";
    case "eq": return `=(${termKey(formula.left)},${termKey(formula.right)})`;
    case "pred": return `p:${formula.pred}(${formula.args.map(termKey).join(",")})`;
    case "forall": case "exists": return `${formula.tag}:${formula.variable}.${formulaKey(formula.body)}`;
    default: return `${formula.tag}(${formulaKey(formula.left)},${formulaKey(formula.right)})`;
  }
};

/**
 * Abstract the set-builder `{variable ∈ bound | condition}`: every maximal
 * subterm that mentions neither the variable nor a variable the condition
 * binds, and has a free variable, becomes a parameter, equal subterms one
 * parameter; closed subterms stay in place. The condition's binders are
 * renamed by depth.
 */
export function abstractSeparation(variable: string, bound: Term, condition: Formula):
  { readonly bound: Term; readonly condition: Formula; readonly arguments: readonly Term[] } {
  const parameters = new Map<string, number>();
  const arguments_: Term[] = [];
  // Local names: the element and the binders in scope, to their canonical names.
  const walkTerm = (term: Term, local: ReadonlyMap<string, string>): Term => {
    const free = freeTermVariables(term);
    if (![...free].some(name => local.has(name))) {
      if (free.size === 0) return term;
      const key = termKey(term);
      let index = parameters.get(key);
      if (index === undefined) { index = arguments_.length; parameters.set(key, index); arguments_.push(term); }
      return v(parameterName(index));
    }
    if (term.tag === "var") return v(local.get(term.name)!);
    if (term.tag !== "app") return term;
    return app(term.fn, ...term.args.map(argument => walkTerm(argument, local)));
  };
  const walkFormula = (formula: Formula, local: ReadonlyMap<string, string>, depth: number): Formula => {
    switch (formula.tag) {
      case "bottom": return formula;
      case "eq": return eq(walkTerm(formula.left, local), walkTerm(formula.right, local));
      case "pred": return pred(formula.pred, ...formula.args.map(argument => walkTerm(argument, local)));
      case "forall": case "exists": {
        const inner = new Map(local); inner.set(formula.variable, binderName(depth));
        const body = walkFormula(formula.body, inner, depth + 1);
        return formula.tag === "forall" ? forall(binderName(depth), body) : exists(binderName(depth), body);
      }
      case "imp": return imp(walkFormula(formula.left, local, depth), walkFormula(formula.right, local, depth));
      case "and": return and(walkFormula(formula.left, local, depth), walkFormula(formula.right, local, depth));
      case "or": return or(walkFormula(formula.left, local, depth), walkFormula(formula.right, local, depth));
      case "iff": return iff(walkFormula(formula.left, local, depth), walkFormula(formula.right, local, depth));
    }
  };
  // The bound cannot mention the bound variable.
  if (freeTermVariables(bound).has(variable)) throw new KernelError(`the bound of a set-builder cannot mention its variable ${variable}`);
  const canonicalBound = walkTerm(bound, new Map());
  const canonicalCondition = walkFormula(condition, new Map([[variable, ELEMENT]]), 0);
  return { bound: canonicalBound, condition: canonicalCondition, arguments: arguments_ };
}

/** The content name of an abstracted set-builder. */
export function separationName(arity: number, bound: Term, condition: Formula): string {
  return `σ${sha256Hex(`grace17.separation/1\u0000${arity}\u0000${termKey(bound)}\u0000${formulaKey(condition)}`).slice(0, 16)}`;
}

/**
 * Lift `{variable ∈ bound | condition}`, defining the symbol by Separation
 * when the environment does not have it yet, and return the set as a term.
 */
export function liftSeparation(kernel: Kernel, variable: string, bound: Term, condition: Formula): LiftedSeparation {
  const abstracted = abstractSeparation(variable, bound, condition);
  const parameters = abstracted.arguments.map((_, index) => parameterName(index));
  const name = separationName(parameters.length, abstracted.bound, abstracted.condition);
  if (!isLiftedSeparation(name)) throw new KernelError(`malformed set-builder name ${name}`);
  const result: LiftedSeparation = {
    name, term: app(name, ...abstracted.arguments), arguments: abstracted.arguments,
    bound: abstracted.bound, condition: abstracted.condition,
  };
  const existing = kernel.definitions.get(name);
  if (!existing) kernel.defineSubset(name, parameters, ELEMENT, abstracted.bound, abstracted.condition);
  else {
    // The name is a 64-bit digest of the content: a symbol already holding
    // it must be this set-builder, which its membership law confirms. A
    // collision is reported, never reused.
    const expected = [...parameters, ELEMENT].reduceRight<Formula>((inner, parameter) => forall(parameter, inner),
      iff(pred("in", v(ELEMENT), app(name, ...parameters.map(v))), and(pred("in", v(ELEMENT), abstracted.bound), abstracted.condition)));
    const membership = existing.properties.get("membership");
    if (existing.kind !== "separation" || !membership || !formulaEquals(membership, expected)) {
      throw new KernelError(`the set-builder name ${name} already names a different set; its content digest collides`);
    }
  }
  return result;
}
