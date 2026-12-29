// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

/**
 * Lambdas by lifting. ZFC has no binders in terms, so a lambda
 * `(x ∈ A ↦ e)` is a definitional extension: a fresh operation symbol whose
 * parameters are the parts of `A` and `e` that do not mention `x`, defined by
 * Replacement as the set of pairs `{(x, e) | x ∈ A}`. The symbol is named by
 * the digest of that content, so the same lambda is the same term in every
 * module, and the kernel admits an identical definition again as a no-op.
 *
 * Its three laws are kernel-checked theorems built here as proof terms from
 * the definition's membership property and the generic facts of
 * Grace.Cumulus.Set.Lambda; nothing about a lambda is trusted:
 *
 *   λh.member  ∀ā ∀t, t ∈ A → (t, e[t]) ∈ λh(ā)
 *   λh.lambda  ∀ā, LambdaOn(λh(ā), A)
 *   λh.value   ∀ā ∀t, t ∈ A → λh(ā)(t) = e[t]
 *   λh.function_between
 *              ∀ā ∀B, (∀ t ∈ A, e[t] ∈ B) → FunctionBetween(λh(ā), A, B)
 */

import {
  and, app, eq, forall, formulaEquals, freeTermVariables, imp, pred, substituteFormula, substituteTerm, v,
  type Formula, type Term,
} from "./ast.ts";
import {
  andElimLeft, andElimRight, andIntro, assume, definition, eqElim, existsElim, existsIntro, forallElim,
  forallIntro, iffElimLeft, iffElimRight, impElim, impIntro, refl, symm, theorem, trans, type Proof,
} from "./proof.ts";
import { sha256Hex } from "./hash.ts";
import { isLiftedSymbol, KernelError, liftedDefinitionListeners, type Kernel } from "./kernel.ts";
import { registerLambdaDisplay } from "./pretty.ts";

/** The library facts a lambda's laws are proved from. */
export const LAMBDA_MODULE = "Grace.Cumulus.Set.Lambda";
const LAMBDA_ON = `${LAMBDA_MODULE}.LambdaOn`;
const LAMBDA_APPLY = `${LAMBDA_MODULE}.LambdaOn.apply`;
const LAMBDA_FUNCTION_BETWEEN = `${LAMBDA_MODULE}.LambdaOn.function_between`;
const FUNCTIONAL = "Grace.Cumulus.Set.Relation.Functional";
const PAIR_INJECTIVE = "Grace.Cumulus.Set.Relation.orderedPair.injective";

// Record how each lifted lambda reads, whether lifted here or replayed.
liftedDefinitionListeners.push(({ name, parameters, domain, input, relation }) => {
  if (relation.tag === "eq" && relation.left.tag === "app" && relation.left.fn === "orderedPair") {
    registerLambdaDisplay(name, parameters, input, domain, relation.left.args[1]!);
  }
});

/** The variables of a lifted definition, chosen so no library binder captures them. */
const INPUT = "λx";
const OUTPUT = "λy";
const parameterName = (index: number): string => `λa${index + 1}`;

export interface LiftedLambda {
  /** The lifted symbol, `λ` and sixteen hexadecimal digits. */
  readonly name: string;
  /** The lambda as a term: the symbol applied to the parts it abstracts. */
  readonly term: Term;
  /** The parts abstracted, in parameter order. */
  readonly arguments: readonly Term[];
  /** The domain and body over the canonical parameters and input. */
  readonly domain: Term;
  readonly body: Term;
}

const mentions = (term: Term, variable: string): boolean => freeTermVariables(term).has(variable);

const termKey = (term: Term): string => term.tag === "var" ? `v:${term.name}` : term.tag === "nat" ? `n:${term.value}`
  : `a:${term.fn}(${term.args.map(termKey).join(",")})`;

/**
 * Abstract the lambda `(variable ∈ domain ↦ body)`: every maximal subterm
 * that does not mention the variable and has a free variable becomes a
 * parameter, equal subterms one parameter; closed subterms stay in place.
 */
export function abstractLambda(variable: string, domain: Term, body: Term):
  { readonly domain: Term; readonly body: Term; readonly arguments: readonly Term[] } {
  const parameters = new Map<string, number>();
  const arguments_: Term[] = [];
  const walk = (term: Term): Term => {
    if (term.tag === "var" && term.name === variable) return v(INPUT);
    if (!mentions(term, variable)) {
      if (freeTermVariables(term).size === 0) return term;
      const key = termKey(term);
      let index = parameters.get(key);
      if (index === undefined) { index = arguments_.length; parameters.set(key, index); arguments_.push(term); }
      return v(parameterName(index));
    }
    if (term.tag !== "app") return term;
    return app(term.fn, ...term.args.map(walk));
  };
  // The domain cannot mention the bound variable.
  if (mentions(domain, variable)) throw new KernelError(`the domain of a lambda cannot mention its variable ${variable}`);
  const canonicalDomain = walk(domain);
  const canonicalBody = walk(body);
  return { domain: canonicalDomain, body: canonicalBody, arguments: arguments_ };
}

/** The content name of an abstracted lambda. */
export function lambdaName(arity: number, domain: Term, body: Term): string {
  return `λ${sha256Hex(`grace17.lambda/1\u0000${arity}\u0000${termKey(domain)}\u0000${termKey(body)}`).slice(0, 16)}`;
}

/** Instantiate the outermost universal quantifiers of a proof. */
const at = (proof: Proof, ...terms: Term[]): Proof => terms.reduce<Proof>((result, term) => forallElim(result, term), proof);

/** Whether the module defining LambdaOn is loaded, so lambdas can be lifted. */
export function lambdasAvailable(kernel: Kernel): boolean {
  return kernel.predicates.has(LAMBDA_ON) && kernel.theorems.has(LAMBDA_APPLY) && kernel.theorems.has(LAMBDA_FUNCTION_BETWEEN) &&
    kernel.predicates.has(FUNCTIONAL) && kernel.theorems.has(PAIR_INJECTIVE);
}

/**
 * Lift `(variable ∈ domain ↦ body)`, defining the symbol and its laws when
 * the environment does not have them yet, and return the lambda as a term.
 */
export function liftLambda(kernel: Kernel, variable: string, domain: Term, body: Term): LiftedLambda {
  if (!lambdasAvailable(kernel)) {
    throw new KernelError(`a lambda needs ${LAMBDA_MODULE}; import it`);
  }
  const abstracted = abstractLambda(variable, domain, body);
  const parameters = abstracted.arguments.map((_, index) => parameterName(index));
  const name = lambdaName(parameters.length, abstracted.domain, abstracted.body);
  if (!isLiftedSymbol(name)) throw new KernelError(`malformed lambda name ${name}`);
  const result: LiftedLambda = {
    name, term: app(name, ...abstracted.arguments), arguments: abstracted.arguments,
    domain: abstracted.domain, body: abstracted.body,
  };
  if (!kernel.functions.has(name)) defineLambda(kernel, name, parameters, abstracted.domain, abstracted.body);
  return result;
}

function defineLambda(kernel: Kernel, name: string, parameters: readonly string[], domain: Term, body: Term): void {
  const pair = (left: Term, right: Term): Term => app("orderedPair", left, right);
  const valueAt = (point: Term): Term => substituteTerm(body, INPUT, point);
  const expression = pair(v(INPUT), body);
  // The Replacement instance: each x in the domain relates to the one pair (x, e).
  const relation = eq(expression, v(OUTPUT));
  const other = "λother";
  const functionality = parameters.reduceRight<Proof>((inner, parameter) => forallIntro(parameter, inner),
    forallIntro(INPUT, impIntro(pred("in", v(INPUT), domain), existsIntro(
      OUTPUT, and(relation, forall(other, imp(eq(expression, v(other)), eq(v(other), v(OUTPUT))))), expression,
      andIntro(refl(expression), forallIntro(other, impIntro(eq(expression, v(other)), symm(assume(eq(expression, v(other))))))),
    ))));
  kernel.defineReplacement({ name, parameters, domain, input: INPUT, output: OUTPUT, relation, functionality });

  const lambda = app(name, ...parameters.map(v));
  const closeOver = (proof: Proof): Proof => parameters.reduceRight<Proof>((inner, parameter) => forallIntro(parameter, inner), proof);
  const admit = (suffix: string, proof: Proof): void => {
    const closed = closeOver(proof);
    kernel.addTheorem(`${name}.${suffix}`, kernel.checkProof(closed, []), closed);
  };
  // m ∈ λ(ā) ↔ ∃x, x ∈ A ∧ (x, e) = m, at a given m.
  const membership = (member: Term): Proof => at(definition(name, "membership"), ...parameters.map(v), member);
  const witnessBody = (member: Term): Formula => {
    const formula = kernel.checkProof(membership(member), []);
    if (formula.tag !== "iff" || formula.right.tag !== "exists") throw new KernelError(`unexpected membership law of ${name}`);
    return formula.right.body;
  };

  // member: t ∈ A → (t, e[t]) ∈ λ(ā)
  const point = "λt";
  const inDomain = (term: Term): Formula => pred("in", term, domain);
  const memberProof = (at_: Term, evidence: Proof): Proof => {
    const target = pair(at_, valueAt(at_));
    const inner = witnessBody(target);
    return impElim(iffElimRight(membership(target)), existsIntro(INPUT, inner, at_, andIntro(evidence, refl(target))));
  };
  admit("member", forallIntro(point, impIntro(inDomain(v(point)), memberProof(v(point), assume(inDomain(v(point)))))));

  // lambda: LambdaOn(λ(ā), A)
  const definingLaw = kernel.checkProof(at(definition(LAMBDA_ON, "equation"), lambda, domain), []);
  if (definingLaw.tag !== "iff") throw new KernelError("unexpected definition of LambdaOn");
  const shape = definingLaw.right;
  if (shape.tag !== "and" || shape.right.tag !== "and") throw new KernelError("unexpected definition of LambdaOn");
  const functionalLaw = kernel.checkProof(at(definition(FUNCTIONAL, "equation"), lambda), []);
  if (functionalLaw.tag !== "iff") throw new KernelError("unexpected definition of Functional");
  const relatesLaw = (first: Term, second: Term): Proof => at(definition("relates", "equation"), lambda, first, second);

  // From (u, w) ∈ λ(ā), with witness i: i ∈ A ∧ (i, e[i]) = (u, w), so
  // i = u and e[i] = w; continue with those under the witness.
  const destructure = (member: Proof, memberTerm: Term, witness: string,
    body: (inA: Proof, sameFirst: Proof, sameSecond: Proof) => Proof): Proof => {
    const instance = substituteFormula(witnessBody(memberTerm), INPUT, v(witness));
    const coordinates = impElim(at(theorem(PAIR_INJECTIVE), v(witness), valueAt(v(witness)),
      ...pairParts(memberTerm)), andElimRight(assume(instance)));
    return existsElim(impElim(iffElimLeft(membership(memberTerm)), member), witness,
      body(andElimLeft(assume(instance)), andElimLeft(coordinates), andElimRight(coordinates)));
  };
  const pairParts = (term: Term): [Term, Term] => {
    if (term.tag !== "app" || term.fn !== "orderedPair") throw new KernelError("expected a pair");
    return [term.args[0]!, term.args[1]!];
  };

  // Functional: relates(λ, u, w₁) → relates(λ, u, w₂) → w₁ = w₂.
  const functionalBody = functionalLaw.right;
  const [u, w1, w2, i, j] = ["λu", "λw", "λw'", "λi", "λj"];
  const relates1 = pred("relates", lambda, v(u), v(w1));
  const relates2 = pred("relates", lambda, v(u), v(w2));
  const member1 = impElim(iffElimLeft(relatesLaw(v(u), v(w1))), assume(relates1));
  const member2 = impElim(iffElimLeft(relatesLaw(v(u), v(w2))), assume(relates2));
  const functional = forallIntro(u, forallIntro(w1, impIntro(relates1, forallIntro(w2, impIntro(relates2,
    destructure(member1, pair(v(u), v(w1)), i, (_inA1, iIsU, eiIsW1) =>
      destructure(member2, pair(v(u), v(w2)), j, (_inA2, jIsU, ejIsW2) => {
        // e[i] = e[j] from i = j, by i = u and j = u.
        const iIsJ = trans(iIsU, symm(jIsU));
        const hole = "λhole";
        const congruence = eqElim(iIsJ, hole, eq(valueAt(v(i)), valueAt(v(hole))), refl(valueAt(v(i))));
        return trans(trans(symm(eiIsW1), congruence), ejIsW2);
      })))))));
  const functionalProof = impElim(iffElimRight(at(definition(FUNCTIONAL, "equation"), lambda)), functional);
  if (!formulaEquals(kernel.checkProof(functional, []), functionalBody)) throw new KernelError("unexpected shape of Functional");

  // Pairs: ∀ p ∈ λ(ā), ∃ x ∈ A, ∃ y, p = (x, y).
  const pairsShape = shape.right.left;
  const totalShape = shape.right.right;
  const p = "λp";
  const pMember = pred("in", v(p), lambda);
  const pairsProof = forallIntro(p, impIntro(pMember, (() => {
    const instance = substituteFormula(witnessBody(v(p)), INPUT, v(i));
    // (i, e[i]) = p
    const same = andElimRight(assume(instance));
    const inA = andElimLeft(assume(instance));
    const goal = instantiateBounded(pairsShape, p);
    if (goal.tag !== "exists" || goal.body.tag !== "and" || goal.body.right.tag !== "exists") {
      throw new KernelError("unexpected shape of LambdaOn");
    }
    // ∃ y, p = (i, y): the inner existential at the outer witness.
    const inner = substituteFormula(goal.body.right, goal.variable, v(i));
    if (inner.tag !== "exists") throw new KernelError("unexpected shape of LambdaOn");
    const second = existsIntro(inner.variable, inner.body, valueAt(v(i)), symm(same));
    const first = existsIntro(goal.variable, goal.body, v(i), andIntro(inA, second));
    return existsElim(impElim(iffElimLeft(membership(v(p))), assume(pMember)), i, first);
  })()));
  // Total: ∀ x ∈ A, ∃ y, (x, y) ∈ λ(ā).
  const totalProof = forallIntro(point, impIntro(inDomain(v(point)), (() => {
    const goal = instantiateBounded(totalShape, point);
    if (goal.tag !== "exists") throw new KernelError("unexpected shape of LambdaOn");
    return existsIntro(goal.variable, goal.body, valueAt(v(point)), memberProof(v(point), assume(inDomain(v(point)))));
  })()));
  admit("lambda", impElim(iffElimRight(at(definition(LAMBDA_ON, "equation"), lambda, domain)),
    andIntro(functionalProof, andIntro(pairsProof, totalProof))));

  // value: t ∈ A → λ(ā)(t) = e[t]
  const lambdaInstance = at(theorem(`${name}.lambda`), ...parameters.map(v));
  const valueProof = (at_: Term, evidence: Proof): Proof =>
    impElim(impElim(at(theorem(LAMBDA_APPLY), lambda, domain, at_, valueAt(at_)), lambdaInstance), memberProof(at_, evidence));
  admit("value", forallIntro(point, impIntro(inDomain(v(point)), valueProof(v(point), assume(inDomain(v(point)))))));

  // function_between: (∀ t ∈ A, e[t] ∈ B) → FunctionBetween(λ(ā), A, B)
  const codomain = "λB";
  const values = forall(point, imp(inDomain(v(point)), pred("in", valueAt(v(point)), v(codomain))));
  const applied = forallIntro(point, impIntro(inDomain(v(point)), (() => {
    // λ(ā)(t) ∈ B from e[t] ∈ B and λ(ā)(t) = e[t].
    const hole = "λhole";
    const equation = valueProof(v(point), assume(inDomain(v(point))));
    const valueIn = impElim(forallElim(assume(values), v(point)), assume(inDomain(v(point))));
    return eqElim(equation, hole, pred("in", v(hole), v(codomain)), valueIn, true);
  })()));
  admit("function_between", forallIntro(codomain, impIntro(values,
    impElim(impElim(at(theorem(LAMBDA_FUNCTION_BETWEEN), lambda, domain, v(codomain)), lambdaInstance), applied))));
}

/** The body of `∀ x, x ∈ S → φ` at a named variable: φ[x := name]. */
function instantiateBounded(formula: Formula, variable: string): Formula {
  if (formula.tag !== "forall" || formula.body.tag !== "imp") throw new KernelError("expected a bounded universal");
  return substituteFormula(formula.body.right, formula.variable, v(variable));
}
