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
 *   λh.value   ∀ā ∀t, t ∈ A → λh(ā)(t) = e[t], also a computation rule
 *   λh.function_between
 *              ∀ā ∀B, (∀ t ∈ A, e[t] ∈ B) → FunctionBetween(λh(ā), A, B)
 */

import {
  and, app, eq, exists, forall, formulaCanonical, formulaEquals, freeFormulaVariables, freeTermVariables, iff, imp, nat, or, pred,
  substituteFormula, substituteTerm, termEquals, v,
  type Formula, type Term,
} from "./ast.ts";
import {
  andElimLeft, andElimRight, andIntro, assume, definition, eqElim, existsElim, existsIntro, forallElim,
  forallIntro, iffElimLeft, iffElimRight, impElim, impIntro, refl, symm, theorem, trans, type Proof,
} from "./proof.ts";
import { sha256Hex } from "./hash.ts";
import { proveRefinement, refinementHooks, type ScopeVisibility } from "./type-system.ts";
import { isLiftedSymbol, KernelError, liftedDefinitionListeners, type Kernel } from "./kernel.ts";
import { registerLambdaDisplay } from "./pretty.ts";

/** The library facts a lambda's laws are proved from. */
export const LAMBDA_MODULE = "Grace.Cumulus.Set.Lambda";
const LAMBDA_ON = `${LAMBDA_MODULE}.LambdaOn`;
const LAMBDA_APPLY = `${LAMBDA_MODULE}.LambdaOn.apply`;
const LAMBDA_FUNCTION_BETWEEN = `${LAMBDA_MODULE}.LambdaOn.function_between`;
const FUNCTIONAL = "Grace.Cumulus.Set.Relation.Functional";
const FUNCTION_SPACE = "Grace.Cumulus.Set.Function.Space.functionSpace";
const FUNCTION_BETWEEN = "Grace.Cumulus.Set.Relation.FunctionBetween";
const FUNCTION_SPACE_MEMBERSHIP = "Grace.Cumulus.Set.Function.Space.functionSpace.mem_iff";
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
  else {
    // The name is a 64-bit digest of the content: a symbol already holding
    // it must be this lambda, which its member law, stating the domain and
    // the body, confirms. A collision is reported, never reused.
    const point = "λt";
    const expected = parameters.reduceRight<Formula>((inner, parameter) => forall(parameter, inner),
      forall(point, imp(pred("in", v(point), abstracted.domain),
        pred("in", app("orderedPair", v(point), substituteTerm(abstracted.body, INPUT, v(point))), app(name, ...parameters.map(v))))));
    const member = kernel.theorems.get(`${name}.member`);
    if (member && !formulaEquals(member, expected)) {
      throw new KernelError(`the lambda name ${name} already names a different lambda; its content digest collides`);
    }
  }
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
  // β as a computation rule: a closed application λ(ā)(t) computes to e[t]
  // when evaluation decides the guard t ∈ A, and is a value otherwise.
  kernel.registerComputationRule(`${name}.value`);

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

/** A lifted lambda's parameters, bound input, domain, and body, read off its membership law. */
export function lambdaContent(kernel: Kernel, name: string):
  { readonly parameters: readonly string[]; readonly input: string; readonly domain: Term; readonly body: Term } | undefined {
  if (!isLiftedSymbol(name)) return undefined;
  const record = kernel.definitions.get(name);
  const membership = record?.properties.get("membership");
  if (!record || !membership) return undefined;
  // ∀ ā, ∀ m, m ∈ F(ā) ↔ ∃ x, x ∈ D ∧ (x, e) = m
  let formula = membership;
  for (let index = 0; index <= record.parameters.length && formula.tag === "forall"; index += 1) formula = formula.body;
  if (formula.tag !== "iff" || formula.right.tag !== "exists" || formula.right.body.tag !== "and") return undefined;
  const input = formula.right.variable;
  const inDomain = formula.right.body.left, shape = formula.right.body.right;
  if (inDomain.tag !== "pred" || inDomain.pred !== "in" || shape.tag !== "eq" || shape.left.tag !== "app" ||
      shape.left.fn !== "orderedPair") return undefined;
  // Rebuilt through the interning constructors, so equal terms are the same node.
  return { parameters: record.parameters, input, domain: rebuild(inDomain.args[1]!), body: rebuild(shape.left.args[1]!) };
}

/** A term rebuilt through app, v, and nat, so it shares the nodes of equal terms. */
function rebuild(term: Term): Term {
  if (term.tag === "var") return v(term.name);
  if (term.tag === "nat") return nat(term.value);
  return app(term.fn, ...term.args.map(rebuild));
}

const termMentionsName = (term: Term, name: string): boolean => freeTermVariables(term).has(name);

/** Every lifted-lambda application in a term, outermost first. */
function liftedTerms(term: Term, into: Term[] = []): Term[] {
  if (term.tag !== "app") return into;
  if (isLiftedSymbol(term.fn)) into.push(term);
  for (const argument of term.args) liftedTerms(argument, into);
  return into;
}

export function liftedInFormula(formula: Formula, into: Term[] = []): Term[] {
  switch (formula.tag) {
    case "bottom": return into;
    case "eq": liftedTerms(formula.left, into); liftedTerms(formula.right, into); return into;
    case "pred": formula.args.forEach(argument => liftedTerms(argument, into)); return into;
    case "forall": case "exists": return liftedInFormula(formula.body, into);
    default: liftedInFormula(formula.left, into); return liftedInFormula(formula.right, into);
  }
}

/** The body of a lifted lambda term at a point: e[ā := args][x := point]. */
export function bodyAt(content: NonNullable<ReturnType<typeof lambdaContent>>, args: readonly Term[], point: Term): Term {
  let body = content.body;
  content.parameters.forEach((parameter, index) => { body = substituteTerm(body, parameter, args[index]!); });
  return substituteTerm(body, content.input, point);
}

export function domainOf(content: NonNullable<ReturnType<typeof lambdaContent>>, args: readonly Term[]): Term {
  let domain = content.domain;
  content.parameters.forEach((parameter, index) => { domain = substituteTerm(domain, parameter, args[index]!); });
  return domain;
}

/**
 * Higher-order matching of a rule pattern against a goal, for lambdas: a
 * lambda in the pattern whose arguments hold rule variables is matched
 * against a lambda of the goal on the same domain by their bodies at a fresh
 * point b, where a rule variable applied to b, f(b), matches any term e[b]
 * and binds f to the lambda (b ∈ A ↦ e[b]). The goal's lambda is then shown
 * equal to the pattern's instance by extensionality, each value by the
 * lambdas' value laws, and replaced by it, so that first-order rewriting
 * applies the rule. Returns the aligned goal and the step back, or nothing.
 */
export function alignLambdas(
  kernel: Kernel, pattern: Term, variables: ReadonlySet<string>, goal: Formula, assumptions: readonly Formula[],
): { readonly goal: Formula; readonly lift: (proof: Proof) => Proof } | undefined {
  if (!lambdasAvailable(kernel)) return undefined;
  if (!liftedTerms(pattern).some(term => term.tag === "app" &&
      term.args.some(argument => [...freeTermVariables(argument)].some(name => variables.has(name))))) return undefined;
  // Every subterm of the goal, outermost first: the pattern is matched
  // against each, first-order outside lambdas and by bodies inside them.
  const subterms: Term[] = [];
  const collect = (term: Term): void => { subterms.push(term); if (term.tag === "app") term.args.forEach(collect); };
  const walk = (formula: Formula): void => {
    switch (formula.tag) {
      case "bottom": return;
      case "eq": collect(formula.left); collect(formula.right); return;
      case "pred": formula.args.forEach(collect); return;
      case "forall": case "exists": walk(formula.body); return;
      default: walk(formula.left); walk(formula.right);
    }
  };
  walk(goal);
  for (const subterm of subterms) {
    const bound = new Map<string, Term>();
    const pairs: { readonly goal: Term; readonly pattern: Term; readonly domain: Term }[] = [];
    if (!matchWithLambdas(kernel, pattern, subterm, variables, bound, pairs)) continue;
    if (!pairs.length) continue;
    // Each goal lambda equals the pattern lambda's instance; replace it.
    let current = goal;
    const steps: { readonly equality: Proof; readonly motive: Formula }[] = [];
    let complete = true;
    for (const pair of pairs) {
      // Every rule variable of the pattern lambda bound; the instance may
      // mention goal variables that share a rule variable's name.
      if (pair.pattern.tag !== "app" || pair.pattern.args.some(argument =>
        [...freeTermVariables(argument)].some(name => variables.has(name) && !bound.has(name)))) { complete = false; break; }
      const instance = substituteSimultaneous(pair.pattern, bound);
      const equality = proveLambdaEquality(kernel, pair.goal, instance, pair.domain, assumptions);
      if (!equality) { complete = false; break; }
      const hole = "λhole";
      const motive = replaceTermInFormula(current, pair.goal, v(hole));
      steps.push({ equality, motive });
      current = substituteFormula(motive, hole, instance);
    }
    if (!complete || formulaEquals(current, goal)) continue;
    return {
      goal: current,
      lift: proof => steps.reduceRight((inner, step) => eqElim(step.equality, "λhole", step.motive, inner, true), proof),
    };
  }
  return undefined;
}

/**
 * The pattern against a goal term: rule variables bind first-order, and a
 * lambda of the pattern holding rule variables meets a lambda of the goal on
 * the same domain by their bodies at a fresh point, recording the pair.
 */
function matchWithLambdas(kernel: Kernel, pattern: Term, target: Term, variables: ReadonlySet<string>,
  bound: Map<string, Term>, pairs: { goal: Term; pattern: Term; domain: Term }[]): boolean {
  if (pattern.tag === "var" && variables.has(pattern.name)) {
    const previous = bound.get(pattern.name);
    if (previous) return termEqualsLocal(previous, target);
    bound.set(pattern.name, target);
    return true;
  }
  if (pattern.tag === "app" && isLiftedSymbol(pattern.fn) &&
      pattern.args.some(argument => [...freeTermVariables(argument)].some(name => variables.has(name)))) {
    if (target.tag !== "app" || !isLiftedSymbol(target.fn)) return false;
    if (target.fn === pattern.fn) {
      return pattern.args.every((argument, index) => matchWithLambdas(kernel, argument, target.args[index]!, variables, bound, pairs));
    }
    const patternContent = lambdaContent(kernel, pattern.fn), goalContent = lambdaContent(kernel, target.fn);
    if (!patternContent || !goalContent) return false;
    const goalDomain = domainOf(goalContent, target.args);
    if (!matchWithLambdas(kernel, domainOf(patternContent, pattern.args), goalDomain, variables, bound, pairs)) return false;
    const point = "λb";
    const patternBody = substituteSimultaneous(bodyAt(patternContent, pattern.args, v(point)), bound);
    if (!matchBodies(kernel, patternBody, bodyAt(goalContent, target.args, v(point)), variables, bound, point, goalDomain)) return false;
    pairs.push({ goal: target, pattern, domain: goalDomain });
    return true;
  }
  if (pattern.tag !== "app" || target.tag !== "app") return termEqualsLocal(pattern, target);
  return pattern.fn === target.fn && pattern.args.length === target.args.length &&
    pattern.args.every((argument, index) => matchWithLambdas(kernel, argument, target.args[index]!, variables, bound, pairs));
}

/** Every bound variable replaced at once, so a value mentioning a variable's name is not substituted again. */
function substituteSimultaneous(term: Term, bindings: ReadonlyMap<string, Term>): Term {
  if (term.tag === "var") return bindings.get(term.name) ?? term;
  if (term.tag !== "app") return term;
  return app(term.fn, ...term.args.map(argument => substituteSimultaneous(argument, bindings)));
}

function substituteMany(term: Term, bindings: ReadonlyMap<string, Term>): Term {
  let result = term;
  for (const [name, value] of bindings) result = substituteTerm(result, name, value);
  return result;
}

function matchFirstOrder(pattern: Term, target: Term, variables: ReadonlySet<string>, bound: Map<string, Term>): boolean {
  if (pattern.tag === "var" && variables.has(pattern.name)) {
    const previous = bound.get(pattern.name);
    if (previous) return termEqualsLocal(previous, target);
    bound.set(pattern.name, target);
    return true;
  }
  if (pattern.tag !== "app" || target.tag !== "app") return termEqualsLocal(pattern, target);
  return pattern.fn === target.fn && pattern.args.length === target.args.length &&
    pattern.args.every((argument, index) => matchFirstOrder(argument, target.args[index]!, variables, bound));
}

/** Bodies at the point b: f(b) for a rule variable f binds f to the lambda of what it meets. */
function matchBodies(kernel: Kernel, pattern: Term, target: Term, variables: ReadonlySet<string>, bound: Map<string, Term>,
  point: string, domain: Term): boolean {
  if (pattern.tag === "app" && pattern.fn.split(".").at(-1) === "apply" && pattern.args.length === 2 &&
      pattern.args[0]!.tag === "var" && variables.has(pattern.args[0]!.name) &&
      pattern.args[1]!.tag === "var" && pattern.args[1]!.name === point) {
    const name = pattern.args[0]!.name;
    let value: Term;
    // η: f(b) against t(b), t not mentioning b, binds f to t itself.
    if (target.tag === "app" && target.fn.split(".").at(-1) === "apply" && target.args.length === 2 &&
        target.args[1]!.tag === "var" && target.args[1]!.name === point && !termMentionsName(target.args[0]!, point)) {
      value = target.args[0]!;
    } else {
      try { value = liftLambda(kernel, point, domain, target).term; } catch { return false; }
    }
    const previous = bound.get(name);
    if (previous) return termEqualsLocal(previous, value);
    bound.set(name, value);
    return true;
  }
  if (pattern.tag === "var" && variables.has(pattern.name)) {
    if (termMentionsName(target, point)) return false;
    const previous = bound.get(pattern.name);
    if (previous) return termEqualsLocal(previous, target);
    bound.set(pattern.name, target);
    return true;
  }
  if (pattern.tag !== "app" || target.tag !== "app") return termEqualsLocal(pattern, target);
  return pattern.fn === target.fn && pattern.args.length === target.args.length &&
    pattern.args.every((argument, index) => matchBodies(kernel, argument, target.args[index]!, variables, bound, point, domain));
}

const termEqualsLocal = termEquals;

/** The formula with every occurrence of a term replaced. */
export function replaceTermInFormula(formula: Formula, target: Term, replacement: Term): Formula {
  const term = (item: Term): Term => termEqualsLocal(item, target) ? replacement
    : item.tag === "app" ? app(item.fn, ...item.args.map(term)) : item;
  switch (formula.tag) {
    case "bottom": return formula;
    case "eq": return eq(term(formula.left), term(formula.right));
    case "pred": return pred(formula.pred, ...formula.args.map(term));
    case "forall": return forall(formula.variable, replaceTermInFormula(formula.body, target, replacement));
    case "exists": return { tag: "exists", variable: formula.variable, body: replaceTermInFormula(formula.body, target, replacement) } as Formula;
    case "imp": return imp(replaceTermInFormula(formula.left, target, replacement), replaceTermInFormula(formula.right, target, replacement));
    default: return { ...formula, left: replaceTermInFormula(formula.left, target, replacement), right: replaceTermInFormula(formula.right, target, replacement) } as Formula;
  }
}

/**
 * T = P for two lambdas on the domain A, by LambdaOn.ext: both are lambdas
 * on A, and at each x ∈ A both values reduce, by the value laws of every
 * lambda applied to x, to the same term.
 */
function proveLambdaEquality(kernel: Kernel, left: Term, right: Term, domain: Term, assumptions: readonly Formula[]): Proof | undefined {
  if (left.tag !== "app" || right.tag !== "app") return undefined;
  const ext = `${LAMBDA_MODULE}.LambdaOn.ext`;
  if (!kernel.theorems.has(ext)) return undefined;
  const point = "λe";
  const member = pred("in", v(point), domain);
  // β-reduce a value: every application of a lifted lambda to the point.
  const reduce = (term: Term): { readonly term: Term; readonly proof: Proof } | undefined => {
    // Find an application apply(λ(ā), point) and its value law.
    let current = term;
    let proof: Proof = refl(term);
    for (let round = 0; round < 16; round += 1) {
      const redex = findRedex(current, point);
      if (!redex) return { term: current, proof };
      const lambda = redex.args[0] as Extract<Term, { tag: "app" }>;
      const law = impElim(at(theorem(`${lambda.fn}.value`), ...lambda.args, v(point)), assume(member));
      let statement: Formula;
      try { statement = kernel.checkProof(law, [...assumptions, member]); } catch { return undefined; }
      if (statement.tag !== "eq") return undefined;
      const hole = "λh";
      const motive = eq(term, replaceInTerm(current, redex, v(hole)));
      // term = current, current[redex] = current[value]
      proof = eqElim(law, hole, motive, proof);
      current = replaceInTerm(current, redex, statement.right);
    }
    return undefined;
  };
  const applyLeft = app(applyName(kernel), left, v(point));
  const applyRight = app(applyName(kernel), right, v(point));
  const leftValue = reduce(applyLeft), rightValue = reduce(applyRight);
  if (!leftValue || !rightValue || !termEqualsLocal(leftValue.term, rightValue.term)) return undefined;
  const pointwise = forallIntro(point, impIntro(member, trans(leftValue.proof, symm(rightValue.proof))));
  const leftLambda = at(theorem(`${left.fn}.lambda`), ...left.args);
  const rightLambda = at(theorem(`${right.fn}.lambda`), ...right.args);
  const proof = impElim(impElim(impElim(at(theorem(ext), left, right, domain), leftLambda), rightLambda), pointwise);
  try {
    const statement = kernel.checkProof(proof, assumptions);
    return statement.tag === "eq" && termEqualsLocal(statement.left, left) && termEqualsLocal(statement.right, right) ? proof : undefined;
  } catch { return undefined; }
}

function applyName(kernel: Kernel): string {
  return kernel.functions.has("apply") ? "apply" : "apply";
}

function findRedex(term: Term, point: string): Extract<Term, { tag: "app" }> | undefined {
  if (term.tag !== "app") return undefined;
  if (term.fn.split(".").at(-1) === "apply" && term.args.length === 2 && term.args[0]!.tag === "app" &&
      isLiftedSymbol(term.args[0]!.fn) && term.args[1]!.tag === "var" && term.args[1]!.name === point) return term;
  for (const argument of term.args) {
    const found = findRedex(argument, point);
    if (found) return found;
  }
  return undefined;
}

function replaceInTerm(term: Term, target: Term, replacement: Term): Term {
  if (termEqualsLocal(term, target)) return replacement;
  return term.tag === "app" ? app(term.fn, ...term.args.map(argument => replaceInTerm(argument, target, replacement))) : term;
}

/**
 * A bounded typing goal, ∀ k ∈ S, P(…k…), such as the values of a summand
 * ∀ k ∈ n, (i ∈ ℕ ↦ e)(k) ∈ A: introduce k with k ∈ S (and Nat(k) when S
 * is a natural, so k ∈ ℕ), β-reduce each lambda applied to a term whose
 * membership in the lambda's domain the refinement rules prove, by the
 * lambda's value law, and prove what remains by the refinement rules. The
 * proof transports back through each β step by equality elimination.
 */
const boundedTypingCounts = new WeakMap<Kernel, number>();

export function proveBoundedTyping(kernel: Kernel, goal: Formula, assumptions: readonly Formula[], facts: readonly Proof[],
  visibility: ScopeVisibility | undefined): Proof | undefined {
  if (goal.tag !== "forall" || goal.body.tag !== "imp" || goal.body.left.tag !== "pred" || goal.body.left.pred !== "in" ||
      goal.body.left.args.length !== 2 || goal.body.left.args[0]!.tag !== "var" || goal.body.left.args[0]!.name !== goal.variable) return undefined;
  const taken = new Set<string>();
  for (const item of assumptions) for (const name of freeFormulaVariables(item)) taken.add(name);
  for (const name of freeFormulaVariables(goal)) taken.add(name);
  // A name of its own per use, so no fact of the context can mention it.
  // A name of its own, from the goal, so that two such proofs nested in one
  // tactic proof never share a variable, and the same goal always gets the
  // same proof.
  // A name of its own on this kernel: numbered in the order the module's
  // proofs ask, so the same source gives the same proofs, and no proof
  // reused inside another can meet its own variable there.
  const count = (boundedTypingCounts.get(kernel) ?? 0) + 1;
  boundedTypingCounts.set(kernel, count);
  let point = `λk${count}`;
  while (taken.has(point)) point += "'";
  const bound = goal.body.left.args[1]!;
  const membership = pred("in", v(point), bound);
  let body = substituteFormula(goal.body.right, goal.variable, v(point));
  const inner: Formula[] = [...assumptions, membership];
  const innerFacts: Proof[] = [...facts];
  // k ∈ n for a natural n makes k a natural.
  const naturalMember = "Grace.Cumulus.Nat.Foundation.natural.member";
  if (kernel.theorems.has(naturalMember)) {
    const boundNatural = proveRefinement(kernel, bound, "Nat", [], assumptions, facts, visibility);
    if (boundNatural) {
      const law = kernel.checkProof(at(theorem(naturalMember), bound), []);
      // natural.member (n : Nat) shows ∀ i ∈ n, Nat(i): Nat(n) → ∀ i, i ∈ n → Nat(i)
      if (law.tag === "imp") {
        const instance = forallElim(impElim(at(theorem(naturalMember), bound), boundNatural), v(point));
        try {
          const proof = impElim(instance, assume(membership));
          if (kernel.checkProof(proof, inner).tag === "pred") innerFacts.push(proof);
        } catch { /* not of that shape */ }
      }
    }
  }
  // p ∈ A × B gives fst(p) ∈ A and snd(p) ∈ B.
  if (bound.tag === "app" && bound.args.length === 2 && bound.fn.split(".").at(-1) === "product") {
    for (const [coordinate, law] of [["fst", "Grace.Cumulus.Set.Tuple.fst.member"], ["snd", "Grace.Cumulus.Set.Tuple.snd.member"]] as const) {
      if (!kernel.theorems.has(law)) continue;
      const proof = impElim(at(theorem(law), v(point), bound.args[0]!, bound.args[1]!), assume(membership));
      try { kernel.checkProof(proof, inner); innerFacts.push(proof); } catch { /* another product symbol */ }
      void coordinate;
    }
  }
  // β steps, outermost first, at most a few nested lambdas deep.
  const steps: { readonly before: Formula; readonly equation: Proof; readonly target: Term }[] = [];
  const findRedex = (formula: Formula): Term | undefined => {
    let found: Term | undefined;
    const visit = (term: Term): void => {
      if (found || term.tag !== "app") return;
      if (term.fn.split(".").at(-1) === "apply" && term.args.length === 2 && term.args[0]!.tag === "app" &&
          isLiftedSymbol(term.args[0]!.fn) && kernel.theorems.has(`${term.args[0]!.fn}.value`)) { found = term; return; }
      term.args.forEach(visit);
    };
    const walk = (item: Formula): void => {
      if (found) return;
      if (item.tag === "eq") { visit(item.left); visit(item.right); }
      else if (item.tag === "pred") item.args.forEach(visit);
      else if (item.tag === "imp" || item.tag === "and" || item.tag === "or" || item.tag === "iff") { walk(item.left); walk(item.right); }
    };
    walk(formula);
    return found;
  };
  for (let round = 0; round < 8; round += 1) {
    const redex = findRedex(body);
    if (!redex || redex.tag !== "app") break;
    const lambda = redex.args[0] as Extract<Term, { tag: "app" }>;
    const argument = redex.args[1]!;
    const law = at(theorem(`${lambda.fn}.value`), ...lambda.args, argument);
    const statement = kernel.checkProof(law, []);
    if (statement.tag !== "imp" || statement.left.tag !== "pred" || statement.right.tag !== "eq") break;
    const guard = statement.left;
    const evidence = proveRefinement(kernel, guard.args.at(-1)!, guard.pred, guard.args.slice(0, -1), inner, innerFacts, visibility);
    if (!evidence) break;
    const equation = impElim(law, evidence);
    let hole = "λhole";
    while (taken.has(hole) || hole === point) hole += "'";
    const motive = replaceSubtermFormula(body, redex, v(hole));
    steps.push({ before: motive, equation, target: redex });
    body = substituteFormula(motive, hole, statement.right.right);
    void hole;
  }
  if (body.tag !== "pred" || body.args.length === 0) return undefined;
  let proof = proveRefinement(kernel, body.args.at(-1)!, body.pred, body.args.slice(0, -1), inner, innerFacts, visibility);
  if (!proof) return undefined;
  // Back through the β steps: from P[e] to P[λ(t)] by λ(t) = e.
  for (let index = steps.length - 1; index >= 0; index -= 1) {
    const step = steps[index]!;
    const hole = [...freeFormulaVariables(step.before)].find(name => name.startsWith("λhole"))!;
    proof = eqElim(step.equation, hole, step.before, proof, true);
  }
  const result = forallIntro(point, impIntro(membership, proof));
  try {
    return formulaEquals(kernel.checkProof(result, assumptions), goal) ? result : undefined;
  } catch { return undefined; }
}

/** The formula with every occurrence of a subterm replaced. */
function replaceSubtermFormula(formula: Formula, target: Term, replacement: Term): Formula {
  const term = (item: Term): Term => termEquals(item, target) ? replacement
    : item.tag === "app" ? app(item.fn, ...item.args.map(term)) : item;
  switch (formula.tag) {
    case "bottom": return formula;
    case "eq": return eq(term(formula.left), term(formula.right));
    case "pred": return pred(formula.pred, ...formula.args.map(term));
    case "forall": return forall(formula.variable, replaceSubtermFormula(formula.body, target, replacement));
    case "exists": return exists(formula.variable, replaceSubtermFormula(formula.body, target, replacement));
    case "imp": return imp(replaceSubtermFormula(formula.left, target, replacement), replaceSubtermFormula(formula.right, target, replacement));
    case "and": return and(replaceSubtermFormula(formula.left, target, replacement), replaceSubtermFormula(formula.right, target, replacement));
    case "or": return or(replaceSubtermFormula(formula.left, target, replacement), replaceSubtermFormula(formula.right, target, replacement));
    case "iff": return iff(replaceSubtermFormula(formula.left, target, replacement), replaceSubtermFormula(formula.right, target, replacement));
  }
}


/**
 * left = right for two lambda terms on the domain A, by LambdaOn.ext, from a
 * proof that left(p) = right(p) for a point p under p ∈ A.
 */
export function lambdaExtensionality(kernel: Kernel, left: Term, right: Term, domain: Term, point: string,
  pointwise: Proof, assumptions: readonly Formula[]): Proof | undefined {
  if (left.tag !== "app" || right.tag !== "app") return undefined;
  const ext = `${LAMBDA_MODULE}.LambdaOn.ext`;
  if (!kernel.theorems.has(ext) || !kernel.theorems.has(`${left.fn}.lambda`) || !kernel.theorems.has(`${right.fn}.lambda`)) return undefined;
  const member = pred("in", v(point), domain);
  const proof = impElim(impElim(impElim(at(theorem(ext), left, right, domain),
    at(theorem(`${left.fn}.lambda`), ...left.args)), at(theorem(`${right.fn}.lambda`), ...right.args)),
    forallIntro(point, impIntro(member, pointwise)));
  try {
    const statement = kernel.checkProof(proof, assumptions);
    return statement.tag === "eq" && termEquals(statement.left, left) && termEquals(statement.right, right) ? proof : undefined;
  } catch { return undefined; }
}

/** The value law of a lifted lambda term at a point, under the point's membership: F(ā)(p) = e[p]. */
export function lambdaValueAt(term: Term, point: string, domain: Term): Proof | undefined {
  if (term.tag !== "app" || !isLiftedSymbol(term.fn)) return undefined;
  return impElim(at(theorem(`${term.fn}.value`), ...term.args, v(point)), assume(pred("in", v(point), domain)));
}

/**
 * bigSum(add, unit, f, n) ∈ A by bigSum.member: the monoid by the refinement
 * rules (an instance such as natAddition.monoid or CommRing.additive_monoid),
 * n a natural, and the values f(k) ∈ A by bounded typing.
 */
export function proveSumMembership(kernel: Kernel, term: Term, carrier: Term, assumptions: readonly Formula[],
  facts: readonly Proof[], visibility: ScopeVisibility | undefined): Proof | undefined {
  if (term.tag !== "app" || term.args.length !== 4 || term.fn.split(".").at(-1) !== "bigSum") return undefined;
  const law = `${term.fn.slice(0, term.fn.length - "bigSum".length)}bigSum.member`;
  if (!kernel.theorems.has(law)) return undefined;
  let proof = at(theorem(law), carrier, term.args[0]!, term.args[1]!, term.args[2]!, term.args[3]!);
  for (let premises = 0; premises < 6; premises += 1) {
    let statement: Formula;
    try { statement = kernel.checkProof(proof, assumptions); } catch { return undefined; }
    if (statement.tag !== "imp") {
      return statement.tag === "pred" && statement.pred === "in" && termEquals(statement.args[0]!, term) &&
        termEquals(statement.args[1]!, carrier) ? proof : undefined;
    }
    const premise = statement.left;
    const evidence = premise.tag === "forall" ? proveBoundedTyping(kernel, premise, assumptions, facts, visibility)
      : premise.tag === "pred" && premise.args.length ? proveRefinement(kernel, premise.args.at(-1)!, premise.pred, premise.args.slice(0, -1), assumptions, facts, visibility)
      : undefined;
    if (!evidence) return undefined;
    proof = impElim(proof, evidence);
  }
  return undefined;
}

/** Nat(s) or s ∈ A for a sum s, as proveSumMembership shows it. */
export function proveSumTyping(kernel: Kernel, goal: Formula, assumptions: readonly Formula[], facts: readonly Proof[],
  visibility: ScopeVisibility | undefined): Proof | undefined {
  if (goal.tag !== "pred") return undefined;
  if (goal.pred === "in" && goal.args.length === 2) return proveSumMembership(kernel, goal.args[0]!, goal.args[1]!, assumptions, facts, visibility);
  if (goal.pred === "Nat" && goal.args.length === 1 && kernel.theorems.has("nat.omega")) {
    const member = proveSumMembership(kernel, goal.args[0]!, app("omega"), assumptions, facts, visibility);
    return member ? impElim(iffElimRight(at(theorem("nat.omega"), goal.args[0]!)), member) : undefined;
  }
  return undefined;
}

/**
 * The typing of a lambda, FunctionBetween((x ∈ A ↦ e), A, B), or a predicate
 * whose definition is such a statement, RealSequence(u) being
 * FunctionBetween(u, ℕ, ℝ): by the lambda's function_between law, from
 * e[t] ∈ B for a fresh t ∈ A, which the refinement prover shows.
 */
export function proveLambdaTyping(kernel: Kernel, goal: Formula, assumptions: readonly Formula[], facts: readonly Proof[],
  visibility: ScopeVisibility | undefined): Proof | undefined {
  // Free for every other goal: only a lambda argument is looked at further.
  if (goal.tag !== "pred" || !goal.args.some(argument => argument.tag === "app" && isLiftedSymbol(argument.fn))) return undefined;
  const directWith = (formula: Formula, known: readonly Proof[]): Proof | undefined => {
    if (formula.tag !== "pred" || formula.pred.split(".").at(-1)! !== "FunctionBetween" || formula.args.length !== 3) return undefined;
    const [graph, domain, codomain] = formula.args as [Term, Term, Term];
    if (graph.tag !== "app" || !isLiftedSymbol(graph.fn) || !kernel.theorems.has(`${graph.fn}.function_between`)) return undefined;
    const law = at(theorem(`${graph.fn}.function_between`), ...graph.args, codomain);
    const statement = kernel.checkProof(law, []);
    if (statement.tag !== "imp" || !formulaEquals(statement.right, formula)) return undefined;
    const values = statement.left;
    if (values.tag !== "forall" || values.body.tag !== "imp") return undefined;
    const inDomain = values.body.left;
    if (inDomain.tag !== "pred" || !termEquals(inDomain.args[1]!, domain)) return undefined;
    // ∀ t ∈ A, e[t] ∈ B, as typecheck proves bounded typing goals.
    const evidence = proveBoundedTyping(kernel, values, assumptions, known, visibility);
    return evidence ? impElim(law, evidence) : undefined;
  };
  const direct = (formula: Formula): Proof | undefined => directWith(formula, facts);
  const proof = direct(goal);
  if (proof) return proof;
  // Membership in the space of functions from A to B, through its law.
  if (goal.pred === "in" && goal.args[1]!.tag === "app" && goal.args[1]!.fn === FUNCTION_SPACE &&
      goal.args[1]!.args.length === 2 && kernel.theorems.has(FUNCTION_SPACE_MEMBERSHIP)) {
    const [domain, codomain] = goal.args[1]!.args as [Term, Term];
    // A function of the context given as a member of a function space is
    // read as the function it is, so that its values are typed.
    const opened = facts.flatMap(fact => {
      const formula = kernel.checkProof(fact, assumptions);
      if (formula.tag !== "pred" || formula.pred !== "in" || formula.args[1]!.tag !== "app" ||
          formula.args[1]!.fn !== FUNCTION_SPACE || formula.args[1]!.args.length !== 2) return [];
      const [space, target] = formula.args[1]!.args as [Term, Term];
      return [impElim(iffElimLeft(at(theorem(FUNCTION_SPACE_MEMBERSHIP), formula.args[0]!, space, target)), fact)];
    });
    const typed = opened.length
      ? directWith(pred(FUNCTION_BETWEEN, goal.args[0]!, domain, codomain), [...facts, ...opened])
      : direct(pred(FUNCTION_BETWEEN, goal.args[0]!, domain, codomain));
    return typed ? impElim(iffElimRight(at(theorem(FUNCTION_SPACE_MEMBERSHIP), goal.args[0]!, domain, codomain)), typed) : undefined;
  }
  // A predicate defined as a lambda's typing, unfolded once.
  const record = kernel.definitions.get(goal.pred);
  if (!record?.properties.has("equation")) return undefined;
  const equation = kernel.checkProof(at(definition(goal.pred), ...goal.args), []);
  if (equation.tag !== "iff") return undefined;
  const unfolded = direct(equation.right);
  return unfolded ? impElim(iffElimRight(at(definition(goal.pred), ...goal.args)), unfolded) : undefined;
}

// The refinement rules type sums and lambdas through these, wherever they occur.
refinementHooks.push((kernel, predicate, args, assumptions, facts, visibility) => {
  const goal = pred(predicate, ...args);
  return proveSumTyping(kernel, goal, assumptions, facts, visibility) ?? proveLambdaTyping(kernel, goal, assumptions, facts, visibility);
});
