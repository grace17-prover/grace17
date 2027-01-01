// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { parseProofSyntax } from "./proof-syntax.ts";
import { NameResolutionIndex, AmbiguousNameError } from "../name-resolution.ts";
import { resolveImportName } from "../module-names.ts";
import { and, app, bottom, canonical, canonicalDigest, clearInternedNodes, containsFunction, eq, exists, forall, foralls, firstDifference, formulaEquals, formulaCanonical, freeFormulaVariables, freeTermVariables, iff, imp, nat, naturalValue, not, or, pred, substituteFormula, substituteTerm, termCanonical, termEquals, v, type Formula, type Term } from "../ast.ts";
import { sha256Hex } from "../hash.ts";
import { bodyAt, domainOf, lambdaContent, lambdaExtensionality, lambdasAvailable, lambdaValueAt, liftedInFormula, liftLambda, proveBoundedTyping, proveLambdaTyping, proveSumMembership, proveSumTyping } from "../lambda.ts";
import { bind, ctor, isLiftedSymbol, Kernel, KernelError, type ConstructorSpec, type DatatypeRecord, type DefinitionRecord, type EvaluationStats, type KernelAdmissionEvent, type Pattern, type RecursiveEquation } from "../kernel.ts";
import { compute,
  andElimLeft, andElimRight, andIntro, assume, at, axiom, calc, congr, definition, dne, eqElim, existsElim, existsIntro,
  falseElim, forallElim, forallIntro, iffIntro, iffElimLeft, iffElimRight, impElim, impIntro, induction, orElim,
  orIntroLeft, orIntroRight, rationalClassCompute, refl, symm, trans, wellFoundedInduction,
  theorem, type Proof,
} from "../proof.ts";
import { CARRIER_ARGUMENT_FUNCTIONS, conditionDisplay, formatFormula, formatTerm, registerConditionDisplay, fromSuperscript, registerStructureMember, ringNumeralValue, structureMember, structureProjection as structureFieldSymbol, type CarrierNotation, type FunctionNotation, type OperationNotation, type PredicateNotation, type PrettyOptions, type RingNotation, type RingPiece, type ScopedArgument } from "../pretty.ts";
import { evaluateNative, nativeValueToTerm } from "../runtime.ts";
import { separationInclusion, InstanceResolutionError, InstanceResolutionLimitError, instancePredicates, prepareInstanceProver, prepareRefinementProver, proveRefinement, type InstanceProver, type InstanceSynthesisResult, type RefinementProver, forkTypeIndex, moveTypeIndex,
  functionValueSorts, isBindingPredicate, isTransparentPredicate, openGuardFact, proveClosedDisequality, proveLiteralDisequality, proveLiteralDistinctnessGoal, refuteLiteralEquation, registerGuardPredicate,
  type GuardFact, type ScopeVisibility,
} from "../type-system.ts";
import { asUserRewrite, betaReduceTerm, closedNumeralEquation, matchFormula, normalizeLambdas, replaceFormulaTerm, withCarrierMembership, withSuccessorAlignment } from "../tactics.ts";
import { createSimpSession, prepareRewrites, rewriteFact, simplifyFactThroughLambdas, rewriteGoal, RewriteMismatch, settle, simplifyEqualityFact, simplifyEqualityGoal, simplifyFormulaFact, simplifyFormulaGoal, boundedComputation, unfoldedSize, withinComputeBudget, DEFAULT_COMPUTE_BUDGET, type BackchainOptions, type GoalRewrite, type PreparedRewrites, type SettleStats } from "../tactics.ts";
import { excludedMiddle, proveCongruence, proveTautology } from "../decision-procedures.ts";
import { proveFirstOrder } from "../first-order.ts";
import { integerEqualitySplits, proveRealLinearArithmetic, unplacedRealAtoms, type RealLinearArithmeticContext } from "../real-linarith.ts";
import { proveRationalLinearArithmetic } from "../rational-linarith.ts";
import { decideFiniteSet, FiniteDecideError, type FiniteNames } from "../finite-decide.ts";
import type { ProofNarrativeEntry, TacticScopeEntry, TacticStateSnapshot, TacticSuggestion, TacticTrace, TacticTraceStep } from "../tactic-trace.ts";
import { RewriteInstancesError, SurfaceError, codedError } from "./errors.ts";
import type { SurfaceScope } from "./types.ts";
import { surfaceEnvironments, surfaceState } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, malformedIdentifier, surfaceSymbol } from "./syntax.ts";
import type { Binder } from "./syntax.ts";
import { registrationTables } from "./registrations.ts";
import { shortName, splitTacticLine } from "./theorems.ts";
import type { LocalProof, TacticGoal } from "./theorems.ts";
import { elaborateTacticTheorem } from "./tactic-engine.ts";
import { atomFacts, bridgeDefinition, conjunctionParts, defaultEquivalenceStep, expandCountedPremises, fieldReadingRules, openedAtoms, openedGuardFacts, readFieldsInFact, resolveLocalProof, routineGuardPredicate, substituteNamedTerm, unfoldFormula, unfoldPredicateFact, unfoldPredicateGoal } from "./tactic-support.ts";
import type { ConstructorComponents, ProofExpressionContext } from "./tactic-support.ts";
import { proveRingConstantMembership } from "./ring.ts";
import { hiddenPrivate, preferredDefinitionProof, resolutionCandidates, resolveOptional, scopeVisibility, visibleDeclaration, visibleInfixNotations, visibleInstanceNames } from "./resolution.ts";
import { freshSurfaceVariable, isGuardBinder, predicateSoftGuardCount } from "./binders.ts";
import { balanced, findTopLevel, outerParenthesized, parseFormula } from "./formula-parser.ts";
import type { ImplicitOverride } from "./formula-parser.ts";
import { elaborateApplicationArguments } from "./sorts.ts";
import { NATURAL_ADDITION, parseTerm, splitTopLevel, successorDeep } from "./term-parser.ts";

/**
 * Match a requirement against an anonymous constructor `⟨a, b⟩` in a with
 * list, so the components fix the theorem's parameters exactly as named
 * entries do: each conjunct is matched against the fact its component
 * names, and a witness term fills an existential. Nested constructors
 * recurse. A component that is not a local fact or term, or that meets its
 * conjunct only through a definition, makes the match fail; the
 * constructor is then checked against the premise once the parameters
 * are known from elsewhere, as before.
 */
export function matchConstructorPremise(
  target: Formula, text: string, parameters: ReadonlySet<string>,
  inferred: Map<string, Term>, components: ConstructorComponents,
): boolean {
  const parts = (constructor: string): string[] =>
    splitTopLevel(constructor.trim().slice(1, -1), ",")
      .map(part => part.trim());
  const matchParts = (formula: Formula, remaining: readonly string[]): boolean => {
    if (remaining.length === 0) return false;
    if (remaining.length === 1) return matchComponent(formula, remaining[0]!);
    if (formula.tag === "and") {
      return matchComponent(formula.left, remaining[0]!) &&
        matchParts(formula.right, remaining.slice(1));
    }
    if (formula.tag === "exists") {
      const witness = components.term(remaining[0]!);
      // A witness naming a parameter would be read as the parameter once
      // substituted into the body, so such a component is left alone.
      if (!witness) return false;
      if ([...freeTermVariables(witness)].some(name => parameters.has(name))) return false;
      const body = substituteFormula(formula.body, formula.variable, witness);
      return matchParts(body, remaining.slice(1));
    }
    return false;
  };
  const matchComponent = (formula: Formula, component: string): boolean => {
    if (/^⟨.*⟩$/su.test(component)) return matchParts(formula, parts(component));
    const statement = components.formula(component);
    return statement !== null && statement !== undefined &&
      (components.match ?? ((target, actual, bindings) => matchNamedPremise(target, actual, parameters, bindings)))(formula, statement, inferred);
  };
  return matchParts(target, parts(text));
}

/** A term built from numerals alone: a numeral, or an application of such terms. */
export function literalLeaved(term: Term): boolean {
  if (term.tag === "nat" || naturalValue(term) !== undefined) return true;
  return term.tag === "app" && term.args.length > 0 && term.args.every(literalLeaved);
}

/** An equation between terms built from numerals alone, `1 + 1 = 2`. */
export function closedLiteralEquation(formula: Formula): boolean {
  return formula.tag === "eq" && literalLeaved(formula.left) && literalLeaved(formula.right);
}

/** Whether a term mentions a numeral literal anywhere. */
export function mentionsLiteral(term: Term): boolean {
  return term.tag === "nat" || (term.tag === "app" && term.args.some(mentionsLiteral));
}

/**
 * The maximal subterms of a formula that are arithmetic on literals alone:
 * applications whose every leaf is a numeral, such as `1 + 1` and
 * `succ(1)`, and not themselves numerals, standing inside a term that is
 * not one. A whole side `1 * 1` of an equation is a computation the fact
 * is about and stays; a constant, a variable, or a term under a binder's
 * variable is never folded.
 */
export function literalArithmeticTerms(formula: Formula, includeWhole = false): Term[] {
  const found: Term[] = [];
  const visitTerm = (term: Term, whole = true): void => {
    if (term.tag !== "app" || naturalValue(term) !== undefined) return;
    if (literalLeaved(term)) {
      if ((includeWhole || !whole) && !found.some(item => termEquals(item, term))) found.push(term);
      return;
    }
    for (const argument of term.args) visitTerm(argument, false);
  };
  const visit = (current: Formula): void => {
    switch (current.tag) {
      case "bottom": return;
      case "eq": visitTerm(current.left); visitTerm(current.right); return;
      case "pred": for (const argument of current.args) visitTerm(argument); return;
      case "and": case "or": case "imp": case "iff": visit(current.left); visit(current.right); return;
      case "forall": case "exists": visit(current.body); return;
    }
  };
  visit(formula);
  return found;
}

/**
 * Closed natural arithmetic on literals in an instantiated statement,
 * `p ^ (1 + 1)` after `thm at …, 1`, folded to the numeral it evaluates
 * to, `p ^ 2`, as the printer and simp decide closed numerals; each fold
 * is the kernel's computation of the literal term, applied as a rewrite.
 * A term the kernel does not evaluate to a numeral is left as written.
 */
/**
 * omega's view of the naturals: each natural term is cast to ℤ by
 * integerOfNat, the cast pushed through +, *, succ, and numerals with a
 * checked equation, the remaining natural terms kept as atoms that are each
 * at least 0. Comparisons and equalities of naturals, and their negations,
 * move to ℤ by the order-reflecting laws of the cast, and a natural goal is
 * proved in ℤ and moved back.
 */
export function naturalTransport(
  kernel: Kernel, scope: SurfaceScope, refinements: ReturnType<typeof prepareRefinementProver>,
  assumptions: () => readonly Formula[],
): { lift: (goal: Formula, facts: readonly LocalProof[]) => { goal: Formula; facts: LocalProof[]; back: (proof: Proof) => Proof } | undefined;
    scan: (formulas: readonly Formula[]) => LocalProof[];
    remainders: (formulas: readonly Formula[]) => LocalProof[] } | undefined {
  const predicate = (name: string, arity: number): string | undefined =>
    resolveOptional(name, scope, candidate => kernel.predicates.get(candidate) === arity);
  const fn = (name: string, arity: number): string | undefined =>
    resolveOptional(name, scope, candidate => kernel.functions.get(candidate) === arity);
  const law = (name: string): string | undefined => resolveOptional(name, scope, candidate => kernel.theorems.has(candidate));
  const natPredicate = predicate("Nat", 1);
  const natLe = predicate("LessEqual", 2);
  const natLess = predicate("Less", 2);
  const natAdd = fn("add", 2);
  const natMul = fn("mul", 2);
  const cast = fn("integerOfNat", 1);
  const intLe = predicate("integerLe", 2);
  const intLess = predicate("integerLess", 2);
  const laws = {
    add: law("integerOfNat.add"), mul: law("integerOfNat.mul"), succ: law("integerLinarith.ofNat_succ"),
    numeral: law("integerLinarith.ofNat_numeral"), nonneg: law("integerLe.ofNat_nonneg"),
    le: law("integerLe.ofNat_iff"), less: law("integerLess.ofNat_iff"), injective: law("integerOfNat.injective"),
  };
  const natSub = fn("sub", 2);
  const subLaw = law("integerLinarith.ofNat_sub");
  const natMod = fn("mod", 2);
  const modLess = law("mod.less");
  const modEquation = law("mod.equation");
  const natQuotient = fn("quotientNat", 2);
  const quotientEquation = law("quotientNat.equation");
  if (!natPredicate || !natLe || !natLess || !cast || !intLe || !intLess || Object.values(laws).some(item => !item)) return undefined;
  // Naturals the search assumed, such as an opened quotient, with their facts.
  const known = new Map<string, Proof>();
  const nat0 = (): Term => nat(0);
  // Sums, products, and successors of naturals are natural; this sees an
  // assumed natural, such as an opened quotient, inside a sum.
  const isNatural = (term: Term): boolean =>
    naturalValue(term) !== undefined || known.has(termCanonical(term)) ||
    (term.tag === "app" && term.args.length === 2 && (term.fn === natAdd || term.fn === natMul) && term.args.every(isNatural)) ||
    refinements.prove(term, natPredicate) !== undefined;
  // Nat(t) for an assumed natural, or a sum or product of naturals by the
  // closure laws, before the refinement rules.
  const closure = { add: law("add.closed"), mul: law("mul.closed") };
  const naturalEvidence = (term: Term): Proof | undefined => {
    const assumed = known.get(termCanonical(term));
    if (assumed) return assumed;
    const refined = refinements.prove(term, natPredicate);
    if (refined) return refined;
    const closed = term.tag === "app" && term.args.length === 2
      ? term.fn === natAdd ? closure.add : term.fn === natMul ? closure.mul : undefined : undefined;
    if (!closed || term.tag !== "app") return undefined;
    try {
      let result: Proof = at(theorem(closed), term.args[1]!, term.args[0]!);
      for (let step = 0; step < 4; step += 1) {
        const formula = kernel.checkProof(result, [...assumptions()]);
        if (formula.tag !== "imp") return formulaEquals(formula, pred(natPredicate, term)) ? result : undefined;
        if (formula.left.tag !== "pred" || formula.left.pred !== natPredicate) return undefined;
        const premise = naturalEvidence(formula.left.args[0]!);
        if (!premise) return undefined;
        result = impElim(result, premise);
      }
    } catch { /* not closed */ }
    return undefined;
  };
  const discharge = (proof: Proof): Proof | undefined => {
    let result = proof;
    for (let step = 0; step < 8; step += 1) {
      const formula = kernel.checkProof(result, [...assumptions()]);
      if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length !== 1) return result;
      const evidence = formula.left.pred === natPredicate ? naturalEvidence(formula.left.args[0]!)
        : refinements.prove(formula.left.args[0]!, formula.left.pred);
      if (!evidence) return undefined;
      result = impElim(result, evidence);
    }
    return result;
  };
  const instance = (name: string, ...terms: Term[]): Proof | undefined => {
    try { return discharge(at(theorem(name), ...terms)); } catch { return undefined; }
  };
  // ↑t = t′ with the cast pushed inside.
  const push = (term: Term, atoms: Map<string, Term>): { term: Term; equation: Proof } | undefined => {
    const value = naturalValue(term);
    if (value !== undefined) {
      const equation = instance(laws.numeral!, term);
      if (!equation) return undefined;
      const formula = kernel.checkProof(equation, [...assumptions()]);
      return formula.tag === "eq" ? { term: formula.right, equation } : undefined;
    }
    if (term.tag === "app" && term.args.length === 2 && (term.fn === natAdd || term.fn === natMul)) {
      const left = push(term.args[0]!, atoms);
      const right = left && push(term.args[1]!, atoms);
      const split = right && instance(term.fn === natAdd ? laws.add! : laws.mul!, term.args[0]!, term.args[1]!);
      if (!left || !right || !split) return undefined;
      const formula = kernel.checkProof(split, [...assumptions()]);
      if (formula.tag !== "eq" || formula.right.tag !== "app" || formula.right.args.length !== 2) return undefined;
      const outer = formula.right.fn;
      return { term: app(outer, left.term, right.term), equation: trans(split, congr(outer, left.equation, right.equation)) };
    }
    if (term.tag === "app" && term.fn === "succ" && term.args.length === 1) {
      const inner = push(term.args[0]!, atoms);
      const step = inner && instance(laws.succ!, term.args[0]!);
      if (!inner || !step) return undefined;
      const formula = kernel.checkProof(step, [...assumptions()]);
      if (formula.tag !== "eq" || formula.right.tag !== "app" || formula.right.args.length !== 2) return undefined;
      const outer = formula.right.fn;
      return { term: app(outer, inner.term, formula.right.args[1]!), equation: trans(step, congr(outer, inner.equation, refl(formula.right.args[1]!))) };
    }
    if (!isNatural(term)) return undefined;
    atoms.set(termCanonical(term), term);
    return { term: app(cast, term), equation: refl(app(cast, term)) };
  };
  // An atomic fact about naturals as a fact about integers, with the two
  // implications between them.
  const atom = (formula: Formula, atoms: Map<string, Term>):
      { formula: Formula; forward: (proof: Proof) => Proof; backward: (proof: Proof) => Proof } | undefined => {
    let left: Term, right: Term, kind: "le" | "less" | "eq";
    if (formula.tag === "pred" && (formula.pred === natLe || formula.pred === natLess) && formula.args.length === 2) {
      [left, right] = [formula.args[0]!, formula.args[1]!];
      kind = formula.pred === natLe ? "le" : "less";
    } else if (formula.tag === "eq" && isNatural(formula.left) && isNatural(formula.right) &&
        !(naturalValue(formula.left) !== undefined && naturalValue(formula.right) !== undefined)) {
      [left, right] = [formula.left, formula.right];
      kind = "eq";
    } else return undefined;
    const pushedLeft = push(left, atoms);
    const pushedRight = pushedLeft && push(right, atoms);
    if (!pushedLeft || !pushedRight) return undefined;
    const castLeft = app(cast, left), castRight = app(cast, right);
    const build = (a: Term, b: Term): Formula => kind === "eq" ? eq(a, b) : pred(kind === "le" ? intLe : intLess, a, b);
    // ↑l R ↑r ⟷ l′ R r′, by rewriting each side with its equation.
    const rewrite = (proof: Proof, reverse: boolean): Proof => {
      const v1 = "__omegaLeft", v2 = "__omegaRight";
      const first = reverse
        ? eqElim(pushedLeft.equation, v1, build(v(v1), pushedRight.term), proof, true)
        : eqElim(pushedLeft.equation, v1, build(v(v1), castRight), proof);
      return reverse
        ? eqElim(pushedRight.equation, v2, build(castLeft, v(v2)), first, true)
        : eqElim(pushedRight.equation, v2, build(pushedLeft.term, v(v2)), first);
    };
    const target = build(pushedLeft.term, pushedRight.term);
    const forward = (proof: Proof): Proof => {
      const lifted = kind === "eq" ? congr(cast, proof)
        : impElim(iffElimRight(instance(kind === "le" ? laws.le! : laws.less!, left, right)!), proof);
      return rewrite(lifted, false);
    };
    const backward = (proof: Proof): Proof => {
      const lowered = rewrite(proof, true);
      return kind === "eq" ? impElim(instance(laws.injective!, left, right)!, lowered)
        : impElim(iffElimLeft(instance(kind === "le" ? laws.le! : laws.less!, left, right)!), lowered);
    };
    try {
      if (kind !== "eq" && !instance(kind === "le" ? laws.le! : laws.less!, left, right)) return undefined;
      if (kind === "eq" && !instance(laws.injective!, left, right)) return undefined;
    } catch { return undefined; }
    return { formula: target, forward, backward };
  };
  return {
    lift: (goal, facts) => {
      const atoms = new Map<string, Term>();
      const moved: LocalProof[] = [];
      for (const fact of facts) {
        if (fact.formula.tag === "pred" && fact.formula.pred === natPredicate && fact.formula.args.length === 1) {
          known.set(termCanonical(fact.formula.args[0]!), fact.proof);
        }
      }
      for (const fact of facts) {
        const direct = atom(fact.formula, atoms);
        if (direct) {
          try { moved.push({ formula: direct.formula, proof: direct.forward(fact.proof) }); } catch { /* left as it is */ }
          continue;
        }
        const negated = fact.formula.tag === "imp" && fact.formula.right.tag === "bottom" ? atom(fact.formula.left, atoms) : undefined;
        if (negated) {
          // ¬P gives ¬P′: from P′ back to P, then ⊥.
          moved.push({ formula: not(negated.formula),
            proof: impIntro(negated.formula, impElim(fact.proof, negated.backward(assume(negated.formula)))) });
        }
      }
      let movedGoal: Formula = goal;
      let back: (proof: Proof) => Proof = proof => proof;
      const direct = atom(goal, atoms);
      const negated = !direct && goal.tag === "imp" && goal.right.tag === "bottom" ? atom(goal.left, atoms) : undefined;
      if (direct) {
        movedGoal = direct.formula;
        back = direct.backward;
      } else if (negated) {
        movedGoal = not(negated.formula);
        back = proof => impIntro(goal.tag === "imp" ? goal.left : goal,
          impElim(proof, negated.forward(assume(goal.tag === "imp" ? goal.left : goal))));
      } else if (goal.tag !== "bottom" && !moved.length) return undefined;
      moved.push(...atomFacts(atoms));
      return { goal: movedGoal, facts: [...facts, ...moved], back };
    },
    // The facts the atoms of a formula bring: each is at least 0, and a
    // truncated difference splits into its two cases.
    scan: (formulas: readonly Formula[]) => {
      const atoms = new Map<string, Term>();
      const visit = (formula: Formula): void => {
        if (atom(formula, atoms)) return;
        if (formula.tag === "imp" || formula.tag === "and" || formula.tag === "or" || formula.tag === "iff") {
          visit(formula.left); visit(formula.right);
        }
      };
      formulas.forEach(visit);
      return atomFacts(atoms);
    },
    // A remainder by a nonzero literal, n % k, brings n % k < k and
    // ∃ q, Nat(q) ∧ n = k * q + n % k, as facts about naturals for the
    // search to move and open.
    // A quotient, n / k, brings n = k * (n / k) + n % k, and its remainder
    // then brings its own facts.
    remainders: (formulas: readonly Formula[]) => {
      const found = new Map<string, Term>();
      const quotients = new Map<string, Term>();
      const visitTerm = (term: Term): void => {
        if (term.tag !== "app") return;
        term.args.forEach(visitTerm);
        if (term.fn === natMod && term.args.length === 2 && naturalValue(term.args[1]!) !== 0n) found.set(termCanonical(term), term);
        if (natQuotient && natMod && quotientEquation && term.fn === natQuotient && term.args.length === 2) {
          quotients.set(termCanonical(term), term);
          const remainder = app(natMod, term.args[0]!, term.args[1]!);
          if (naturalValue(term.args[1]!) !== 0n) found.set(termCanonical(remainder), remainder);
        }
      };
      const visit = (formula: Formula): void => {
        switch (formula.tag) {
          case "eq": visitTerm(formula.left); visitTerm(formula.right); return;
          case "pred": formula.args.forEach(visitTerm); return;
          case "bottom": return;
          case "forall": case "exists": return;
          default: visit(formula.left); visit(formula.right);
        }
      };
      formulas.forEach(visit);
      const facts: LocalProof[] = [];
      for (const term of quotients.values()) {
        const [n, k] = term.args as [Term, Term];
        try {
          const proof = discharge(at(theorem(quotientEquation!), k, n));
          if (proof) facts.push({ formula: kernel.checkProof(proof, [...assumptions()]), proof });
        } catch { /* the law does not apply here */ }
      }
      for (const term of found.values()) {
        const [n, k] = term.args as [Term, Term];
        if (naturalValue(k) === undefined) {
          // A divisor that is not a literal: either it is 0, or the
          // remainder is below it. The search splits the disjunction.
          if (!modLess || !isNatural(k)) continue;
          try {
            const guarded = discharge(at(theorem(modLess), n, k));
            if (!guarded) continue;
            const zero = eq(k, nat0());
            const below = impElim(guarded, assume(not(zero)));
            const less = kernel.checkProof(below, [...assumptions(), not(zero)]);
            const proof = orElim(excludedMiddle(zero), orIntroLeft(assume(zero), less), orIntroRight(zero, below));
            facts.push({ formula: kernel.checkProof(proof, [...assumptions()]), proof });
          } catch { /* the law does not apply here */ }
          continue;
        }
        let nonzero: Proof | undefined;
        try { nonzero = proveLiteralDisequality(kernel, k, nat0()); } catch { nonzero = undefined; }
        if (!nonzero || !modLess || !modEquation) continue;
        for (const name of [modLess, modEquation]) {
          try {
            const guarded = discharge(at(theorem(name), ...(name === modLess ? [n, k] : [n, k])));
            if (!guarded) continue;
            const proof = impElim(guarded, nonzero);
            facts.push({ formula: kernel.checkProof(proof, [...assumptions()]), proof });
          } catch { /* the law does not apply here */ }
        }
      }
      return facts;
    },
  };
  function atomFacts(atoms: ReadonlyMap<string, Term>): LocalProof[] {
    const facts: LocalProof[] = [];
    for (const term of atoms.values()) {
      const nonneg = instance(laws.nonneg!, term);
      if (nonneg) facts.push({ formula: kernel.checkProof(nonneg, [...assumptions()]), proof: nonneg });
      if (subLaw && natSub && term.tag === "app" && term.fn === natSub && term.args.length === 2) {
        const cases = instance(subLaw, term.args[0]!, term.args[1]!);
        if (cases) facts.push({ formula: kernel.checkProof(cases, [...assumptions()]), proof: cases });
        // The operands of a difference are naturals too. A literal operand
        // is a numeral of ℤ: its cast, which the law leaves as written, is
        // equated with the numeral the other facts use.
        for (const operand of term.args) {
          if (naturalValue(operand) !== undefined) {
            const numeral = instance(laws.numeral!, operand);
            if (numeral) facts.push({ formula: kernel.checkProof(numeral, [...assumptions()]), proof: numeral });
            continue;
          }
          // A compound operand, n + 11, has its cast pushed through as
          // elsewhere: ↑(n + 11) = ↑n + 11 relates it to the other atoms.
          const pushed = push(operand, new Map(atoms));
          if (pushed && !termEquals(pushed.term, app(cast!, operand))) {
            try { facts.push({ formula: kernel.checkProof(pushed.equation, [...assumptions()]), proof: pushed.equation }); } catch { /* left as an atom */ }
          }
          if (atoms.has(termCanonical(operand))) continue;
          const operandNonneg = instance(laws.nonneg!, operand);
          if (operandNonneg) facts.push({ formula: kernel.checkProof(operandNonneg, [...assumptions()]), proof: operandNonneg });
        }
      }
    }
    return facts;
  }
}

export function foldLiteralArithmetic(kernel: Kernel, proof: Proof, assumptions: readonly Formula[], includeWhole = false): LocalProof {
  let formula = kernel.checkProof(proof, assumptions);
  for (const term of literalArithmeticTerms(formula, includeWhole)) {
    let value: Term;
    try { value = kernel.evaluate(term); } catch { continue; }
    if (naturalValue(value) === undefined || termEquals(value, term)) continue;
    try {
      const rewritten = rewriteFact(kernel, proof, kernel.proveComputation(term, value), assumptions);
      proof = rewritten.proof;
      formula = rewritten.formula;
    } catch { continue; }
  }
  return { proof, formula };
}

/** A goal with its closed arithmetic on literals folded, and the lift back to the goal as written; undefined when nothing folds. */
export function foldGoalLiterals(kernel: Kernel, goal: Formula, assumptions: readonly Formula[], includeWhole = false): GoalRewrite | undefined {
  let result: GoalRewrite | undefined;
  for (const term of literalArithmeticTerms(goal, includeWhole)) {
    let value: Term;
    try { value = kernel.evaluate(term); } catch { continue; }
    if (naturalValue(value) === undefined || termEquals(value, term)) continue;
    try {
      const previous = result;
      const step = rewriteGoal(kernel, previous?.goal ?? goal, kernel.proveComputation(term, value), assumptions);
      result = previous ? { goal: step.goal, lift: proof => previous.lift(step.lift(proof)) } : step;
    } catch { continue; }
  }
  return result;
}

/** A numeral, or the constructor form zero/succ(…) an induction case substitutes for it. */
export function numeralShaped(term: Term): boolean {
  return term.tag === "nat" || (term.tag === "app" && (term.fn === "zero" || term.fn === "succ"));
}

/**
 * Structural matching of a requirement against a fact: the parameters are
 * the pattern's variables that may be instantiated, and every binding is
 * recorded in `inferred`. A numeral and the constructor term of the same
 * value, `0` and `zero`, match as the kernel identifies them. A variable
 * of the fact named in `flexible` stands for a term not yet known, as an
 * outer application's open parameter does while a nested application is
 * elaborated: it matches any pattern term without a binding.
 */
export function matchNamedPremise(pattern: Formula, actual: Formula,
  parameters: ReadonlySet<string>, inferred: Map<string, Term>,
  bound: ReadonlySet<string> = new Set(), flexible?: ReadonlySet<string>): boolean {
  const term = (left: Term, right: Term): boolean => {
    if (right.tag === "var" && flexible?.has(right.name)) return true;
    if (left.tag === "var" && parameters.has(left.name)) {
      if ([...freeTermVariables(right)].some(name => bound.has(name))) return false;
      const previous = inferred.get(left.name);
      // Up to the spelling of a successor, which the application bridges.
      if (previous) return termEquals(previous, right) || termEquals(successorDeep(previous), successorDeep(right));
      inferred.set(left.name, right);
      return true;
    }
    if (numeralShaped(left) || numeralShaped(right)) {
      const leftValue = naturalValue(left);
      const rightValue = naturalValue(right);
      if (leftValue !== undefined && rightValue !== undefined) return leftValue === rightValue;
      // succ(p) against a positive numeral matches p against the predecessor,
      // so a pattern succ(n) with n open meets the fact's 1.
      if (left.tag === "app" && left.fn === "succ" && left.args.length === 1 && rightValue !== undefined && rightValue > 0n) {
        return term(left.args[0]!, nat(String(rightValue - 1n)));
      }
      if (right.tag === "app" && right.fn === "succ" && right.args.length === 1 && leftValue !== undefined && leftValue > 0n) {
        return term(nat(String(leftValue - 1n)), right.args[0]!);
      }
      if (leftValue !== undefined || rightValue !== undefined) return false;
    }
    // succ(t) is t + 1, so a premise about a + c meets it with c = 1; the
    // application bridges the two spellings.
    if (left.tag === "app" && left.fn === NATURAL_ADDITION && left.args.length === 2 &&
        right.tag === "app" && right.fn === "succ" && right.args.length === 1) {
      const saved = new Map(inferred);
      if (term(left.args[1]!, nat(1)) && term(left.args[0]!, right.args[0]!)) return true;
      inferred.clear();
      for (const [key, value] of saved) inferred.set(key, value);
      return false;
    }
    if (left.tag === "app" && left.fn === "succ" && left.args.length === 1 &&
        right.tag === "app" && right.fn === NATURAL_ADDITION && right.args.length === 2 && naturalValue(right.args[1]!) === 1n) {
      return term(left.args[0]!, right.args[0]!);
    }
    if (left.tag !== right.tag) return false;
    if (left.tag === "var" && right.tag === "var") return left.name === right.name;
    if (left.tag === "nat" && right.tag === "nat") return left.value === right.value;
    return left.tag === "app" && right.tag === "app" && left.fn === right.fn &&
      left.args.length === right.args.length && left.args.every((arg, i) => term(arg, right.args[i]!));
  };
  if (pattern.tag !== actual.tag) return false;
  switch (pattern.tag) {
    case "bottom": return true;
    case "eq": return actual.tag === "eq" && term(pattern.left, actual.left) && term(pattern.right, actual.right);
    case "pred": return actual.tag === "pred" && pattern.pred === actual.pred &&
      pattern.args.length === actual.args.length && pattern.args.every((arg, i) => term(arg, actual.args[i]!));
    case "and": case "or": case "imp": case "iff":
      return actual.tag === pattern.tag &&
        matchNamedPremise(pattern.left, actual.left, parameters, inferred, bound, flexible) &&
        matchNamedPremise(pattern.right, actual.right, parameters, inferred, bound, flexible);
    case "forall": case "exists": {
      if (actual.tag !== pattern.tag) return false;
      const forbidden = new Set([...parameters, ...bound,
        ...freeFormulaVariables(pattern.body), ...freeFormulaVariables(actual.body)]);
      for (const value of inferred.values()) for (const name of freeTermVariables(value)) forbidden.add(name);
      const fresh = freshSurfaceVariable("__premise_bound", forbidden);
      return matchNamedPremise(substituteFormula(pattern.body, pattern.variable, v(fresh)),
        substituteFormula(actual.body, actual.variable, v(fresh)), parameters, inferred, new Set([...bound, fresh]), flexible);
    }
  }
}

/** A rewrite rule's side: a term of an equation, or a formula of an equivalence. */
export type RuleSide = { readonly term: Term } | { readonly formula: Formula };

/**
 * The distinct instantiations of a rewrite rule's side that occur in a
 * formula: each subterm (or, for an equivalence rule, each subformula)
 * the side matches, with the bindings it fixes beyond those already
 * inferred. A subterm mentioning a variable bound above it is not an
 * instance. `rw thm with facts` uses this to fix the parameters the named
 * premises leave open.
 */
export function ruleSideInstances(
  side: RuleSide, target: Formula, parameters: ReadonlySet<string>, inferred: ReadonlyMap<string, Term>,
): Map<string, Term>[] {
  const found: Map<string, Term>[] = [];
  const record = (candidate: Map<string, Term>): void => {
    if (candidate.size === inferred.size) return;
    if (found.some(item => item.size === candidate.size &&
      [...candidate].every(([name, value]) => item.has(name) && termEquals(value, item.get(name)!)))) return;
    found.push(candidate);
  };
  const visitTerm = (term: Term, bound: ReadonlySet<string>): void => {
    if ("term" in side) {
      const candidate = new Map(inferred);
      if (matchNamedPremise(eq(side.term, side.term), eq(term, term), parameters, candidate, bound)) record(candidate);
    }
    if (term.tag === "app") for (const argument of term.args) visitTerm(argument, bound);
  };
  const visit = (formula: Formula, bound: ReadonlySet<string>): void => {
    if ("formula" in side) {
      const candidate = new Map(inferred);
      if (matchNamedPremise(side.formula, formula, parameters, candidate, bound)) record(candidate);
    }
    switch (formula.tag) {
      case "bottom": return;
      case "eq": visitTerm(formula.left, bound); visitTerm(formula.right, bound); return;
      case "pred": for (const argument of formula.args) visitTerm(argument, bound); return;
      case "and": case "or": case "imp": case "iff": visit(formula.left, bound); visit(formula.right, bound); return;
      case "forall": case "exists": visit(formula.body, new Set([...bound, formula.variable])); return;
    }
  };
  visit(target, new Set());
  return found;
}

export function parseProofExpression(
  kernel: Kernel,
  text: string,
  current: TacticGoal,
  variables: ReadonlySet<string>,
  line: number,
  scope: SurfaceScope,
  expressionContext: ProofExpressionContext = {},
): Proof {
  text = expandCountedPremises(text, line);
  const visibility = scopeVisibility(kernel, scope);
  // The instance a repeated rewrite supplies is for this application only,
  // never for the nested applications in its with list.
  const rewriteInstance = expressionContext.rewriteInstance;
  if (rewriteInstance) {
    const { rewriteInstance: _own, ...outer } = expressionContext;
    expressionContext = outer;
  }
  // A parenthesized proof expression groups an application, as inside the
  // components of refine ⟨…⟩ where commas separate components.
  while (outerParenthesized(text.trim())) text = text.trim().slice(1, -1);
  // (by tactics): a proof of the proposition the position expects, by a
  // script run here, as in ⟨y, yIn, (by contradiction)⟩ or
  // thm with (by omega).
  const syntax = parseProofSyntax(text);
  const inlineScript = syntax?.kind === "script" ? [text, syntax.body] : null;
  if (syntax?.kind === "script" && inlineScript) {
    // (by tactics : P), as Lean writes it: the script proves the stated P,
    // which a position with no expected proposition, rcases (by omega : …),
    // needs. The proposition follows the last ` : ` outside brackets.
    let ascribed: Formula | undefined;
    if (syntax.ascription !== undefined) {
      try {
        ascribed = parseFormula(syntax.ascription, kernel, variables, line, scope);
        inlineScript[1] = syntax.script;
      } catch (error) { if (!(error instanceof SurfaceError)) throw error; }
    }
    const wanted = ascribed ?? expressionContext.expectedConclusion;
    if (!wanted) {
      throw new SurfaceError(line, "a proof (by …) here has no proposition to prove; state it with have h : P by …, or place it where the proposition is known");
    }
    const scriptLines = [{ number: line, text: inlineScript[1]!.trim(), indent: 2 }].flatMap(splitTacticLine);
    const nested = elaborateTacticTheorem(kernel, "", [], [], [], wanted, scriptLines, scope,
      { assumptions: current.assumptions, locals: current.locals, variables: current.variables });
    if (!nested) throw new SurfaceError(line, `(by ${inlineScript[1]!.trim()}) did not prove ${formatFormula(wanted)}`);
    return nested.proof;
  }
  // A parenthesised application takes projections: `(thm with h).left`,
  // `.right`, `.forward`, and `.backward` elaborate the application and
  // project its statement, through a predicate definition whose body is
  // a conjunction, wherever a proof expression is accepted.
  // A parenthesised application without a projection is the head of a
  // further application: `(thm with h) with u, hu`.
  // The head is the balanced leading group: a later entry may be
  // parenthesised too, `(thm with h).forward with (lemma with k)`.
  const projected = syntax?.kind === "projected"
    ? [text.trim(), syntax.head, syntax.projections.map(part => `.${part}`).join(""), syntax.rest] as const : undefined;
  if (projected && (projected[2] || projected[3]) && outerParenthesized(projected[1]!)) {
    const { expectedConclusion: _expected, flexibleVariables: _flexible, applicationGoal: _apply, ...inner } = expressionContext;
    let proof = parseProofExpression(kernel, projected[1]!, current, variables, line, scope, inner);
    let formula = kernel.checkProof(proof, current.assumptions);
    for (const part of projected[2] ? projected[2].slice(1).split(".") : []) {
      if (formula.tag === "pred") {
        const unfolded = unfoldPredicateFact(kernel, scope, line, { formula, proof }, current.assumptions,
          part === "left" || part === "right" ? ["and"] : ["iff"]);
        if (unfolded) ({ formula, proof } = unfolded);
      }
      if (part === "left" || part === "right") {
        if (formula.tag !== "and") throw new SurfaceError(line, `${text.trim()}: .${part} requires a conjunction, found ${formatFormula(formula)}`);
        proof = part === "left" ? andElimLeft(proof) : andElimRight(proof);
        formula = part === "left" ? formula.left : formula.right;
      } else {
        if (formula.tag !== "iff") throw new SurfaceError(line, `${text.trim()}: .${part} requires an equivalence, found ${formatFormula(formula)}`);
        proof = part === "forward" ? iffElimLeft(proof) : iffElimRight(proof);
        formula = part === "forward" ? imp(formula.left, formula.right) : imp(formula.right, formula.left);
      }
    }
    if (!projected[3]) return proof;
    // The projected fact applies to a with or at list as a local fact does.
    const name = freshSurfaceVariable("__projected", new Set([...variables, ...current.locals.keys()]));
    const locals = new Map(current.locals);
    locals.set(name, { formula, proof });
    return parseProofExpression(kernel, `${name}${projected[3]}`, { ...current, locals }, variables, line, scope, expressionContext);
  }
  // An anonymous constructor ⟨a, b⟩ is a proof of the expected proposition,
  // assembled as refine would assemble it; it needs that proposition, which
  // exact, show, an annotated have, and a with position all supply.
  if (/^⟨.*⟩$/su.test(text.trim())) {
    const wanted = expressionContext.expectedConclusion;
    if (!wanted) throw new SurfaceError(line, "an anonymous constructor ⟨…⟩ needs an expected proposition here; name the fact or use refine");
    const scriptLines = [{ number: line, text: `exact ${text.trim()}`, indent: 2 }].flatMap(splitTacticLine);
    const nested = elaborateTacticTheorem(kernel, "", [], [], [], wanted, scriptLines, scope,
      { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!;
    return nested.proof;
  }
  // `thm{x := t}.forward at a, b with h, *`, its parts read by the proof syntax.
  if (syntax?.kind !== "application") throw new SurfaceError(line, `malformed proof reference ${text.trim()}`);
  const supplied = syntax.with
    ? splitTopLevel(syntax.with, ",").map(item => item.trim()).filter(Boolean)
    : [];
  const atMatch = [syntax.reference, syntax.reference, syntax.at] as const;
  const reference = syntax.reference;
  const direction = syntax.direction;
  const referenceMatch = [reference, syntax.name, syntax.implicit] as const;
  const baseName = referenceMatch[1]!;
  if (!QUALIFIED_IDENTIFIER.test(baseName) && /[\p{L}\p{M}\p{N}_']-[\p{L}\p{M}\p{N}_']|-[\p{L}\p{N}_]/u.test(baseName)) {
    throw new SurfaceError(line, malformedIdentifier("proof", baseName));
  }
  const localReference = resolveLocalProof(current.locals, baseName, line, { kernel, scope, assumptions: current.assumptions });
  let proof = localReference?.proof ?? resolveProof(kernel, baseName, line, scope);
  // A local fact that is a transparent predicate application, such as
  // subset : A ⊆ B, applies to arguments through its definition: the body
  // is exposed once, as unfold … at would, when arguments are supplied.
  // ∀ x, P → ∀ y, Q → R as ∀ x, ∀ y, P → Q → R, when more entries are named
  // than the leading premises take: the binders then all come first, as a
  // theorem's do, and hf with hx, hy, same reads across them. A binder
  // whose name occurs free in an earlier premise is left in place.
  const prenexLocalFact = (base: Proof, formula: Formula, named: number, evidence: readonly Formula[] = []): { proof: Proof; formula: Formula } | undefined => {
    let body = formula;
    const outer = new Set<string>();
    while (body.tag === "forall") { outer.add(body.variable); body = body.body; }
    const leadingPremises: Formula[] = [];
    let probe = body;
    while (probe.tag === "imp") { leadingPremises.push(probe.left); probe = probe.right; }
    // An entry that fits none of the leading premises is meant for a
    // premise under a nested binder.
    const fitsLeading = (item: Formula): boolean =>
      leadingPremises.some(premise => matchFormula(premise, item, outer, new Map()));
    if (probe.tag !== "forall" || (named <= leadingPremises.length && evidence.every(fitsLeading))) return undefined;
    // The binders are renamed apart from every name in scope, so that the
    // generalization over them is sound whatever the context calls its
    // variables.
    const taken = new Set<string>([...variables, ...current.assumptions.flatMap(item => [...freeFormulaVariables(item)]),
      ...[...current.locals.values()].flatMap(item => [...freeFormulaVariables(item.formula)]), ...freeFormulaVariables(formula)]);
    const binders: string[] = [];
    const premises: Formula[] = [];
    let inner = base;
    let walk = formula;
    while (walk.tag === "forall" || walk.tag === "imp") {
      if (walk.tag === "forall") {
        let fresh = walk.variable;
        while (taken.has(fresh)) fresh += "'";
        taken.add(fresh);
        binders.push(fresh);
        inner = at(inner, v(fresh));
        walk = substituteFormula(walk.body, walk.variable, v(fresh));
      } else {
        premises.push(walk.left);
        inner = impElim(inner, assume(walk.left));
        walk = walk.right;
      }
    }
    let proofOut = inner;
    for (const premise of [...premises].reverse()) proofOut = impIntro(premise, proofOut);
    for (const variable of [...binders].reverse()) proofOut = forallIntro(variable, proofOut);
    try {
      return { proof: proofOut, formula: kernel.checkProof(proofOut, current.assumptions) };
    } catch { return undefined; }
  };
  const throughDefinition = (fact: LocalProof, pastTyping = true): Proof | undefined => {
    if (fact.formula.tag !== "pred") return undefined;
    try {
      const rule = resolveProof(kernel, fact.formula.pred, line, scope);
      let unfolded = unfoldFormula(kernel, rule, fact, current.assumptions, line);
      const generatedGuards = predicateSoftGuardCount(fact.formula.pred, kernel, scope);
      for (let index = 0; index < generatedGuards && unfolded.formula.tag === "and"; index += 1) {
        unfolded = { formula: unfolded.formula.right, proof: andElimRight(unfolded.proof) };
      }
      // A definition that is typing facts and then a statement, as
      // f : A ↪ B is f : A → B and its injectivity, applies through the
      // statement: hf with hx, hy, same.
      while (pastTyping && unfolded.formula.tag === "and" && unfolded.formula.left.tag === "pred" &&
          (unfolded.formula.right.tag === "forall" || unfolded.formula.right.tag === "imp" || unfolded.formula.right.tag === "and")) {
        unfolded = { formula: unfolded.formula.right, proof: andElimRight(unfolded.proof) };
      }
      if (unfolded.formula.tag === "forall" || unfolded.formula.tag === "imp") return unfolded.proof;
    } catch {
      // Not a transparent predicate: the fact is applied through its iff
      // law when one is stated, and as it stands otherwise.
    }
    return throughIffLaw(fact);
  };
  // A fact whose definition is not universal, Disjoint(X, Y) defined as
  // X ∩ Y = ∅, applies to arguments through the law <Predicate>.iff the
  // library states for it, when that law's right side is a ∀ or an
  // implication: the right side of Disjoint.iff takes v, v ∈ X, v ∈ Y to
  // ⊥. Used only when the direct application has no argument to take.
  const throughIffLaw = (fact: LocalProof): Proof | undefined => {
    if (fact.formula.tag !== "pred") return undefined;
    let law: Proof;
    try { law = resolveProof(kernel, `${shortName(fact.formula.pred)}.iff`, line, scope); } catch { return undefined; }
    let statement: Formula;
    try { statement = kernel.checkProof(law, current.assumptions); } catch { return undefined; }
    const bound: string[] = [];
    while (statement.tag === "forall") { bound.push(statement.variable); statement = statement.body; }
    if (statement.tag !== "iff" || (statement.right.tag !== "forall" && statement.right.tag !== "imp")) return undefined;
    const substitution = new Map<string, Term>();
    if (!matchFormula(statement.left, fact.formula, new Set(bound), substitution) ||
        bound.some(variable => !substitution.has(variable))) return undefined;
    return impElim(iffElimLeft(at(law, ...bound.map(variable => substitution.get(variable)!))), fact.proof);
  };
  if (localReference && localReference.formula.tag === "pred" && (atMatch[2] || supplied.length > 0)) {
    proof = throughDefinition(localReference) ?? proof;
  }
  const resolvedName = localReference ? undefined
    : proof.rule === "theorem" ? proof.name
    : resolutionCandidates(baseName, scope).find(candidate => surfaceEnvironments.get(kernel)?.signatures.has(candidate));
  const signature = resolvedName ? surfaceEnvironments.get(kernel)?.signatures.get(resolvedName) : undefined;
  const parameters = signature?.parameters ?? [];
  const guardCount = parameters.filter(isGuardBinder).length;
  // Only source declarations distinguish requirements from an implication in
  // the conclusion. This is untrusted elaboration metadata, never proof evidence.
  let remainingPremises = signature?.kind === "theorem" && signature.requirementCount !== undefined
    ? guardCount + signature.requirementCount : undefined;
  let remainingBinders = parameters.length;
  const consumedPremise = (): void => {
    if (remainingPremises !== undefined && remainingPremises > 0) remainingPremises -= 1;
  };
  let generatedGuardCount = 0;
  let inferredApplyGuards = false;
  let inferGuardsWithoutWith = false;
  // Whether a binder was instantiated at a term mentioning a numeral, so
  // the statement may hold closed arithmetic on literals to fold.
  let literalArguments = false;
  // The premises discharged from the context on the way: a named entry
  // that proves one of them is redundant evidence, accepted and skipped.
  const discharged: Formula[] = [];
  // `at F, _, _` leaves the parameters the facts fix as holes: the written
  // terms seed the inference below by position, as named implicit
  // arguments do, and the holes are found from the premises.
  const atTerms = atMatch[2] ? splitTopLevel(atMatch[2], ",").map(item => item.trim()) : [];
  const holes = atTerms.some(item => item === "_");
  if (holes && (!resolvedName || atTerms.length !== parameters.length)) {
    throw new SurfaceError(line, `${baseName}: an at list with _ holes names every parameter in order${resolvedName ? `; ${baseName} has ${parameters.length}` : ""}`);
  }
  const starIndex = supplied.indexOf("*");
  const namedPrefix = starIndex >= 0 ? supplied.slice(0, starIndex) : supplied;
  // Premise evidence is a local fact, a closed theorem, or the assumption
  // wildcard (null). Entries that are none of these are positional terms or
  // nested proofs and keep their explicit meaning, so inference needs every
  // entry to be evidence.
  const evidenceFormula = (name: string): Formula | null | undefined => {
    // The wildcard and an anonymous constructor are evidence whose formula
    // is the premise it will be checked against.
    if (name === "assumption" || name === "rfl" || /^⟨.*⟩$/su.test(name)) return null;
    // A parenthesized entry is evidence unless it reads as a term, such as an
    // ordered pair; its statement is found by checking the inner expression.
    if (/^\(.*\)(?:\.(?:left|right|forward|backward))*$/su.test(name)) {
      try { parseTerm(name, kernel, variables, line, scope); return undefined; } catch { /* not a term */ }
      try {
        return kernel.checkProof(parseProofExpression(kernel, name, current, variables, line, scope, expressionContext.localProofs !== undefined ? { localProofs: expressionContext.localProofs } : {}), current.assumptions);
      } catch { return null; }
    }
    const local = resolveLocalProof(current.locals, name, line, { kernel, scope, assumptions: current.assumptions });
    if (local) return local.formula;
    if (!/^[\p{L}_][\p{L}\p{M}\p{N}_.']*$/u.test(name) || variables.has(name) ||
        resolveLocalProof(current.locals, name.split(".")[0]!, line, { kernel, scope, assumptions: current.assumptions })) return undefined;
    // A name that also denotes a term, such as a constant, stays a term.
    try { parseTerm(name, kernel, variables, line, scope); return undefined; } catch { /* not a term */ }
    try {
      // A theorem stated by a ∀ is evidence too: its binders are
      // instantiated against the requirement it fills.
      return kernel.checkProof(resolveProof(kernel, name, line, scope), current.assumptions);
    } catch { return undefined; }
  };
  const namedEvidence = namedPrefix.map(evidenceFormula);
  const allLocal = namedEvidence.every(item => item !== undefined);
  const trailingEvidence = starIndex >= 0 ? supplied.slice(starIndex + 1).filter(name => evidenceFormula(name) !== undefined).length : 0;
  // A proof without source metadata (an axiom, a definition property, a
  // local fact) infers over its leading quantifiers with no declared
  // requirements; named premises then match implications in its body.
  // A theorem whose binders all sit inside its statement, such as the
  // bootstrap `pair.membership`, is inferred over like a metadata-free proof.
  const metadataFree = signature?.kind !== "theorem" || signature.requirementCount === undefined ||
    (parameters.length === 0 && signature.requirementCount === 0);
  // A partial at list followed by facts, `thm at K, J with first, second`,
  // fixes the leading parameters by position and leaves the rest to the
  // facts and the goal, as holes would: the section variables of a section
  // theorem are written and its binders are inferred.
  // The written terms are read by position when the inference fails.
  const partialAt = !holes && atTerms.length > 0 && resolvedName !== undefined && !metadataFree &&
    atTerms.length < parameters.length && allLocal && !referenceMatch[2]?.trim() &&
    (namedPrefix.length > 0 || starIndex >= 0) && expressionContext.partialAt !== "positional";
  if (partialAt && expressionContext.partialAt === undefined) {
    try {
      return parseProofExpression(kernel, text, current, variables, line, scope, { ...expressionContext, rewriteInstance, partialAt: "inferred" });
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      try {
        return parseProofExpression(kernel, text, current, variables, line, scope, { ...expressionContext, rewriteInstance, partialAt: "positional" });
      } catch {
        try {
          return parseProofExpression(kernel, text, current, variables, line, scope, { ...expressionContext, rewriteInstance, partialAt: "trailing" });
        } catch { throw error; }
      }
    }
  }
  const atList = holes || partialAt ? undefined : atMatch[2];
  if (atList) {
    const terms = splitTopLevel(atList, ",").map(term => parseTerm(term, kernel, variables, line, scope));
    const overrides: ImplicitOverride[] = referenceMatch[2]?.trim()
      ? splitTopLevel(referenceMatch[2]!, ",").map(item => {
          const assignment = findTopLevel(item, ":=");
          if (assignment < 0) return { value: parseTerm(item, kernel, variables, line, scope) };
          const name = item.slice(0, assignment).trim();
          if (!SIMPLE_IDENTIFIER.test(name)) throw new SurfaceError(line, `malformed implicit argument name ${name}`);
          return { name, value: parseTerm(item.slice(assignment + 2), kernel, variables, line, scope) };
        }) : [];
    const arguments_ = resolvedName
      ? elaborateApplicationArguments(kernel, resolvedName, terms, overrides, variables, scope, line)
      : terms;
    // Terms fill the binders in order; a carrier guard standing between two
    // binders is discharged on the way, as one after the last is. The
    // statement is walked alongside, so no proof is checked per term.
    const guardEvidence = (wanted: Formula): Proof | undefined => {
      const local = [...current.locals.values()].find(item => formulaEquals(item.formula, wanted));
      if (local) return local.proof;
      if (current.assumptions.some(item => formulaEquals(item, wanted))) return assume(wanted);
      if (wanted.tag !== "pred" || wanted.args.length === 0) return undefined;
      return proveRefinement(kernel, wanted.args.at(-1)!, wanted.pred, wanted.args.slice(0, -1),
        current.assumptions, [...current.locals.values()].map(item => item.proof), visibility);
    };
    let shape: Formula | undefined = kernel.checkProof(proof, current.assumptions);
    for (const term of arguments_) {
      if (mentionsLiteral(term)) literalArguments = true;
      if (shape?.tag === "imp" && shape.left.tag === "pred" && shape.left.args.length > 0 &&
          routineGuardPredicate(kernel, shape.left.pred)) {
        const guard = guardEvidence(shape.left);
        if (guard) { proof = impElim(proof, guard); consumedPremise(); discharged.push(shape.left); shape = shape.right; }
      }
      proof = at(proof, term);
      shape = shape?.tag === "forall" ? substituteFormula(shape.body, shape.variable, term) : undefined;
    }
    remainingBinders = Math.max(0, parameters.length - arguments_.length);
    generatedGuardCount = remainingBinders === 0 ? guardCount : 0;
    inferGuardsWithoutWith = parameters.some(item => item.implicit);
  }
  // Named implicit arguments without an at list seed the inference below
  // with those bindings; positional implicit arguments still need at.
  const implicitSeed = new Map<string, Term>();
  if (!atList && referenceMatch[2]?.trim()) {
    for (const item of splitTopLevel(referenceMatch[2]!, ",")) {
      const assignment = findTopLevel(item, ":=");
      if (assignment < 0) throw new SurfaceError(line, `implicit proof arguments require an explicit \`at\` argument list`);
      const name = item.slice(0, assignment).trim();
      if (!SIMPLE_IDENTIFIER.test(name)) throw new SurfaceError(line, `malformed implicit argument name ${name}`);
      implicitSeed.set(name, parseTerm(item.slice(assignment + 2), kernel, variables, line, scope));
    }
  }
  for (const [name, value] of rewriteInstance ?? []) implicitSeed.set(name, value);
  const atOffset = partialAt && expressionContext.partialAt === "trailing" ? parameters.length - atTerms.length : 0;
  if (holes || partialAt) atTerms.forEach((item, index) => {
    if (item !== "_") implicitSeed.set(parameters[index + atOffset]!.name, parseTerm(item, kernel, variables, line, scope));
  });

  // Goal-directed inference. Without an `at` list, every parameter is found
  // by matching the conclusion against the goal, the named premises against
  // the requirements, and finally the remaining requirements against local
  // facts with a bounded, syntactic, unique-match search. Bare `exact thm`
  // then discharges the requirements from local facts as `with *` does.
  let autoDischarge = false;
  let reorderedPremises: string[] | undefined;
  /** The class predicates the visible instances supply, prepared on first use. */
  let classPredicateSet: ReadonlySet<string> | undefined;
  const classPredicates = (): ReadonlySet<string> =>
    classPredicateSet ??= instancePredicates(kernel, visibleInstanceNames(kernel, scope));
  // A bare `with *` on a source theorem also infers: its requirements are
  // matched against local facts, and unique matches fix the parameters.
  if (!atList && allLocal &&
      (metadataFree ? kernel.checkProof(proof, current.assumptions).tag === "forall" : remainingBinders > 0) &&
      (expressionContext.expectedConclusion || namedPrefix.length > 0 || implicitSeed.size > 0 ||
        (starIndex >= 0 && !metadataFree))) {
    const goal = expressionContext.expectedConclusion;
    const statement = kernel.checkProof(proof, current.assumptions);
    if (!(goal && namedPrefix.length === 0 && formulaEquals(statement, goal))) {
      const inferenceMode = expressionContext.applicationGoal && supplied.length === 0 ? "apply" : "application";
      let pattern = statement;
      let prenexed = false;
      const names = new Set<string>();
      // A local fact with nested binders, ∀ x ∈ A, ∀ y ∈ A, f(x) = f(y) → x = y,
      // takes its named premises across all of them, as the binders of a
      // theorem are: hf with hx, hy, same. The nested binders join the
      // parameters and their premises the requirements.
      if (metadataFree) {
        const prenex = prenexLocalFact(proof, statement, namedPrefix.length,
          namedEvidence.filter((item): item is Formula => item !== null && item !== undefined));
        if (prenex) { proof = prenex.proof; pattern = prenex.formula; prenexed = true; }
        while (pattern.tag === "forall") { names.add(pattern.variable); pattern = pattern.body; }
      } else {
        for (let i = 0; i < parameters.length; i++) {
          if (pattern.tag !== "forall") throw new SurfaceError(line, "theorem parameter metadata does not match its checked statement");
          names.add(pattern.variable);
          pattern = pattern.body;
        }
      }
      const requirements: Formula[] = [];
      const declaredRequirements = metadataFree ? 0 : guardCount + signature!.requirementCount!;
      for (let i = 0; i < declaredRequirements; i++) {
        if (pattern.tag !== "imp") throw new SurfaceError(line, "theorem requirement metadata does not match its checked statement");
        requirements.push(pattern.left);
        pattern = pattern.right;
      }
      if (direction) {
        // The equivalence may sit beneath further implications, which stay
        // open requirements. Infer from the selected conclusion and its
        // antecedent, but leave proof construction to projectDirection and
        // consume below.
        while (pattern.tag === "imp") { requirements.push(pattern.left); pattern = pattern.right; }
        if (pattern.tag !== "iff") throw new SurfaceError(line, `${baseName} is not an equivalence`);
        requirements.push(direction === "forward" ? pattern.left : pattern.right);
        pattern = direction === "forward" ? pattern.right : pattern.left;
      }
      let inferred = new Map<string, Term>();
      for (const [name, value] of implicitSeed) {
        if (!names.has(name)) throw new SurfaceError(line, `${baseName} has no parameter ${name}`);
        inferred.set(name, value);
      }
      // Evidence entries beyond the declared requirements consume implications
      // inside the conclusion, so the goal may sit beneath some of them; a
      // bare apply leaves any such implication as a subgoal.
      const extra: Formula[] = [];
      // A local fact whose nested binders were brought forward offers all
      // its premises to the named entries.
      // So does a local fact whose named entry fits none of the premises
      // it would otherwise reach but fits a later one: close with far, for
      // close : ∀ n ∈ ℕ, N ≤ n → n ∈ P and far : N ≤ m.
      const leadingPremises: Formula[] = [];
      for (let probe = pattern; probe.tag === "imp"; probe = probe.right) leadingPremises.push(probe.left);
      const reachesLater = metadataFree && namedEvidence.some(item => item !== null && item !== undefined &&
        !leadingPremises.slice(0, namedPrefix.length).some(premise => matchFormula(premise, item, names, new Map())) &&
        leadingPremises.slice(namedPrefix.length).some(premise => matchFormula(premise, item, names, new Map())));
      // A (by …) entry has no statement until its premise is known; with
      // the goal fixing the parameters, every premise is on offer to it.
      const scriptedEntry = metadataFree && expressionContext.expectedConclusion !== undefined &&
        namedPrefix.some(item => /^\(?\s*by\s/u.test(item));
      const allowance = prenexed || reachesLater || scriptedEntry || (expressionContext.applicationGoal && supplied.length === 0)
        ? Infinity : namedPrefix.length + trailingEvidence;
      if (goal) {
        let conclusion = pattern;
        let matched = false;
        // The goal meets the conclusion structurally, or through one layer
        // of a predicate definition on either side: `relates(w, x, y)` for
        // `(x, y) ∈ w`, `t ∈ ℕ` for `Nat(t)`, and `Even(cardinality(X))`
        // for `EvenSet(X)` beneath the connectives. The evidence check
        // bridges the two once the parameters are known.
        const openedGoal = openedAtoms(kernel, scope, line, goal, current.assumptions);
        const matchGoal = (candidateConclusion: Formula): Map<string, Term> | undefined => {
          const openedConclusion = openedAtoms(kernel, scope, line, candidateConclusion, current.assumptions);
          const pairs: readonly (readonly [Formula | undefined, Formula | undefined])[] = [
            [candidateConclusion, goal], [candidateConclusion, openedGoal],
            [openedConclusion, goal], [openedConclusion, openedGoal]];
          for (const [matchPattern, actual] of pairs) {
            if (!matchPattern || !actual) continue;
            const candidate = new Map(inferred);
            if (matchNamedPremise(matchPattern, actual, names, candidate, undefined, expressionContext.flexibleVariables)) return candidate;
          }
          return undefined;
        };
        for (let stripped = 0; ; stripped++) {
          const candidate = matchGoal(conclusion);
          if (candidate) {
            for (const [name, value] of candidate) inferred.set(name, value);
            matched = true;
            break;
          }
          if (stripped >= allowance || conclusion.tag !== "imp") break;
          extra.push(conclusion.left);
          conclusion = conclusion.right;
        }
        if (!matched) {
          if (namedPrefix.length === 0) throw new SurfaceError(line, `${baseName}: conclusion does not match the goal for ${inferenceMode}; supply an explicit at list`);
          // Named premises can still fix every parameter; the conclusion
          // then meets the goal through a definition when the fact closes.
          extra.length = 0;
          let fallback = pattern;
          for (let stripped = 0; stripped < allowance && fallback.tag === "imp"; stripped++) {
            extra.push(fallback.left);
            fallback = fallback.right;
          }
        }
      } else {
        // Without a goal, evidence entries still match the leading
        // implications of the statement, as for a bootstrap theorem whose
        // requirements carry no source metadata.
        let conclusion = pattern;
        for (let stripped = 0; stripped < allowance && conclusion.tag === "imp"; stripped++) {
          extra.push(conclusion.left);
          conclusion = conclusion.right;
        }
      }
      const targets = [...requirements, ...extra];
      // The bindings the goal and the seeds fix, from which each attempt
      // at placing the named entries starts.
      const seeded = new Map(inferred);
      let claimed = new Map<number, string>();
      // A requirement meets a fact structurally, or through one layer of a
      // predicate definition on either side: `relates(w, x, y)` fills the
      // requirement `(x, y) ∈ w`, and conversely, as the evidence check
      // bridges them once the parameters are known.
      const openedOnce = (formula: Formula): Formula | undefined => formula.tag === "pred"
        ? unfoldPredicateGoal(kernel, scope, line, formula, current.assumptions, current.locals)?.formula ??
          defaultEquivalenceStep(kernel, scope, formula, current.assumptions)?.formula
        : undefined;
      // A fact matches a requirement structurally, or, when `bridge` is set,
      // with one of the two opened by a definition layer (`relates(w, x, y)`
      // for `(x, y) ∈ w`). Bridging is a fallback: a fact that fits some
      // requirement as written is never opened, so a membership `x ∈ ℕ`
      // meets `x ∈ A` rather than a typing guard `Nat(n)`.
      const matchPremise = (target: Formula, statement: Formula, bindings: Map<string, Term>, bridge = true): boolean => {
        const attempt = (pattern: Formula, actual: Formula): boolean => {
          const candidate = new Map(bindings);
          if (!matchNamedPremise(pattern, actual, names, candidate)) return false;
          for (const [parameter, value] of candidate) bindings.set(parameter, value);
          return true;
        };
        if (attempt(target, statement)) return true;
        // A statement by a ∀, a theorem named as an entry, is instantiated
        // against the requirement, as a nested application would be: its
        // leading binders are fixed by matching the body against the
        // requirement with the parameters inferred so far substituted and
        // the open ones left free; a binder the requirement leaves open
        // does not fix it.
        if (statement.tag === "forall") {
          const instantiated = instantiateAgainst(statement, target, bindings);
          if (instantiated) return matchPremise(target, instantiated, bindings, bridge);
        }
        if (!bridge) return false;
        const openedStatement = openedOnce(statement);
        if (openedStatement && attempt(target, openedStatement)) return true;
        const openedTarget = openedOnce(target);
        if (openedTarget !== undefined && attempt(openedTarget, statement)) return true;
        // An entry read through the fields of structures and the registered
        // unfold laws, h : (g ∘ f)(x) = (g ∘ f)(y) for g(a) = g(b); the
        // evidence is bridged the same way when the application is built.
        const read = readThrough(statement);
        return read !== undefined && attempt(target, read);
      };
      function readThrough(formula: Formula): Formula | undefined {
        const rulesFor = fieldReadingRules(kernel);
        if (!rulesFor || !rulesFor([formula]).length) return undefined;
        try {
          const read = readFieldsInFact(kernel, { formula, proof: assume(formula) }, [...current.assumptions, formula], rulesFor,
            [...current.locals.values()].map(item => item.proof));
          return formulaEquals(read.formula, formula) ? undefined : read.formula;
        } catch { return undefined; }
      }
      function instantiateAgainst(statement: Formula, target: Formula, bindings: ReadonlyMap<string, Term>): Formula | undefined {
        const open = new Set([...names].filter(parameter => !bindings.has(parameter)));
        const expected = substituteManySurface(target, bindings);
        // The theorem's own binders are renamed apart from every name in
        // scope before its body is matched and instantiated, so a theorem
        // stated over A and B meets a requirement about the user's A, B,
        // and C without its A standing for their B.
        const forbidden = new Set([...variables, ...names, ...freeFormulaVariables(expected), ...freeFormulaVariables(statement)]);
        const binders = new Set<string>();
        let body: Formula = statement;
        while (body.tag === "forall") {
          const fresh = freshSurfaceVariable(body.variable, forbidden);
          forbidden.add(fresh);
          binders.add(fresh);
          body = substituteFormula(body.body, body.variable, v(fresh));
          const candidate = new Map<string, Term>();
          if (!matchNamedPremise(body, expected, binders, candidate, undefined, open)) continue;
          if (candidate.size !== binders.size) continue;
          if ([...candidate.values()].some(value => [...freeTermVariables(value)].some(name => open.has(name)))) continue;
          return substituteManySurface(body, candidate);
        }
        return undefined;
      }
      // A bare `rfl` entry is the equation requirement whose sides it makes
      // equal: the side still open is fixed by the other, so `thm with
      // finite, rfl` reads the requirement `cardinality(F) = n` as `n :=
      // cardinality(F)`. A side mentioning an open parameter fixes nothing.
      const matchReflexive = (target: Formula, bindings: ReadonlyMap<string, Term>): Map<string, Term> | undefined => {
        if (target.tag !== "eq") return undefined;
        const left = substituteNamedTerm(target.left, bindings);
        const right = substituteNamedTerm(target.right, bindings);
        const closed = (term: Term): boolean => [...freeTermVariables(term)].every(name => !names.has(name) || bindings.has(name));
        for (const [side, other] of [[right, left], [left, right]] as const) {
          if (!closed(other)) continue;
          const candidate = new Map(bindings);
          if (matchNamedPremise(eq(side, side), eq(other, other), names, candidate)) return candidate;
        }
        return undefined;
      };
      const components: ConstructorComponents = {
        formula: evidenceFormula,
        term: text => {
          try { return parseTerm(text, kernel, variables, line, scope); }
          catch { return undefined; }
        },
        match: matchPremise,
      };
      // A nested application whose own parameters need its expected
      // proposition, `(difference.subset_of_subset with bound)`, is
      // elaborated after the named entries have fixed what they can, against
      // the requirement it fills; its statement then fixes the rest.
      // The named entries are placed on the requirements, and the open
      // parameters are then searched for in the context. An entry that
      // fits several requirements takes the first; when the inference then
      // fails, the other choices are tried in turn, latest decision first,
      // so `thm with member` reads `member : m ∈ monomials(I)` as the
      // requirement about m once reading it as the guard `i ∈ I` leaves m
      // unfixed. Every attempt draws on the one match limit.
      let attempts = 0;
      let optionCounts: number[] = [];
      let ruleInstances: Map<string, Term>[] | undefined;
      let absentSide: RuleSide | undefined;
      const matchLimit = (): void => {
        if (++attempts > 2048)
          throw codedError(line, "match-limit", `${baseName}: ${inferenceMode} parameter inference reached its 2048-match limit; supply an explicit at list`);
      };
      /** The open requirements a fact fits, structurally first and through a definition layer otherwise. */
      const requirementOptions = (formula: Formula): [number, Map<string, Term>][] => {
        for (const bridge of [false, true]) {
          const options: [number, Map<string, Term>][] = [];
          for (let i = 0; i < targets.length; i++) {
            if (claimed.has(i)) continue;
            matchLimit();
            const candidate = new Map(inferred);
            if (matchPremise(targets[i]!, formula, candidate, bridge)) options.push([i, candidate]);
          }
          if (options.length) return options;
        }
        return [];
      };
      /** One reading of the entries, by the given decisions: the parameters it leaves open. */
      const infer = (decisions: readonly number[]): string[] => {
        inferred = new Map(seeded);
        claimed = new Map();
        optionCounts = [];
        ruleInstances = undefined;
        absentSide = undefined;
        const deferred: number[] = [];
        for (let position = 0; position < namedPrefix.length; position += 1) {
          const name = namedPrefix[position]!;
          const formula = namedEvidence[position];
          if (formula === null && /^\(.*\)(?:\.(?:left|right|forward|backward))*$/su.test(name)) { deferred.push(position); continue; }
          // The components of an anonymous constructor are local facts whose
          // statements fix the parameters as named entries do, so an
          // unannotated `have h := thm.backward with ⟨a, b⟩` infers from a
          // and b rather than from a stray context fact of the right shape.
          // A constructor that fits no open requirement stays positional.
          if (formula === null && /^⟨.*⟩$/su.test(name)) {
            for (let i = 0; i < targets.length; i++) {
              if (claimed.has(i)) continue;
              const candidate = new Map(inferred);
              const matched = matchConstructorPremise(
                targets[i]!, name, names, candidate, components);
              if (!matched) continue;
              for (const [parameter, value] of candidate) inferred.set(parameter, value);
              claimed.set(i, name);
              break;
            }
            continue;
          }
          if (formula === null && name === "rfl") {
            for (let i = 0; i < targets.length; i++) {
              if (claimed.has(i)) continue;
              const candidate = matchReflexive(targets[i]!, inferred);
              if (!candidate) continue;
              for (const [parameter, value] of candidate) inferred.set(parameter, value);
              claimed.set(i, name);
              break;
            }
            continue;
          }
          if (formula === null || formula === undefined) continue;
          let found = false;
          // The entry claims the one open requirement it fits; when it fits
          // several, the one whose bindings are the identity is preferred,
          // and otherwise the choice waits for the entries that fix more.
          const options = requirementOptions(formula);
          if (options.length > 0) {
            const choice = options.length > 1 ? decisions[optionCounts.length] ?? 0 : 0;
            if (options.length > 1) optionCounts.push(options.length);
            const [index, candidate] = options[choice]!;
            for (const [parameter, value] of candidate) inferred.set(parameter, value);
            claimed.set(index, name);
            found = true;
          }
          // Entries listed in order may be the conjuncts of one requirement,
          // `with inSpace, notInjective` for `x ∈ A ∧ x ∉ B`: they are
          // combined into the constructor ⟨inSpace, notInjective⟩.
          for (let i = 0; i < targets.length && !found; i++) {
            if (claimed.has(i) || targets[i]!.tag !== "and") continue;
            const parts = conjunctionParts(targets[i]!);
            if (position + parts.length > namedPrefix.length) continue;
            const candidate = new Map(inferred);
            const matched = parts.every((part, offset) => {
              const evidence = namedEvidence[position + offset];
              return evidence !== null && evidence !== undefined && matchPremise(part, evidence, candidate);
            });
            if (!matched) continue;
            for (const [parameter, value] of candidate) inferred.set(parameter, value);
            claimed.set(i, `⟨${namedPrefix.slice(position, position + parts.length).join(", ")}⟩`);
            position += parts.length - 1;
            found = true;
          }
          // A statement by a ∀ that fits no requirement yet waits, as a
          // nested application does, for the entries that fix the parameters
          // its requirement mentions: `thm with union2.subset_left, joined`
          // reads `joined` first whatever the order of the list. So does a
          // parenthesized application whose statement, read without an
          // expected proposition, fits none: it is read again against the
          // requirement it fills.
          if (!found && (formula.tag === "forall" || /^\(.*\)(?:\.(?:left|right|forward|backward))*$/su.test(name))) {
            deferred.push(position);
            continue;
          }
          if (!found) throw noRequirement(name, formula);
        }
        function noRequirement(name: string, formula: Formula): SurfaceError {
          const expected = targets.findIndex((_, index) => !claimed.has(index));
          const wanted = expected < 0
            ? "every requirement is already matched by an earlier premise"
            : `requirement ${expected + 1} is ${formatFormula(targets[expected]!)}`;
          return new SurfaceError(line,
            `${baseName}: named premise ${name} (${formatFormula(formula)}) matches no requirement; ${wanted}; supply an explicit at list if needed`);
        }
        // The deferred entries are read against the open requirements with
        // the parameters inferred so far substituted, each success fixing
        // parameters for the others, until no entry can be placed. A bare
        // theorem name is read as an application with no explicit premises:
        // its requirements are discharged from the context, and its
        // conclusion, instantiated against the requirement, fixes the rest.
        for (let changed = true; changed && deferred.length;) {
          changed = false;
          for (const position of [...deferred]) {
            const name = namedPrefix[position]!;
            const open = new Set([...names].filter(parameter => !inferred.has(parameter)));
            for (let i = 0; i < targets.length; i++) {
              if (claimed.has(i)) continue;
              let statement: Formula;
              try {
                const expected = substituteManySurface(targets[i]!, inferred);
                const nested = parseProofExpression(kernel, name, current, variables, line, scope,
                  { ...expressionContext, expectedConclusion: expected, flexibleVariables: open, applicationGoal: false });
                statement = kernel.checkProof(nested, current.assumptions);
              } catch { continue; }
              const candidate = new Map(inferred);
              if (!matchPremise(targets[i]!, statement, candidate)) continue;
              for (const [parameter, value] of candidate) inferred.set(parameter, value);
              claimed.set(i, name);
              deferred.splice(deferred.indexOf(position), 1);
              changed = true;
              break;
            }
          }
        }
        for (const position of deferred) {
          const formula = namedEvidence[position];
          if (formula) throw noRequirement(namedPrefix[position]!, formula);
        }
        // Named premises are consumed where they matched, whatever their order
        // in the list; unnamed positions before the last named one come from
        // local evidence. A wildcard entry keeps the list positional.
        if (claimed.size > 0 && !namedEvidence.includes(null)) {
          const last = Math.max(...claimed.keys());
          reorderedPremises = [];
          for (let i = 0; i <= last; i++) reorderedPremises.push(claimed.get(i) ?? "assumption");
          if (starIndex >= 0) reorderedPremises.push("*", ...supplied.slice(starIndex + 1));
        }
        // `rw thm with facts`: the parameters the premises leave open are
        // fixed by the instance of the rule's rewritten side that occurs in
        // the goal or the fact being rewritten, when there is exactly one.
        const fixFromRewriteTarget = (): void => {
          const target = expressionContext.rewriteTarget;
          if (!target || inferred.size >= names.size) return;
          let rule = pattern;
          for (let stripped = 0; stripped < extra.length && rule.tag === "imp"; stripped++) rule = rule.right;
          const side: RuleSide | undefined = rule.tag === "eq" ? { term: target.reverse ? rule.right : rule.left }
            : rule.tag === "iff" ? { formula: target.reverse ? rule.right : rule.left } : undefined;
          if (!side) return;
          const instances = ruleSideInstances(side, target.formula, names, inferred);
          absentSide = instances.length === 0 ? side : undefined;
          if (instances.length === 1) {
            for (const [name, value] of instances[0]!) inferred.set(name, value);
            ruleInstances = undefined;
          } else ruleInstances = instances;
        };
        fixFromRewriteTarget();
        if (inferred.size < names.size) {
          const key = (formula: Formula): string => formula.tag === "pred" ? `pred:${formula.pred}` : formula.tag;
          const indexed = new Map<string, Formula[]>();
          const openedFacts = openedGuardFacts(kernel, current.assumptions, current.locals.values(), visibility).map(item => item.formula);
          for (const fact of [...current.assumptions, ...[...current.locals.values()].map(item => item.formula), ...openedFacts]) {
            const bucket = indexed.get(key(fact));
            if (bucket) bucket.push(fact); else indexed.set(key(fact), [fact]);
          }
          let changed = true;
          while (changed && inferred.size < names.size) {
            changed = false;
            /** The distinct bindings the facts of a requirement's shape give it. */
            const factMatches = (requirement: Formula): Map<string, Term>[] => {
              const distinct: Map<string, Term>[] = [];
              for (const fact of indexed.get(key(requirement)) ?? []) {
                matchLimit();
                const candidate = new Map(inferred);
                if (!matchNamedPremise(requirement, fact, names, candidate)) continue;
                if (!distinct.some(item => item.size === candidate.size && [...candidate].every(([name, value]) =>
                  item.has(name) && termEquals(value, item.get(name)!)))) distinct.push(candidate);
              }
              return distinct;
            };
            const openRequirements = targets.filter(requirement =>
              [...freeFormulaVariables(requirement)].some(name => names.has(name) && !inferred.has(name)));
            // A requirement the instance search can discharge once its
            // parameters are known, a section hypothesis CommRing(S) with
            // an instance for CommRing in scope, fixes S from a lone local
            // fact of its shape only after every other requirement has
            // had its turn: the hypothesis f : R →+* S fixes S from the
            // homomorphism, and CommRing(S) is then found by the instance.
            const suppliedByInstance = (requirement: Formula): boolean =>
              requirement.tag === "pred" && classPredicates().has(requirement.pred);
            for (const deferred of [false, true]) {
              if (deferred && changed) break;
              for (const requirement of openRequirements) {
                if (suppliedByInstance(requirement) !== deferred) continue;
                const distinct = factMatches(requirement);
                if (distinct.length === 1 && distinct[0]!.size > inferred.size) {
                  for (const [name, value] of distinct[0]!) inferred.set(name, value);
                  changed = true;
                }
              }
            }
            // A guard such as (g ∘ f : a ⟶ b) with an open endpoint and no
            // local fact of its shape is completed by the certified rules: the
            // guards of the factors determine the endpoints of the composite.
            if (!changed && inferred.size < names.size) {
              for (const requirement of targets) {
                if (requirement.tag !== "pred" || !isBindingPredicate(kernel, requirement.pred, visibility)) continue;
                const open = (term: Term): boolean => [...freeTermVariables(term)].some(name => names.has(name) && !inferred.has(name));
                if (!requirement.args.some(open)) continue;
                const request = requirement.args.map(argument => open(argument) ? undefined : substituteNamedTerm(argument, inferred));
                if (request.every(argument => argument === undefined)) continue;
                const completed = prepareRefinementProver(kernel, current.assumptions,
                  [...current.locals.values()].map(item => item.proof), visibility).complete(requirement.pred, request);
                if (!completed) continue;
                const candidate = new Map(inferred);
                if (!matchNamedPremise(requirement, pred(requirement.pred, ...completed.arguments), names, candidate)) continue;
                for (const [name, value] of candidate) inferred.set(name, value);
                changed = true;
                break;
              }
            }
          }
        }
        fixFromRewriteTarget();
        return [...names].filter(name => !inferred.has(name));
      };
      let decisions: number[] = [];
      let failure: SurfaceError | undefined;
      for (let attempt = 0; ; attempt += 1) {
        let open: string[] | undefined;
        try { open = infer(decisions); }
        catch (error) {
          if (!(error instanceof SurfaceError) || error.code === "match-limit") throw error;
          if (attempt === 0) failure = error;
        }
        if (open && open.length === 0) { failure = undefined; break; }
        // The latest decision with a choice left advances; none left, and
        // the first reading's outcome is reported.
        let latest = optionCounts.length - 1;
        while (latest >= 0 && (decisions[latest] ?? 0) + 1 >= optionCounts[latest]!) latest -= 1;
        if (latest < 0) {
          if (attempt > 0) { try { infer([]); } catch (error) { if (!failure && error instanceof SurfaceError) failure = error; } }
          break;
        }
        decisions = [...decisions.slice(0, latest), (decisions[latest] ?? 0) + 1];
      }
      if (failure) throw failure;
      const missing = [...names].filter(name => !inferred.has(name));
      if (missing.length && ruleInstances && ruleInstances.length > 1) {
        const where = expressionContext.rewriteTarget!.reverse ? "right" : "left";
        const shown = ruleInstances.map(instance => [...instance]
          .filter(([name]) => !inferred.has(name)).map(([name, value]) => `${name} := ${formatTerm(value)}`).join(", "));
        throw new RewriteInstancesError(line, `${baseName}: cannot uniquely infer parameters ${missing.join(", ")}: the rule's ${where} side matches ${ruleInstances.length} different instances, ${shown.join("; ")}; supply an explicit at list`, ruleInstances);
      }
      // Parameters that occur only in the conclusion are fixed by nothing
      // in an unannotated have: the message names them and the two forms
      // that fix them, the stated fact and an at list with holes.
      if (missing.length && !goal && missing.every(name => !targets.some(target => freeFormulaVariables(target).has(name)))) {
        const holes = [...names].map(name => inferred.has(name) ? "_" : name).join(", ");
        const several = missing.length > 1;
        throw new SurfaceError(line, `${baseName}: cannot infer parameter${several ? "s" : ""} ${missing.join(", ")}: ${several ? "they occur" : "it occurs"} only in the conclusion ${formatFormula(pattern)}, which nothing here fixes; state the fact, \`have h : … := ${text.trim()}\`, or write \`${baseName} at ${holes}${supplied.length ? ` with ${supplied.join(", ")}` : ""}\` with the parameters the premises fix left as _`);
      }
      // A rewrite whose rule side occurs nowhere in its target, as after an
      // earlier call rewrote every instance, has nothing left to rewrite.
      if (missing.length && absentSide) {
        const shown = "term" in absentSide ? formatTerm(substituteNamedTerm(absentSide.term, inferred))
          : formatFormula(substituteManySurface(absentSide.formula, inferred));
        throw codedError(line, "nothing-left", `${baseName}: nothing left to rewrite: no instance of the rule's ${expressionContext.rewriteTarget!.reverse ? "right" : "left"} side ${shown} occurs in ${expressionContext.rewriteTarget!.name ?? "the goal"}`);
      }
      if (missing.length)
        throw new SurfaceError(line, `${baseName}: cannot uniquely infer parameters ${missing.join(", ")} from the goal and local premises; supply an explicit at list`);
      for (const value of inferred.values()) if ([...freeTermVariables(value)].some(name => !variables.has(name)))
        throw new SurfaceError(line, `${baseName}: inferred parameter escapes the local scope`);
      proof = at(proof, ...[...names].map(name => inferred.get(name)!));
      if ([...inferred.values()].some(mentionsLiteral)) literalArguments = true;
      remainingBinders = 0;
      generatedGuardCount = metadataFree ? 0 : guardCount;
      inferredApplyGuards = Boolean(expressionContext.applicationGoal && supplied.length === 0);
      autoDischarge = Boolean(goal && !expressionContext.applicationGoal && supplied.length === 0);
    }
  }

  const localProofs = (): Proof[] => expressionContext.localProofs ??=
    [...current.locals.values()].map(item => item.proof);
  const openedGuards = (): GuardFact[] => expressionContext.openedGuards ??=
    openedGuardFacts(kernel, current.assumptions, current.locals.values(), visibility);
  const instances = (): InstanceProver => expressionContext.instanceProver ??= prepareInstanceProver(
    kernel, visibleInstanceNames(kernel, scope), current.assumptions, localProofs(), {}, visibility);
  const inferredEvidence = (wanted: Formula): Proof | undefined => {
    const local = [...current.locals.values()].find(item => formulaEquals(item.formula, wanted));
    if (local) return local.proof;
    const assumed = current.assumptions.find(item => formulaEquals(item, wanted));
    if (assumed) return assume(assumed);
    const opened = openedGuards().find(item => formulaEquals(item.formula, wanted));
    if (opened) return opened.proof;
    // An equation between endpoints, such as the composability condition
    // dom(g) = cod(f) under the guards g : b ⟶ c and f : a ⟶ b, follows by
    // congruence closure over the opened guards and the local equalities.
    if (wanted.tag === "eq" && openedGuards().length) {
      try { return proveCongruence(kernel, wanted, current.assumptions, [...localProofs(), ...openedGuards().map(item => item.proof)]); }
      catch { return undefined; }
    }
    // ∀ k ∈ n, f(k) ∈ A for a summand f written as a lambda.
    if (wanted.tag === "forall") return proveBoundedTyping(kernel, wanted, current.assumptions, localProofs(), visibility);
    if (wanted.tag !== "pred" || wanted.args.length === 0) return undefined;
    const separated = separationInclusion(kernel, wanted, current.assumptions);
    if (separated) return separated;
    try {
      const instance = instances().prove(wanted.args.at(-1)!, wanted.pred, wanted.args.slice(0, -1));
      if (instance) return instance;
    } catch (error) {
      if (error instanceof InstanceResolutionError || error instanceof InstanceResolutionLimitError) {
        throw new SurfaceError(line, error.message);
      }
      throw error;
    }
    // The guard of an at argument is discharged as `typecheck` would
    // discharge it: by the refinement rules, and for the zero and one of a
    // ring over separate pieces by the local structure fact.
    return proveRefinement(kernel, wanted.args.at(-1)!, wanted.pred, wanted.args.slice(0, -1),
      current.assumptions, localProofs(), visibility) ??
      proveRingConstantMembership(kernel, wanted, current.assumptions, localProofs());
  };
  const explicitEvidence = (argument: string, wanted: Formula): Proof | undefined => {
    if (argument === "assumption") return inferredEvidence(wanted);
    try {
      const evidence = parseProofExpression(kernel, argument, current, variables, line, scope,
        { ...expressionContext, expectedConclusion: wanted, applicationGoal: false });
      return formulaEquals(kernel.checkProof(evidence, current.assumptions), wanted) ? evidence : undefined;
    } catch {
      return undefined;
    }
  };
  const remaining = autoDischarge ? ["*"] : reorderedPremises ?? [...supplied];
  let inferredGuards = 0;
  // Binder types are checked implications in the kernel statement,
  // but their evidence is reconstructible from Tau once the explicit terms
  // are known. Preserve a supplied proof when it matches, and
  // otherwise fill only the generated leading guards. A supplied list fills
  // every leading guard, whichever position its named guard evidence takes.
  while (generatedGuardCount > 0 && (supplied.length > 0 || inferGuardsWithoutWith || inferredApplyGuards)) {
    const formula = kernel.checkProof(proof, current.assumptions);
    if (formula.tag !== "imp") break;
    const explicit = remaining[0] && remaining[0] !== "*"
      ? explicitEvidence(remaining[0]!, formula.left) : undefined;
    const evidence = explicit ?? inferredEvidence(formula.left);
    if (!evidence) break;
    if (explicit) remaining.shift();
    else { inferredGuards += 1; discharged.push(formula.left); }
    proof = impElim(proof, evidence);
    generatedGuardCount -= 1;
    consumedPremise();
  }
  // An implicit theorem parameter is a request to reconstruct the routine
  // application boundary. Existing Cumulus proofs rely on that boundary also
  // consuming immediately available named requirements after the generated
  // soft-type guard (for example membership.successor_forward{n := k} at x).
  if (inferGuardsWithoutWith && supplied.length === 0) {
    for (;;) {
      const formula = kernel.checkProof(proof, current.assumptions);
      if (formula.tag !== "imp") break;
      const evidence = inferredEvidence(formula.left);
      if (!evidence) break;
      proof = impElim(proof, evidence);
      consumedPremise();
      discharged.push(formula.left);
    }
  }

  // A bare apply discharges the section hypotheses in scope among the
  // declared requirements of the applied theorem, as `with *` does, so a
  // section theorem applied under its own hypotheses opens only the goals
  // they leave; the first requirement that is not one, and everything
  // after it, stay open as goals.
  if (inferredApplyGuards && remainingPremises !== undefined) {
    const hypotheses = scope.sectionHypotheses?.() ?? [];
    while (remainingPremises > 0 && hypotheses.length) {
      const formula = kernel.checkProof(proof, current.assumptions);
      if (formula.tag !== "imp") break;
      const wanted = formula.left;
      if (!hypotheses.some(item => formulaEquals(item, wanted)) ||
          !current.assumptions.some(item => formulaEquals(item, wanted))) break;
      proof = impElim(proof, assume(wanted));
      consumedPremise();
      discharged.push(wanted);
    }
  }

  let pendingDirection = direction;
  const projectDirection = (): void => {
    if (!pendingDirection) return;
    const formula = kernel.checkProof(proof, current.assumptions);
    if (formula.tag !== "iff") return;
    proof = pendingDirection === "forward" ? iffElimLeft(proof) : iffElimRight(proof);
    pendingDirection = undefined;
    // Selecting an equivalence direction adds precisely its antecedent,
    // even when the selected consequent is itself an implication or negation.
    if (remainingPremises !== undefined) remainingPremises += 1;
  };
  // A named fact proving a premise already discharged from the context,
  // `with ideal, member` where the guard member proves was discharged on
  // the way, is accepted as the redundant evidence it is.
  const redundant = (argument: string): boolean => {
    if (argument === "*" || argument === "assumption" || argument === "rfl") return false;
    const statement = evidenceFormula(argument);
    if (!statement) return false;
    if (discharged.some(item => formulaEquals(item, statement))) return true;
    // A fact stated through the definition of a discharged guard, `x ∈ ℝ`
    // for the guard `Real(x)` that soft typing discharged, is that evidence too.
    const local = resolveLocalProof(current.locals, argument, line, { kernel, scope, assumptions: current.assumptions });
    if (!local) return false;
    return discharged.some(item => item.tag === "pred" && statement.tag === "pred" &&
      bridgeDefinition(kernel, scope, line, local.proof, statement, item, current.assumptions, current.locals) !== undefined);
  };
  const consume = (argument: string): void => {
    projectDirection();
    if (argument === "*") {
      let consumed = 0;
      for (;;) {
        projectDirection();
        if (remainingBinders === 0 && remainingPremises === 0) break;
        const formula = kernel.checkProof(proof, current.assumptions);
        if (formula.tag !== "imp") break;
        if (autoDischarge && expressionContext.expectedConclusion && formulaEquals(formula, expressionContext.expectedConclusion)) break;
        const evidence = inferredEvidence(formula.left);
        if (!evidence) {
          throw new SurfaceError(line, autoDischarge
            ? `${baseName} needs evidence for ${formatFormula(formula.left)}; supply it with \`with\``
            : `with * cannot find evidence for ${formatFormula(formula.left)}`);
        }
        proof = impElim(proof, evidence);
        consumedPremise();
        consumed += 1;
      }
      // A known declaration boundary also permits an already-complete application.
      if (consumed === 0 && inferredGuards === 0 && !autoDischarge &&
          !(remainingBinders === 0 && remainingPremises === 0)) {
        throw new SurfaceError(line, `${baseName} has no inferred premises for with *`);
      }
      inferredGuards = 0;
      return;
    }
    const formula = kernel.checkProof(proof, current.assumptions);
    if (formula.tag === "forall") {
      // Evidence in a binder's position instantiates the leading binders by
      // matching the first premise beneath them, so a mixed list such as
      // `transitive with hbInY, z, hzInB` needs no at list.
      const evidence = argument === "assumption" ? undefined : evidenceFormula(argument);
      if (evidence) {
        const names = new Set<string>();
        let pattern: Formula = formula;
        while (pattern.tag === "forall") { names.add(pattern.variable); pattern = pattern.body; }
        const candidate = new Map<string, Term>();
        if (pattern.tag === "imp" && matchNamedPremise(pattern.left, evidence, names, candidate) && candidate.size === names.size) {
          let instantiated: Formula = formula;
          while (instantiated.tag === "forall") {
            proof = forallElim(proof, candidate.get(instantiated.variable)!);
            instantiated = instantiated.body;
            remainingBinders = Math.max(0, remainingBinders - 1);
          }
          consume(argument);
          return;
        }
      }
      try {
        proof = forallElim(proof, parseTerm(argument, kernel, variables, line, scope));
      } catch (error) {
        if (error instanceof SurfaceError && redundant(argument)) return;
        // A fact named where a binder wants a term: say which entries of the
        // list are facts and which are terms, and where the terms belong.
        if (!(error instanceof SurfaceError) || evidenceFormula(argument) === undefined) throw error;
        const entries = supplied.filter(item => item !== "*");
        const facts = entries.filter(item => evidenceFormula(item) !== undefined);
        const terms = entries.filter(item => evidenceFormula(item) === undefined);
        const list = (items: readonly string[], kind: string): string =>
          `${items.map(item => `${item} (${entries.indexOf(item) + 1})`).join(", ")} ${items.length === 1 ? "is a" : "are"} ${kind}${items.length === 1 ? "" : "s"}`;
        throw new SurfaceError(line,
          `${argument} is a local fact, not a variable in scope, and ${baseName} takes a term for its binder ${formula.variable} here; ` +
          `in the with list ${list(facts, "fact")}${terms.length ? ` and ${list(terms, "term")}` : ""}; ` +
          `write the terms in an at list: ${baseName} at ${terms.join(", ") || "…"} with ${facts.join(", ")}`);
      }
      remainingBinders = Math.max(0, remainingBinders - 1);
      return;
    }
    if (formula.tag === "imp") {
      // A carrier guard such as Nat(n + m) is routine: when the supplied
      // entry is not evidence for it, the guard is discharged from the
      // context or by soft typing and the entry goes to the premise after it.
      const dischargeGuard = (): boolean => {
        if (formula.left.tag !== "pred" || formula.left.args.length === 0) return false;
        const guard = inferredEvidence(formula.left);
        if (!guard) return false;
        proof = impElim(proof, guard);
        consumedPremise();
        discharged.push(formula.left);
        return true;
      };
      // A bare `rfl` entry proves the reflexive equation the premise has
      // become; a routine guard standing before that premise is discharged
      // on the way.
      if (argument === "rfl") {
        const reflexive = formula.left.tag === "eq" && termEquals(formula.left.left, formula.left.right);
        if (!reflexive && dischargeGuard()) { consume(argument); return; }
        if (!reflexive || formula.left.tag !== "eq") throw new SurfaceError(line, `rfl cannot establish ${formatFormula(formula.left)}`);
        proof = impElim(proof, refl(formula.left.left));
        consumedPremise();
        return;
      }
      let evidence: Proof | undefined;
      try {
        evidence = argument === "assumption"
          ? inferredEvidence(formula.left)
          : parseProofExpression(kernel, argument, current, variables, line, scope,
            { ...expressionContext, expectedConclusion: formula.left, applicationGoal: false });
      } catch (error) {
        if (!(error instanceof SurfaceError) || argument === "assumption" || !dischargeGuard()) throw error;
        consume(argument);
        return;
      }
      if (!evidence) throw new SurfaceError(line,
        `no assumption matches ${formatFormula(formula.left)}`);
      const actual = kernel.checkProof(evidence, current.assumptions);
      if (!formulaEquals(actual, formula.left)) {
        const bridged = bridgeDefinition(kernel, scope, line, evidence, actual, formula.left, current.assumptions, current.locals);
        if (bridged) { proof = impElim(proof, bridged); consumedPremise(); return; }
        if (argument !== "assumption" && dischargeGuard()) { consume(argument); return; }
        // The entry and those that follow it may be the conjuncts of the
        // premise, supplied in order; they combine as ⟨a, b⟩ does.
        const parts = formula.left.tag === "and" ? conjunctionParts(formula.left) : [];
        const followers = remaining.slice(0, parts.length - 1);
        if (parts.length > 1 && argument !== "assumption" && followers.length === parts.length - 1 &&
            followers.every(item => item !== "*")) {
          let combined: Proof | undefined;
          try {
            combined = parseProofExpression(kernel, `⟨${[argument, ...followers].join(", ")}⟩`, current, variables, line, scope,
              { ...expressionContext, expectedConclusion: formula.left, applicationGoal: false });
            if (!formulaEquals(kernel.checkProof(combined, current.assumptions), formula.left)) combined = undefined;
          } catch { combined = undefined; }
          if (combined) {
            remaining.splice(0, followers.length);
            proof = impElim(proof, combined);
            consumedPremise();
            return;
          }
        }
        if (redundant(argument)) return;
        throw new SurfaceError(line,
          `${argument} proves ${formatFormula(actual)}, but application needs ${formatFormula(formula.left)}`);
      }
      proof = impElim(proof, evidence);
      consumedPremise();
      return;
    }
    // A derived predicate fact, such as the b ⊆ y that a transitivity
    // fact yields, takes further arguments through its definition too.
    // An entry that is already evidence for a discharged guard stays
    // redundant rather than opening a typed definition to absorb it.
    const unfolded = throughDefinition({ formula, proof }, !redundant(argument));
    if (unfolded) {
      proof = unfolded;
      remainingPremises = undefined;
      consume(argument);
      return;
    }
    if (redundant(argument)) return;
    // Name what is left over and what the application already proves: a
    // premise the context discharged may have taken the place the entry was
    // meant for.
    const given = evidenceFormula(argument);
    throw new SurfaceError(line, given
      ? `${argument}, which proves ${formatFormula(given)}, is left over: ${baseName} with the entries before it already proves ${formatFormula(formula)}, with no premise left for it`
      : `${baseName} has no remaining argument at ${argument}: with the entries before it, it already proves ${formatFormula(formula)}`);
  };

  while (remaining.length) consume(remaining.shift()!);
  // Carrier guards left after an at list or a with list are routine too:
  // they are discharged from the context or by soft typing while that
  // succeeds, so `choose.factorial at n with n` is the equation and
  // `add.commutative at a, b` needs no `with *` for its guards. A guard
  // that cannot be discharged stays, and apply leaves it as a goal.
  if ((atList || supplied.length > 0) && starIndex < 0) {
    for (;;) {
      const formula = kernel.checkProof(proof, current.assumptions);
      if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length === 0) break;
      if (!routineGuardPredicate(kernel, formula.left.pred)) break;
      const guard = inferredEvidence(formula.left);
      if (!guard) break;
      proof = impElim(proof, guard);
      consumedPremise();
    }
  }
  projectDirection();
  if (pendingDirection && expressionContext.applicationGoal && remainingBinders === 0) {
    // Project the equivalence beneath still-open requirements. The temporary
    // assumptions are discharged again, so apply receives subgoals.
    let formula = kernel.checkProof(proof, current.assumptions);
    const premises: Formula[] = [];
    while (formula.tag === "imp") {
      premises.push(formula.left);
      formula = formula.right;
    }
    if (formula.tag === "iff") {
      for (const premise of premises) proof = impElim(proof, assume(premise));
      proof = pendingDirection === "forward" ? iffElimLeft(proof) : iffElimRight(proof);
      for (let i = premises.length - 1; i >= 0; i--) proof = impIntro(premises[i]!, proof);
      pendingDirection = undefined;
    }
  }
  if (pendingDirection) throw new SurfaceError(line, `${baseName} is not an equivalence`);
  // Closed arithmetic on literals that an instantiation produced is folded,
  // unless the statement as written is the expected one, or is the one
  // whose rewritten side a rewrite target holds.
  if (literalArguments && !expressionContext.applicationGoal) {
    const statement = kernel.checkProof(proof, current.assumptions);
    const folded = foldLiteralArithmetic(kernel, proof, current.assumptions);
    if (!formulaEquals(folded.formula, statement)) {
      const expected = expressionContext.expectedConclusion;
      const target = expressionContext.rewriteTarget;
      const keepWritten = (expected && formulaEquals(statement, expected) && !formulaEquals(folded.formula, expected)) ||
        (target && ruleSideOccurs(statement, target) && !ruleSideOccurs(folded.formula, target));
      if (!keepWritten) proof = folded.proof;
    }
    // The expected statement written with its own closed arithmetic,
    // g(A, 1 + 1) for the instance g(A, succ(1)): both fold to g(A, 2), and
    // the proof is carried back to the statement as written.
    const expected = expressionContext.expectedConclusion;
    const reached = kernel.checkProof(proof, current.assumptions);
    if (expected && !formulaEquals(reached, expected)) {
      const goal = foldGoalLiterals(kernel, expected, current.assumptions);
      if (goal && formulaEquals(goal.goal, reached)) proof = goal.lift(proof);
    }
  }
  return proof;
}

/** Whether the rewritten side of a closed rule occurs in a rewrite target. */
export function ruleSideOccurs(rule: Formula, target: { readonly formula: Formula; readonly reverse: boolean }): boolean {
  while (rule.tag === "forall" || rule.tag === "imp") rule = rule.tag === "forall" ? rule.body : rule.right;
  const side: RuleSide | undefined = rule.tag === "eq" ? { term: target.reverse ? rule.right : rule.left }
    : rule.tag === "iff" ? { formula: target.reverse ? rule.right : rule.left } : undefined;
  if (!side) return false;
  const occursIn = (formula: Formula): boolean => {
    if ("formula" in side && formulaEquals(formula, side.formula)) return true;
    const inTerm = (term: Term): boolean => ("term" in side && termEquals(term, side.term)) ||
      (term.tag === "app" && term.args.some(inTerm));
    switch (formula.tag) {
      case "bottom": return false;
      case "eq": return inTerm(formula.left) || inTerm(formula.right);
      case "pred": return formula.args.some(inTerm);
      case "and": case "or": case "imp": case "iff": return occursIn(formula.left) || occursIn(formula.right);
      case "forall": case "exists": return occursIn(formula.body);
    }
  };
  return occursIn(target.formula);
}

export function resolveProof(kernel: Kernel, rawName: string, line: number, scope: SurfaceScope, affinity = false): Proof {
  const symbol = surfaceSymbol(rawName);
  const notationTarget = QUALIFIED_IDENTIFIER.test(symbol)
    ? undefined
    : visibleInfixNotations(kernel, scope, line).get(rawName)?.target;
  const name = notationTarget ?? resolveOptional(symbol, scope, candidate =>
    kernel.theorems.has(candidate) || kernel.axioms.has(candidate) ||
    kernel.definitions.has(candidate) || Boolean(definitionProperty(kernel, candidate)), affinity);
  if (name) {
    if (kernel.theorems.has(name)) return theorem(name);
    if (kernel.axioms.has(name)) return axiom(name);
    const recursive = kernel.definitions.has(name) ? registrationTables(kernel, scope).equations.get(name) : undefined;
    if (recursive) return recursive[0]!;
    if (kernel.definitions.has(name)) return preferredDefinitionProof(name, kernel.definitions.get(name)!);
    const property = definitionProperty(kernel, name);
    if (property) return definition(property.definition, property.property);
  }
  throw new SurfaceError(line, () => describeUnknownProof(kernel, rawName, scope));
}

/** The note `ring` adds when the goal divides by a numeral, which it reads
 * as an atom. */
export function quotientAtomNote(kernel: Kernel, goal: Formula, scope: SurfaceScope): string {
  const divide = resolveOptional("realDiv", scope, candidate => kernel.functions.has(candidate));
  if (!divide) return "";
  let found = false;
  const visit = (term: Term): void => {
    if (found || term.tag !== "app") return;
    if (term.fn.endsWith(".Algebra.call2") && term.args.length === 3 && termEquals(term.args[0]!, app(divide))) { found = true; return; }
    term.args.forEach(visit);
  };
  if (goal.tag === "eq") { visit(goal.left); visit(goal.right); }
  return found ? "; a quotient t / u by a term is an atom for ring, and t / k by a numeral literal is t * k⁻¹ with " +
    "k * k⁻¹ = 1 known once k ≠ 0 is proved: for a linear goal use linarith, which reads t / k as " +
    "the k-th part of t, or rewrite with realDiv.eq_mul_inv or a named constant such as oneHalf" : "";
}

/** A library index consulted for the module declaring a name the loaded
 * environment does not know, installed by the loader that knows the roots. */
export function setLibraryDeclarationLocator(
  locator?: (short: string) => readonly { readonly module: string; readonly name: string }[],
): void {
  surfaceState.libraryDeclarationLocator = locator;
}

/**
 * `unknown proof X`, and where X is declared when some module declares it:
 * a loaded module outside the import closure, read off the surface
 * environment, or a library module the locator knows.
 */
export function describeUnknownProof(kernel: Kernel, rawName: string, scope: SurfaceScope): string {
  const symbol = surfaceSymbol(rawName).replace(/\.(forward|backward)$/u, "");
  const base = `unknown proof ${rawName}`;
  const environment = surfaceEnvironments.get(kernel);
  // A declaration is suggested only when the written name is what one
  // would write for it: its name after the module prefix, or a dotted
  // suffix of that when the written name is itself dotted. A bare `distinct`
  // does not suggest every `Something.distinct` in the library.
  const declared = (name: string, module: string): boolean => {
    const local = name.startsWith(`${module}.`) ? name.slice(module.length + 1) : name;
    return local === symbol || (symbol.includes(".") && local.endsWith(`.${symbol}`));
  };
  const loaded = environment ? [...environment.modules.values()].flatMap(module =>
    [...module.theorems, ...module.definitions].filter(name => declared(name, module.name)).map(name => ({ module: module.name, name }))) : [];
  const visible = (module: string): boolean => module === scope.moduleName || Boolean(scope.visibleModules?.has(module));
  const listed = (items: readonly { name: string; module: string }[]): string => {
    const shown = items.slice(0, 3).map(item => `${item.name} in module ${item.module}`).join(", ");
    return items.length > 3 ? `${shown}, and ${items.length - 3} more` : shown;
  };
  // A theorem of this module beneath the citing proof is a forward
  // reference, not a missing import: name its line.
  const later = scope.line === undefined ? undefined : [...(scope.laterDeclarations ?? [])]
    .find(([name, line]) => line > scope.line! && (name === symbol || name.endsWith(`.${symbol}`) || symbol.endsWith(`.${name}`)));
  if (later) return `${base}; it is declared later in this module (line ${later[1]}), and a proof uses only the declarations above it`;
  const hidden = loaded.filter(item => hiddenPrivate(item.name, scope.moduleName));
  if (hidden.length) return `${base}; ${listed(hidden)} is private to its module`;
  const outside = loaded.filter(item => !visible(item.module));
  if (outside.length) return `${base}; it is declared as ${listed(outside)}, which this module does not import`;
  if (loaded.length && loaded.some(item => !hiddenPrivate(item.name, scope.moduleName))) return `${base}; did you mean ${loaded.slice(0, 3).map(item => item.name).join(" or ")}?`;
  const library = (surfaceState.libraryDeclarationLocator?.(symbol) ?? []).filter(item => declared(item.name, item.module));
  if (library.length) return `${base}; the library declares it as ${listed(library)}, which this module does not import`;
  return `${base}; no local fact of this proof and no declaration in scope has this name`;
}

// A property is a suffix of one definition name: direct map probes replace
// the former full-definition scan, including on unsuccessful lookups.
export function definitionProperty(kernel: Kernel, name: string): { definition: string; property: string } | undefined {
  for (let dot = name.lastIndexOf("."); dot >= 0; dot = name.lastIndexOf(".", dot - 1)) {
    const base = name.slice(0, dot), property = name.slice(dot + 1);
    if (kernel.definitions.get(base)?.properties.has(property)) return { definition: base, property };
  }
  return undefined;
}

export interface SuggestedApplication {
  /** Ordering key of an exact? result: premises discharged, plus a penalty for a name only reachable as _root_. */
  readonly rank?: number;
  readonly command: string;
  readonly proof: Proof;
  readonly premises: readonly Formula[];
  /** The declaration applied (a full name) or the local fact used. */
  readonly name: string;
  readonly reference: string;
  readonly local?: boolean;
  readonly arguments: readonly Term[];
  /** Whether matching the conclusion against the goal fixes every argument, so `at` may be left out. */
  readonly goalDetermined?: boolean;
  /** For each premise, whether it alone fixes the arguments the conclusion leaves open. */
  readonly premiseDetermines?: readonly boolean[];
  /** How exact? discharged each premise, parallel to the premises it closed. */
  readonly evidence?: readonly { readonly formula: Formula; readonly text: string; readonly routine: boolean }[];
  /** Shorter exact commands to try, verified before one replaces `command`. */
  readonly shorter?: readonly string[];
}

/** Where a named proof comes from, for a suggestion's structured record. */
export function suggestionSource(kernel: Kernel, name: string): TacticSuggestion["source"] {
  const base = name.replace(/\.(forward|backward)$/, "");
  for (const candidate of [name, base]) {
    if (kernel.theorems.has(candidate)) return "theorem";
    if (kernel.axioms.has(candidate)) return "axiom";
  }
  return "definition";
}

export function describeSuggestion(kernel: Kernel, item: SuggestedApplication, tactic: "exact" | "apply"): TacticSuggestion {
  return {
    command: item.command, tactic, name: item.name, reference: item.reference,
    source: item.local ? "local" : suggestionSource(kernel, item.name),
    arguments: item.arguments,
    premises: item.evidence
      ? item.evidence.map(entry => ({ formula: entry.formula, evidence: entry.text, routine: entry.routine }))
      : item.premises.map(formula => ({ formula })),
    closes: tactic === "exact" || item.premises.length === 0,
  };
}

export function exactSuggestions(kernel: Kernel, current: TacticGoal, scope: SurfaceScope, line = 0): readonly SuggestedApplication[] {
  const result: SuggestedApplication[] = [];
  for (const [name, local] of current.locals) {
    if (formulaEquals(local.formula, current.goal)) result.push({ command: `exact ${name}`, proof: local.proof, premises: [], name, reference: name, local: true, arguments: [] });
  }
  for (const candidate of orderedProofsForSuggestions(kernel, scope)) {
    const application = suggestApplication(kernel, candidate, current.goal, current.assumptions, scope,
      [...current.locals.values()].map(item => item.formula));
    if (!application) continue;
    let proof = application.proof;
    let solved = true;
    const spelled: string[] = [];
    const discharged: { formula: Formula; text: string; routine: boolean }[] = [];
    let routine = 0;
    for (const premise of application.premises) {
      const evidence = premiseEvidence(kernel, current, premise, true, scopeVisibility(kernel, scope));
      if (!evidence) { solved = false; break; }
      proof = impElim(proof, evidence.proof);
      spelled.push(evidence.text);
      discharged.push({ formula: premise, text: evidence.text, routine: evidence.routine });
      if (evidence.routine) routine += 1;
    }
    if (solved && formulaEquals(kernel.checkProof(proof, current.assumptions), current.goal)) {
      // The premises are written out as the search discharged them: a local
      // fact by name, a specialized one as `(fact at terms with guards)`, and
      // a routine typing fact as `assumption`. exact matches the conclusion
      // against the goal and discharges typing premises itself, so when the
      // goal fixes every argument the `at` list is left out, and a `with`
      // list of routine typing facts alone is too: `exact integerAbs.triangle`.
      // An argument the conclusion leaves open, the B of A ⊆ B → B ⊆ C →
      // A ⊆ C, is fixed by a named fact for a premise that mentions it.
      const open = application.arguments.length && !application.goalDetermined;
      const namedFix = open && application.premiseDetermines !== undefined && discharged.length === application.premiseDetermines.length &&
        application.premiseDetermines.some((fixes, index) => fixes && !discharged[index]!.routine) &&
        application.premiseDetermines.every((fixes, index) => !fixes || !discharged[index]!.routine);
      const fullHead = application.command.replace(/^apply /, "exact ");
      const head = application.goalDetermined || namedFix ? `exact ${application.reference}` : fullHead;
      const command = head + (spelled.length ? ` with ${spelled.join(", ")}` : "");
      // The shorter commands the pasted line may take: the routine entries
      // left out, since the application discharges typing premises itself,
      // with the head as chosen and then with its at list. When every entry
      // is routine the list goes, or becomes `with *`.
      const named = discharged.filter(item => !item.routine).map(item => item.text);
      const shorter = named.length < spelled.length
        ? [...new Set([head, fullHead])].flatMap(start => named.length ? [`${start} with ${named.join(", ")}`] : [start, `${start} with *`])
        : [];
      // A result whose premises are the mathematics in scope ranks above one
      // the typing closes for it, and a short name above a _root_ one.
      result.push({ command, proof, premises: [], name: application.name, reference: application.reference, arguments: application.arguments,
        evidence: discharged, rank: routine * 4 + spelled.length + (command.includes("_root_.") ? 16 : 0), shorter });
    }
    if (result.length >= 24) break;
  }
  // A result that needs no premises and has a short name comes first, and a
  // theorem only reachable as `_root_.…` is offered only when nothing the
  // module can name closes the goal.
  const ranked = result.sort((left, right) => (left.rank ?? 0) - (right.rank ?? 0));
  const reachable = ranked.filter(item => !item.command.includes("_root_."));
  return (reachable.length ? reachable : ranked).slice(0, 8).map(({ rank: _rank, shorter, ...item }) => {
    // A shorter command is pasted only when it is checked here to close the
    // goal as exact reads it; otherwise the full list stays, each routine
    // premise spelled `assumption`.
    const command = shorter?.find(candidate => exactCommandCloses(kernel, current, scope, line, candidate));
    return command ? { ...item, command } : item;
  });
}

/** Whether `exact …`, as the exact tactic reads it at this goal, closes it. */
function exactCommandCloses(kernel: Kernel, current: TacticGoal, scope: SurfaceScope, line: number, command: string): boolean {
  try {
    const proof = parseProofExpression(kernel, command.replace(/^exact /, ""), current, current.variables, line, scope,
      { expectedConclusion: current.goal });
    return formulaEquals(kernel.checkProof(proof, current.assumptions), current.goal);
  } catch {
    return false;
  }
}

/**
 * Evidence for a premise of a suggested application, with how it is written:
 * a local fact by name, an assumption or a routine typing fact as
 * `assumption`, or, one level deep, a universally quantified local fact
 * specialized at the terms that match and its guards discharged in turn.
 */
export function premiseEvidence(
  kernel: Kernel, current: TacticGoal, premise: Formula, specialize: boolean, visibility: ScopeVisibility | undefined,
): { proof: Proof; text: string; routine: boolean } | undefined {
  for (const [name, local] of current.locals) {
    if (formulaEquals(local.formula, premise)) return { proof: local.proof, text: name, routine: false };
  }
  const assumption = current.assumptions.find(item => formulaEquals(item, premise));
  if (assumption) return { proof: assume(assumption), text: "assumption", routine: true };
  if (specialize) {
    for (const [name, local] of current.locals) {
      const variables: string[] = [];
      let body = local.formula;
      while (body.tag === "forall") { variables.push(body.variable); body = body.body; }
      if (variables.length === 0) continue;
      const guards: Formula[] = [];
      for (;;) {
        const attempt = new Map<string, Term>();
        if (matchSuggestionFormula(body, premise, new Set(variables), attempt) && variables.every(item => attempt.has(item))) {
          const terms = variables.map(item => attempt.get(item)!);
          let proof: Proof = at(local.proof, ...terms);
          const spelled: string[] = [];
          let discharged = true;
          for (const guard of guards) {
            const evidence = premiseEvidence(kernel, current, substituteManySurface(guard, attempt), false, visibility);
            if (!evidence) { discharged = false; break; }
            proof = impElim(proof, evidence.proof);
            spelled.push(evidence.text);
          }
          if (!discharged) break;
          try {
            if (!formulaEquals(kernel.checkProof(proof, current.assumptions), premise)) break;
          } catch { break; }
          const text = `(${name} at ${terms.map(formatTerm).join(", ")}${spelled.length ? ` with ${spelled.join(", ")}` : ""})`;
          return { proof, text, routine: false };
        }
        if (body.tag !== "imp") break;
        guards.push(body.left);
        body = body.right;
      }
    }
  }
  if (premise.tag === "pred" && premise.args.length) {
    const proof = proveRefinement(kernel, premise.args.at(-1)!, premise.pred, premise.args.slice(0, -1),
      current.assumptions, [...current.locals.values()].map(item => item.proof), visibility);
    if (proof) return { proof, text: "assumption", routine: true };
  }
  return undefined;
}

export function applySuggestions(kernel: Kernel, current: TacticGoal, scope: SurfaceScope): readonly SuggestedApplication[] {
  const result: SuggestedApplication[] = [];
  for (const candidate of orderedProofsForSuggestions(kernel, scope)) {
    const application = suggestApplication(kernel, candidate, current.goal, current.assumptions, scope);
    if (application) result.push(application);
    if (result.length >= 8) break;
  }
  return result;
}

export function orderedTheoremsForSuggestions(kernel: Kernel, scope: SurfaceScope): readonly [string, Formula][] {
  const entries = [...kernel.theorems].filter(([name]) => visibleDeclaration(name, scope));
  if (!scope.moduleName) return entries;
  return entries.sort(([left], [right]) => {
    const leftLocal = scope.resolution?.owner(left) === scope.moduleName;
    const rightLocal = scope.resolution?.owner(right) === scope.moduleName;
    return leftLocal === rightLocal ? 0 : leftLocal ? -1 : 1;
  });
}

export interface SuggestionProof {
  readonly name: string;
  readonly proof: Proof;
  readonly formula: Formula;
  readonly instantiate?: (arguments_: readonly Term[]) => Proof;
}

export function orderedProofsForSuggestions(kernel: Kernel, scope: SurfaceScope): readonly SuggestionProof[] {
  const entries: SuggestionProof[] = [];
  for (const [name, formula] of kernel.theorems)
    if (visibleDeclaration(name, scope)) entries.push(...expandSuggestionProof(name, theorem(name), formula));
  for (const [name, formula] of kernel.axioms) {
    if (!name.startsWith("sorry.") && visibleDeclaration(name, scope)) entries.push(...expandSuggestionProof(name, axiom(name), formula));
  }
  for (const [name, record] of kernel.definitions) {
    if (!visibleDeclaration(name, scope)) continue;
    for (const [property, formula] of record.properties) {
      const proof = definition(name, property);
      const propertyName = `${name}.${property}`;
      entries.push(...expandSuggestionProof(propertyName, proof, formula));
    }
  }
  if (!scope.moduleName) return entries;
  return entries.sort((left, right) => {
    const leftLocal = scope.resolution?.owner(left.name) === scope.moduleName;
    const rightLocal = scope.resolution?.owner(right.name) === scope.moduleName;
    return leftLocal === rightLocal ? 0 : leftLocal ? -1 : 1;
  });
}

export function expandSuggestionProof(name: string, proof: Proof, formula: Formula): readonly SuggestionProof[] {
  const entries: SuggestionProof[] = [{ name, proof, formula }];
  const variables: string[] = [];
  let conclusion = formula;
  while (conclusion.tag === "forall") {
    variables.push(conclusion.variable);
    conclusion = conclusion.body;
  }
  if (conclusion.tag !== "iff") return entries;
  const direction = (
    suffix: "forward" | "backward", eliminate: (equivalence: Proof) => Proof, left: Formula, right: Formula,
  ): SuggestionProof => {
    let directedFormula = imp(left, right);
    for (const variable of [...variables].reverse()) {
      directedFormula = forall(variable, directedFormula);
    }
    return {
      name: `${name}.${suffix}`, proof, formula: directedFormula,
      instantiate: arguments_ => eliminate(arguments_.length ? at(proof, ...arguments_) : proof),
    };
  };
  entries.push(direction("forward", iffElimLeft, conclusion.left, conclusion.right));
  entries.push(direction("backward", iffElimRight, conclusion.right, conclusion.left));
  return entries;
}

export function rewriteSuggestions(
  kernel: Kernel, current: TacticGoal, scope: SurfaceScope,
): readonly { command: string; rewrite: ReturnType<typeof rewriteGoal>; suggestion: TacticSuggestion }[] {
  const result: { command: string; rewrite: ReturnType<typeof rewriteGoal>; suggestion: TacticSuggestion }[] = [];
  const facts = [...current.locals.values()].map(item => item.proof);
  const candidates: { name: string; proof: Proof; formula: Formula; local?: boolean }[] = [];
  for (const [name, local] of current.locals) candidates.push({ name, proof: local.proof, formula: local.formula, local: true });
  for (const [name, formula] of orderedTheoremsForSuggestions(kernel, scope)) {
    candidates.push({ name, proof: theorem(name), formula });
  }
  for (const [name, record] of kernel.definitions) {
    for (const property of record.properties.keys()) {
      const proof = definition(name, property);
      candidates.push({ name: `${name}.${property}`, proof, formula: kernel.checkProof(proof) });
    }
  }
  // A rewrite that closes the goal comes first, then the ones that shrink
  // it most; a direction whose pattern is a bare variable matches every
  // term and is never a suggestion (`← union.singleton` would wrap any term
  // in ⋃{·}).
  const closes = (goal: Formula): boolean => (goal.tag === "eq" && termEquals(goal.left, goal.right)) ||
    (goal.tag === "iff" && formulaEquals(goal.left, goal.right)) ||
    current.assumptions.some(item => formulaEquals(item, goal)) ||
    [...current.locals.values()].some(item => formulaEquals(item.formula, goal));
  // Among rewrites that do equally well, the more specific rule first:
  // fewer quantified variables and premises, one_mul before the general
  // IsMonoid.left_identity that also matches through its operation.
  const scored: { command: string; rewrite: ReturnType<typeof rewriteGoal>; score: number; generality: number; suggestion: TacticSuggestion }[] = [];
  for (const candidate of candidates) {
    let conclusion = candidate.formula;
    const bound = new Set<string>();
    let premises = 0;
    while (conclusion.tag === "forall") { bound.add(conclusion.variable); conclusion = conclusion.body; }
    while (conclusion.tag === "imp") { conclusion = conclusion.right; premises += 1; }
    if (conclusion.tag !== "eq") continue;
    for (const reverse of [false, true]) {
      const pattern = reverse ? conclusion.right : conclusion.left;
      if (pattern.tag === "var" && bound.has(pattern.name)) continue;
      try {
        const rewrite = rewriteGoal(kernel, current.goal, candidate.proof, current.assumptions, facts, reverse, false, undefined, scopeVisibility(kernel, scope));
        if (formulaEquals(rewrite.goal, current.goal)) continue;
        const reference = candidate.local ? candidate.name : surfaceReference(candidate.name, kernel, scope);
        const closed = closes(rewrite.goal);
        const score = closed ? 0 : 1 + formulaSize(rewrite.goal);
        const command = `rw ${reverse ? "← " : ""}${reference}`;
        scored.push({ command, rewrite, score, generality: bound.size + premises, suggestion: {
          command, tactic: "rw", name: candidate.name, reference,
          source: candidate.local ? "local" : suggestionSource(kernel, candidate.name),
          arguments: [], premises: [], closes: closed, reverse, goal: rewrite.goal,
        } });
      } catch {}
      if (scored.length >= 48) break;
    }
    if (scored.length >= 48) break;
  }
  scored.sort((left, right) => left.score - right.score || left.generality - right.generality);
  for (const { command, rewrite, suggestion } of scored.slice(0, 8)) result.push({ command, rewrite, suggestion });
  return result;
}

/** The number of nodes in a formula, the measure `rw?` ranks its suggestions by. */
export function formulaSize(formula: Formula): number {
  const termSize = (term: Term): number => term.tag === "app" ? 1 + term.args.reduce((sum, item) => sum + termSize(item), 0) : 1;
  switch (formula.tag) {
    case "bottom": return 1;
    case "eq": return 1 + termSize(formula.left) + termSize(formula.right);
    case "pred": return 1 + formula.args.reduce((sum, item) => sum + termSize(item), 0);
    case "imp": case "and": case "or": case "iff": return 1 + formulaSize(formula.left) + formulaSize(formula.right);
    case "forall": case "exists": return 1 + formulaSize(formula.body);
  }
}

export function suggestApplication(
  kernel: Kernel, candidate: SuggestionProof, goal: Formula, assumptions: readonly Formula[], scope: SurfaceScope,
  localFormulas: readonly Formula[] = [],
): SuggestedApplication | undefined {
  const { name, formula: statement } = candidate;
  const reference = surfaceReference(name, kernel, scope);
  // Test the authored statement before exposing implication premises. Negation
  // is represented as P -> false, so peeling first would miss an exact theorem
  // such as `omega.infinite : not Finite(omega)`.
  if (formulaEquals(statement, goal)) {
    try {
      if (formulaEquals(kernel.checkProof(candidate.proof, assumptions), goal)) {
        return { command: `apply ${reference}`, proof: candidate.proof, premises: [], name, reference, arguments: [] };
      }
    } catch {}
  }
  const variables: string[] = [];
  let conclusion = statement;
  while (conclusion.tag === "forall") { variables.push(conclusion.variable); conclusion = conclusion.body; }
  const premises: Formula[] = [];
  const matchVariables = new Set(variables);
  let substitution: Map<string, Term> | undefined;
  for (;;) {
    const attempt = new Map<string, Term>();
    if (matchSuggestionFormula(conclusion, goal, matchVariables, attempt)) {
      // A variable the conclusion leaves open, the carrier `A` of
      // `f : A → B → x ∈ A → f(x) ∈ B`, is fixed by a premise that matches
      // a fact in scope.
      for (const premise of premises) {
        if (variables.every(variable => attempt.has(variable))) break;
        for (const fact of [...localFormulas, ...assumptions]) {
          const extended = new Map(attempt);
          if (matchSuggestionFormula(premise, fact, matchVariables, extended)) { for (const [k, v] of extended) attempt.set(k, v); break; }
        }
      }
      if (variables.every(variable => attempt.has(variable))) { substitution = attempt; break; }
    }
    if (conclusion.tag !== "imp") return undefined;
    premises.push(conclusion.left);
    conclusion = conclusion.right;
  }
  const arguments_ = variables.map(variable => substitution.get(variable)!);
  const proof = candidate.instantiate?.(arguments_) ?? at(candidate.proof, ...arguments_);
  const instantiatedPremises = premises.map(premise => substituteManySurface(premise, substitution));
  const expected = instantiatedPremises.reduceRight<Formula>((result, premise) => imp(premise, result), goal);
  try {
    if (!formulaEquals(kernel.checkProof(proof, assumptions), expected)) return undefined;
  } catch {
    return undefined;
  }
  const signature = surfaceEnvironments.get(kernel)?.signatures.get(name);
  const displayedArguments = signature?.parameters.length === arguments_.length
    ? arguments_.filter((_, index) => !signature.parameters[index]!.implicit)
    : arguments_;
  const conclusionVariables = freeFormulaVariables(conclusion);
  const open = variables.filter(variable => !conclusionVariables.has(variable));
  const premiseVariables = premises.map(premise => freeFormulaVariables(premise));
  return {
    command: `apply ${reference}${displayedArguments.length ? ` at ${displayedArguments.map(formatTerm).join(", ")}` : ""}`,
    proof,
    premises: instantiatedPremises,
    name, reference, arguments: displayedArguments,
    goalDetermined: open.length === 0,
    premiseDetermines: premiseVariables.map(names => open.some(variable => names.has(variable))),
  };
}

export function surfaceReference(name: string, kernel: Kernel, scope: SurfaceScope): string {
  const parts = name.split(".");
  for (let length = 1; length <= parts.length; length += 1) {
    const candidate = parts.slice(-length).join(".");
    try {
      if (resolveOptional(candidate, scope, item => hasNamedProof(kernel, item)) === name) return candidate;
    } catch (error) {
      if (!(error instanceof AmbiguousNameError || (error instanceof SurfaceError && error.code === "ambiguous-name"))) throw error;
    }
  }
  return `_root_.${name}`;
}

export function hasNamedProof(kernel: Kernel, name: string): boolean {
  if (kernel.theorems.has(name) || kernel.axioms.has(name) || kernel.definitions.has(name)) return true;
  return Boolean(definitionProperty(kernel, name));
}

/**
 * Simultaneous substitution: a value that mentions another substituted
 * name, `a := b ⊓ a` beside `b := a`, is never substituted into again.
 */
export function substituteManySurface(formula: Formula, substitution: ReadonlyMap<string, Term>): Formula {
  if (substitution.size === 0) return formula;
  const forbidden = new Set([...freeFormulaVariables(formula), ...substitution.keys()]);
  for (const value of substitution.values()) for (const name of freeTermVariables(value)) forbidden.add(name);
  const placeholders = new Map<string, string>();
  let result = formula;
  for (const name of substitution.keys()) {
    const fresh = freshSurfaceVariable(`__substituted_${name}`, forbidden);
    forbidden.add(fresh);
    placeholders.set(name, fresh);
    result = substituteFormula(result, name, v(fresh));
  }
  for (const [name, value] of substitution) result = substituteFormula(result, placeholders.get(name)!, value);
  return result;
}

export function matchSuggestionTerm(
  pattern: Term, actual: Term, variables: ReadonlySet<string>, substitution: Map<string, Term>,
): boolean {
  if (pattern.tag === "var" && variables.has(pattern.name)) {
    const previous = substitution.get(pattern.name);
    if (previous) return termEquals(previous, actual);
    substitution.set(pattern.name, actual);
    return true;
  }
  if (pattern.tag !== actual.tag) return false;
  if (pattern.tag === "var" && actual.tag === "var") return pattern.name === actual.name;
  if (pattern.tag === "nat" && actual.tag === "nat") return pattern.value === actual.value;
  return pattern.tag === "app" && actual.tag === "app" && pattern.fn === actual.fn && pattern.args.length === actual.args.length &&
    pattern.args.every((argument, index) => matchSuggestionTerm(argument, actual.args[index]!, variables, substitution));
}

export function matchSuggestionFormula(
  pattern: Formula, actual: Formula, variables: ReadonlySet<string>, substitution: Map<string, Term>,
): boolean {
  if (pattern.tag !== actual.tag) return false;
  switch (pattern.tag) {
    case "bottom": return true;
    case "eq": return actual.tag === "eq" && matchSuggestionTerm(pattern.left, actual.left, variables, substitution) &&
      matchSuggestionTerm(pattern.right, actual.right, variables, substitution);
    case "pred": return actual.tag === "pred" && pattern.pred === actual.pred && pattern.args.length === actual.args.length &&
      pattern.args.every((argument, index) => matchSuggestionTerm(argument, actual.args[index]!, variables, substitution));
    case "imp": case "and": case "or": case "iff":
      return actual.tag === pattern.tag && matchSuggestionFormula(pattern.left, actual.left, variables, substitution) &&
        matchSuggestionFormula(pattern.right, actual.right, variables, substitution);
    case "forall": case "exists":
      return actual.tag === pattern.tag && matchSuggestionFormula(
        substituteFormula(pattern.body, pattern.variable, v(actual.variable)), actual.body, variables, substitution);
  }
}

