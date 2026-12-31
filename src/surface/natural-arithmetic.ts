// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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
import { InstanceResolutionError, InstanceResolutionLimitError, instancePredicates, prepareInstanceProver, prepareRefinementProver, proveRefinement, type InstanceProver, type InstanceSynthesisResult, type RefinementProver, forkTypeIndex, moveTypeIndex,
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
import { SurfaceError } from "./errors.ts";
import type { SurfaceScope } from "./types.ts";
import { linearArithmeticPresentations } from "./state.ts";
import type { LinearArithmeticPresentation } from "./state.ts";
import { resolveProof } from "./proof-expressions.ts";
import { expandLiteralPower } from "./ring.ts";
import type { SemiringMonomial, SemiringNormalForm } from "./ring.ts";
import { resolveOptional, scopeVisibility } from "./resolution.ts";

/**
 * Canonical commutative-semiring normalization for Nat expressions.
 *
 * The polynomial computation is untrusted bookkeeping.  Its result is accepted
 * only when `settle` constructs an equality proof from the checked Nat
 * semiring laws, so this adds no kernel rule or reflective axiom.
 */
export function normalizeNaturalSemiring(
  kernel: Kernel,
  source: Term,
  line: number,
  scope: SurfaceScope,
  assumptions: readonly Formula[],
  preparedRefinements?: RefinementProver,
): SemiringNormalForm {
  const presentation = naturalLinearArithmeticPresentation(kernel, line, scope);
  const refinements = preparedRefinements ?? prepareRefinementProver(kernel, assumptions, [], scopeVisibility(kernel, scope));
  const typed = (proof: Proof, terms: readonly Term[]): Proof => {
    let result = at(proof, ...terms);
    while (true) {
      const formula = kernel.checkProof(result, assumptions);
      if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length !== 1) return result;
      const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
      if (!evidence) throw new SurfaceError(line, `ring could not establish ${formatFormula(formula.left)}`);
      result = impElim(result, evidence);
    }
  };
  const addAssociative = resolveProof(kernel, "Grace.Core.Nat.Algebra.add.associative", line, scope);
  const addCommutative = resolveProof(kernel, "Grace.Core.Nat.Algebra.add.commutative", line, scope);
  const addSwap = resolveProof(kernel, "Grace.Core.Nat.Algebra.add.swap", line, scope);
  const addRightUnit = resolveProof(kernel, "Grace.Core.Nat.Algebra.add.right_unit", line, scope);
  const addRightOne = resolveProof(kernel, "Grace.Core.Nat.Algebra.add.right_one", line, scope);
  const mulAssociative = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.associative", line, scope);
  const mulCommutative = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.commutative", line, scope);
  const mulLeftUnit = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.left_unit", line, scope);
  const mulRightUnit = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.right_unit", line, scope);
  const mulRightZero = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.right_zero", line, scope);
  const distributesLeft = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.distributes_left", line, scope);
  const distributesRight = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.distributes_right", line, scope);
  const compareFactors = (left: Term, right: Term): number => {
    // Coefficients sort first so that a product carries at most one numeral,
    // in front, and sums compare monomials by their non-numeral factors.
    const leftValue = left.tag === "nat" ? naturalValue(left) : undefined;
    const rightValue = right.tag === "nat" ? naturalValue(right) : undefined;
    if (leftValue !== undefined && rightValue !== undefined) return leftValue < rightValue ? -1 : leftValue > rightValue ? 1 : 0;
    if (leftValue !== undefined) return -1;
    if (rightValue !== undefined) return 1;
    const a = termCanonical(left);
    const b = termCanonical(right);
    return a < b ? -1 : a > b ? 1 : 0;
  };
  const coefficientOf = (item: SemiringMonomial): bigint =>
    item.factors[0]?.tag === "nat" ? (naturalValue(item.factors[0]) ?? 1n) : 1n;
  const bodyOf = (item: SemiringMonomial): readonly Term[] =>
    item.factors[0]?.tag === "nat" ? item.factors.slice(1) : item.factors;
  const numeralSum = (left: bigint, right: bigint): Proof =>
    kernel.proveComputation(app(presentation.add, nat(left), nat(right)), nat(left + right));
  const numeralProduct = (left: bigint, right: bigint): Proof =>
    kernel.proveComputation(app(presentation.mul, nat(left), nat(right)), nat(left * right));
  const productTerm = (factors: readonly Term[]): Term => {
    if (factors.length === 0) return nat(1);
    return factors.slice(0, -1).reduceRight<Term>(
      (tail, head) => app(presentation.mul, head, tail), factors.at(-1)!,
    );
  };
  const additiveTerm = (items: readonly SemiringMonomial[]): Term => {
    const terms = items.map(item => productTerm(item.factors));
    if (terms.length === 0) return nat(0);
    return terms.slice(0, -1).reduceRight<Term>(
      (tail, head) => app(presentation.add, head, tail), terms.at(-1)!,
    );
  };
  const appendAdditive = (left: readonly SemiringMonomial[], right: readonly SemiringMonomial[]): Proof => {
    const rightTerm = additiveTerm(right);
    const visit = (items: readonly SemiringMonomial[]): Proof => {
      if (items.length === 1) return refl(app(presentation.add, productTerm(items[0]!.factors), rightTerm));
      const head = productTerm(items[0]!.factors);
      const tail = additiveTerm(items.slice(1));
      return calc(
        typed(addAssociative, [tail, rightTerm, head]),
        congr(presentation.add, refl(head), visit(items.slice(1))),
      );
    };
    return visit(left);
  };
  const combineAdditive = (left: readonly SemiringMonomial[], right: readonly SemiringMonomial[]): Proof => {
    const leftTerm = additiveTerm(left);
    const rightTerm = additiveTerm(right);
    if (left.length === 0) return calc(
      typed(addCommutative, [rightTerm, nat(0)]),
      typed(addRightUnit, [rightTerm]),
    );
    if (right.length === 0) return typed(addRightUnit, [leftTerm]);
    return appendAdditive(left, right);
  };
  const swapAdditive = (items: readonly SemiringMonomial[], index: number): Proof => {
    if (index > 0) return congr(
      presentation.add, refl(productTerm(items[0]!.factors)), swapAdditive(items.slice(1), index - 1),
    );
    const first = productTerm(items[0]!.factors);
    const second = productTerm(items[1]!.factors);
    if (items.length === 2) return typed(addCommutative, [second, first]);
    return typed(addSwap, [second, additiveTerm(items.slice(2)), first]);
  };
  const monomialKey = (item: SemiringMonomial): string => bodyOf(item).map(termCanonical).join("\u0000");
  // c1 * P + c2 * P = (c1 + c2) * P, where a coefficient of one is implicit.
  const mergeCoefficients = (left: SemiringMonomial, right: SemiringMonomial): { item: SemiringMonomial; proof: Proof } => {
    const body = bodyOf(left);
    const [c1, c2] = [coefficientOf(left), coefficientOf(right)];
    const total = c1 + c2;
    if (body.length === 0) return { item: { factors: [nat(total)] }, proof: numeralSum(c1, c2) };
    const bodyTerm = productTerm(body);
    const lift = (coefficient: bigint): Proof => coefficient === 1n
      ? symm(typed(mulLeftUnit, [bodyTerm]))
      : refl(app(presentation.mul, nat(coefficient), bodyTerm));
    const proof = calc(
      congr(presentation.add, lift(c1), lift(c2)),
      symm(typed(distributesRight, [nat(c2), bodyTerm, nat(c1)])),
      congr(presentation.mul, numeralSum(c1, c2), refl(bodyTerm)),
    );
    return { item: { factors: [nat(total), ...body] }, proof };
  };
  // Merge the monomials at index and index + 1 of a right-nested sum.
  const mergeAt = (items: readonly SemiringMonomial[], index: number): { items: SemiringMonomial[]; proof: Proof } => {
    if (index > 0) {
      const head = productTerm(items[0]!.factors);
      const tail = mergeAt(items.slice(1), index - 1);
      return { items: [items[0]!, ...tail.items], proof: congr(presentation.add, refl(head), tail.proof) };
    }
    const merged = mergeCoefficients(items[0]!, items[1]!);
    if (items.length === 2) return { items: [merged.item], proof: merged.proof };
    const first = productTerm(items[0]!.factors);
    const second = productTerm(items[1]!.factors);
    const rest = additiveTerm(items.slice(2));
    const proof = calc(
      symm(typed(addAssociative, [second, rest, first])),
      congr(presentation.add, merged.proof, refl(rest)),
    );
    return { items: [merged.item, ...items.slice(2)], proof };
  };
  const sortPolynomial = (input: readonly SemiringMonomial[]): { items: SemiringMonomial[]; proof: Proof } => {
    let items = [...input];
    let proof: Proof = refl(additiveTerm(items));
    for (let target = 0; target < items.length; target += 1) {
      let selected = target;
      for (let candidate = target + 1; candidate < items.length; candidate += 1) {
        if (monomialKey(items[candidate]!) < monomialKey(items[selected]!)) selected = candidate;
      }
      while (selected > target) {
        proof = calc(proof, swapAdditive(items, selected - 1));
        [items[selected - 1], items[selected]] = [items[selected]!, items[selected - 1]!];
        selected -= 1;
      }
    }
    for (let index = 0; index + 1 < items.length;) {
      if (monomialKey(items[index]!) === monomialKey(items[index + 1]!)) {
        const merged = mergeAt(items, index);
        proof = calc(proof, merged.proof);
        items = merged.items;
      } else index += 1;
    }
    return { items, proof };
  };
  const appendProduct = (left: readonly Term[], right: readonly Term[]): Proof => {
    if (left.length === 0) return typed(mulLeftUnit, [productTerm(right)]);
    if (right.length === 0) return typed(mulRightUnit, [productTerm(left)]);
    if (left.length === 1) return refl(app(presentation.mul, left[0]!, productTerm(right)));
    const head = left[0]!;
    const tail = productTerm(left.slice(1));
    const rightTerm = productTerm(right);
    return calc(
      typed(mulAssociative, [tail, rightTerm, head]),
      congr(presentation.mul, refl(head), appendProduct(left.slice(1), right)),
    );
  };
  const swapProduct = (factors: readonly Term[], index: number): Proof => {
    if (index > 0) return congr(presentation.mul, refl(factors[0]!), swapProduct(factors.slice(1), index - 1));
    const first = factors[0]!;
    const second = factors[1]!;
    if (factors.length === 2) return typed(mulCommutative, [second, first]);
    const tail = productTerm(factors.slice(2));
    return calc(
      symm(typed(mulAssociative, [second, tail, first])),
      congr(presentation.mul, typed(mulCommutative, [second, first]), refl(tail)),
      typed(mulAssociative, [first, tail, second]),
    );
  };
  const mergeMonomial = (left: SemiringMonomial, right: SemiringMonomial): { item: SemiringMonomial; proof: Proof } => {
    const factors = [...left.factors, ...right.factors];
    let proof = appendProduct(left.factors, right.factors);
    for (let target = 0; target < factors.length; target += 1) {
      let selected = target;
      for (let candidate = target + 1; candidate < factors.length; candidate += 1) {
        if (compareFactors(factors[candidate]!, factors[selected]!) < 0) selected = candidate;
      }
      while (selected > target) {
        proof = calc(proof, swapProduct(factors, selected - 1));
        [factors[selected - 1], factors[selected]] = [factors[selected]!, factors[selected - 1]!];
        selected -= 1;
      }
    }
    // Two leading coefficients a * (b * rest) become (a * b) * rest.
    while (factors.length >= 2 && factors[0]!.tag === "nat" && factors[1]!.tag === "nat") {
      const a = naturalValue(factors[0]!)!;
      const b = naturalValue(factors[1]!)!;
      if (factors.length === 2) {
        proof = calc(proof, numeralProduct(a, b));
      } else {
        const rest = productTerm(factors.slice(2));
        proof = calc(proof,
          symm(typed(mulAssociative, [nat(b), rest, nat(a)])),
          congr(presentation.mul, numeralProduct(a, b), refl(rest)));
      }
      factors.splice(0, 2, nat(a * b));
    }
    return { item: { factors }, proof };
  };
  const expandRight = (left: SemiringMonomial, right: readonly SemiringMonomial[]): { items: SemiringMonomial[]; proof: Proof } => {
    if (right.length === 1) {
      const merged = mergeMonomial(left, right[0]!);
      return { items: [merged.item], proof: merged.proof };
    }
    const leftTerm = productTerm(left.factors);
    const rightHead = productTerm(right[0]!.factors);
    const rightTail = additiveTerm(right.slice(1));
    const head = mergeMonomial(left, right[0]!);
    const tail = expandRight(left, right.slice(1));
    return {
      items: [head.item, ...tail.items],
      proof: calc(
        typed(distributesLeft, [rightHead, rightTail, leftTerm]),
        congr(presentation.add, head.proof, tail.proof),
      ),
    };
  };
  const multiply = (left: readonly SemiringMonomial[], right: readonly SemiringMonomial[]): { items: SemiringMonomial[]; proof: Proof } => {
    if (left.length === 0) {
      const rightTerm = additiveTerm(right);
      return {
        items: [],
        proof: calc(
          typed(mulCommutative, [rightTerm, nat(0)]),
          typed(mulRightZero, [rightTerm]),
        ),
      };
    }
    if (right.length === 0) return {
      items: [], proof: typed(mulRightZero, [additiveTerm(left)]),
    };
    if (left.length === 1) return expandRight(left[0]!, right);
    const leftHead = productTerm(left[0]!.factors);
    const leftTail = additiveTerm(left.slice(1));
    const rightTerm = additiveTerm(right);
    const head = expandRight(left[0]!, right);
    const tail = multiply(left.slice(1), right);
    return {
      items: [...head.items, ...tail.items],
      proof: calc(
        typed(distributesRight, [leftTail, rightTerm, leftHead]),
        congr(presentation.add, head.proof, tail.proof),
        appendAdditive(head.items, tail.items),
      ),
    };
  };
  const normalize = (term: Term): { items: SemiringMonomial[]; term: Term; proof: Proof } => {
    // Zero is the empty sum.
    if (term.tag === "nat" && term.value === "0") {
      return { items: [], term: nat(0), proof: refl(term) };
    }
    // One is the empty product.  This matters as soon
    // as successor is expanded inside a larger polynomial.
    if (term.tag === "nat" && term.value === "1") {
      const items = [{ factors: [] }];
      return { items, term: nat(1), proof: refl(term) };
    }
    // A numeral is a monomial whose only factor is its coefficient. Numerals
    // sort first inside a product and adjacent coefficients collapse by a
    // computation certificate, so 2 * a and a + a share the normal form 2 * a.
    // Nat successor is polynomial addition by one.  Treating succ(k) as an
    // opaque atom made ring miss equalities generated by quotient arithmetic.
    if (term.tag === "app" && term.fn === presentation.successor && term.args.length === 1) {
      const argument = term.args[0]!;
      const inner = normalize(argument);
      const oneItems: SemiringMonomial[] = [{ factors: [] }];
      const combined = [...inner.items, ...oneItems];
      const sorted = sortPolynomial(combined);
      const proof = calc(
        symm(typed(addRightOne, [argument])),
        congr(presentation.add, inner.proof, refl(nat(1))),
        combineAdditive(inner.items, oneItems),
        sorted.proof,
      );
      return { items: sorted.items, term: additiveTerm(sorted.items), proof };
    }
    if (term.tag === "app" && term.args.length === 2 && term.fn === presentation.add) {
      const left = normalize(term.args[0]!);
      const right = normalize(term.args[1]!);
      const combined = [...left.items, ...right.items];
      const sorted = sortPolynomial(combined);
      const proof = calc(
        congr(presentation.add, left.proof, right.proof),
        combineAdditive(left.items, right.items),
        sorted.proof,
      );
      return { items: sorted.items, term: additiveTerm(sorted.items), proof };
    }
    if (term.tag === "app" && term.args.length === 2 && term.fn === presentation.mul) {
      const left = normalize(term.args[0]!);
      const right = normalize(term.args[1]!);
      const expanded = multiply(left.items, right.items);
      const sorted = sortPolynomial(expanded.items);
      const proof = calc(
        congr(presentation.mul, left.proof, right.proof), expanded.proof, sorted.proof,
      );
      return { items: sorted.items, term: additiveTerm(sorted.items), proof };
    }
    // A power with a literal exponent is its product: a ^ 2 is a * a.
    if (term.tag === "app" && term.args.length > 0) {
      const power = expandLiteralPower(kernel, term, assumptions, refinements);
      if (power && (power.term.tag === "nat" || (power.term.tag === "app" && power.term.fn === presentation.mul))) {
        const inner = normalize(power.term);
        return { items: inner.items, term: inner.term, proof: calc(power.proof, inner.proof) };
      }
    }
    // An atom's arguments are normalized too, so f(n + n) and f(2 * n) are
    // the same atom; an argument that is not a natural number is kept as is.
    if (term.tag === "app" && term.args.length > 0) {
      const arguments_: Term[] = [];
      const proofs: Proof[] = [];
      let changed = false;
      for (const argument of term.args) {
        let result: { term: Term; proof: Proof } | undefined;
        try { result = normalize(argument); }
        catch (error) { if (!(error instanceof SurfaceError)) throw error; }
        if (result && !termEquals(result.term, argument)) { changed = true; arguments_.push(result.term); proofs.push(result.proof); }
        else { arguments_.push(argument); proofs.push(refl(argument)); }
      }
      if (changed) {
        const rebuilt = app(term.fn, ...arguments_);
        return { items: [{ factors: [rebuilt] }], term: rebuilt, proof: congr(term.fn, ...proofs) };
      }
    }
    const items = [{ factors: [term] }];
    return { items, term, proof: refl(term) };
  };
  const normalized = normalize(source);
  return { term: normalized.term, proof: normalized.proof, monomials: normalized.items };
}

// Computation certificates replayed in this process, keyed by the closed
// equation. A check of a module repeated in one process, as the Workbench
// and `serve` loops do, reuses the certificate instead of evaluating the
// terms again to build it; the kernel still replays every certificate it
// admits, so a stale entry fails that replay and is rebuilt. Nothing is
// persisted.
export const computationCertificates = new Map<string, readonly string[]>();
export const COMPUTATION_CERTIFICATE_CACHE = 512;

export function cachedComputation(kernel: Kernel, left: Term, right: Term): {
  readonly proof: Proof; readonly key: string; readonly reused: boolean;
} {
  const key = formulaCanonical(eq(left, right));
  const cached = computationCertificates.get(key);
  if (cached) return { proof: compute(left, right, cached), key, reused: true };
  const proof = kernel.proveComputation(left, right);
  if (proof.rule === "compute") {
    if (computationCertificates.size >= COMPUTATION_CERTIFICATE_CACHE) {
      computationCertificates.delete(computationCertificates.keys().next().value!);
    }
    computationCertificates.set(key, proof.definitions);
  }
  return { proof, key, reused: false };
}

/**
 * A closed natural-number order goal for `compute`: `a < b`, `a ≤ b`, or
 * `a ≠ b` with both sides evaluable. The sides are evaluated natively and
 * the gap between them is the witness of the order's definition; a false
 * comparison is reported with the two values.
 */
export function closedNaturalOrder(kernel: Kernel, goal: Formula, line: number, scope: SurfaceScope): {
  readonly relation: "less" | "lessEqual" | "notEqual";
  readonly less: string;
  readonly left: Term;
  readonly right: Term;
  readonly leftSmaller: boolean;
  readonly gap: bigint;
} | undefined {
  // The order predicates of the naturals, from the core library.
  const less = resolveOptional("Less", scope, candidate => kernel.predicates.get(candidate) === 2);
  const lessEqual = resolveOptional("LessEqual", scope, candidate => kernel.predicates.get(candidate) === 2);
  if (!less || !lessEqual) return undefined;
  let relation: "less" | "lessEqual" | "notEqual";
  let left: Term;
  let right: Term;
  if (goal.tag === "pred" && goal.args.length === 2 && (goal.pred === less || goal.pred === lessEqual)) {
    relation = goal.pred === less ? "less" : "lessEqual";
    [left, right] = goal.args as [Term, Term];
  } else if (goal.tag === "imp" && goal.right.tag === "bottom" && goal.left.tag === "eq") {
    relation = "notEqual";
    ({ left, right } = goal.left);
  } else return undefined;
  if (freeTermVariables(left).size || freeTermVariables(right).size) return undefined;
  const value = (term: Term): bigint => {
    let result: ReturnType<typeof evaluateNative>["value"];
    try { result = evaluateNative(kernel, term).value; }
    catch (error) {
      throw new SurfaceError(line, `compute could not evaluate ${formatTerm(term)}: ${error instanceof Error ? error.message : String(error)}`);
    }
    if (typeof result !== "bigint") throw new SurfaceError(line, `compute: ${formatTerm(term)} does not evaluate to a natural number`);
    return result;
  };
  const a = value(left);
  const b = value(right);
  const holds = relation === "less" ? a < b : relation === "lessEqual" ? a <= b : a !== b;
  if (!holds) throw new SurfaceError(line, `compute: ${formatFormula(goal)} is false; the sides evaluate to ${a} and ${b}`);
  const leftSmaller = a < b;
  const [small, large] = leftSmaller ? [a, b] : [b, a];
  return { relation, less, left, right, leftSmaller,
    gap: relation === "lessEqual" ? b - a : large - small - 1n };
}

/**
 * The term sides of the real comparisons a failed `linarith` reasoned
 * about: the goal's, read through a negation, or every local comparison's
 * when the goal is ⊥.
 */
export function realComparisonSides(
  goal: Formula, facts: readonly Formula[], graphs: { readonly less: Term; readonly le: Term },
): Term[] {
  const sides = (formula: Formula): Term[] => {
    if (formula.tag === "eq") return [formula.left, formula.right];
    if (formula.tag === "pred" && formula.pred === "relates" && formula.args.length === 3 &&
        (termEquals(formula.args[0]!, graphs.less) || termEquals(formula.args[0]!, graphs.le))) {
      return [formula.args[1]!, formula.args[2]!];
    }
    if (formula.tag === "imp" && formula.right.tag === "bottom") return sides(formula.left);
    return [];
  };
  return goal.tag === "bottom" ? facts.flatMap(fact => fact.tag === "eq" ? [] : sides(fact)) : sides(goal);
}

/**
 * The clause an arithmetic failure appends for the atoms whose sort no local
 * fact, binder, or typing rule establishes, empty when there are none.
 */
export function unplacedAtomsClause(atoms: readonly Term[], noun: string, set: string, sort: string): string {
  if (atoms.length === 0) return "";
  const shown = atoms.slice(0, 3).map(atom => formatTerm(atom));
  const names = shown.length === 1 ? shown[0]! : `${shown.slice(0, -1).join(", ")} and ${shown.at(-1)!}`;
  const more = atoms.length > shown.length ? ` (and ${atoms.length - shown.length} more)` : "";
  const example = shown[0]!;
  const binder = atoms[0]!.tag === "var" ? ` a binder (${example} : ${sort}),` : "";
  return `: ${names}${more} ${atoms.length === 1 ? "is" : "are"} not known to be ${noun}; ` +
    `add a fact such as ${example} ∈ ${set},${binder} or a typing rule that places ${atoms.length === 1 ? "it" : "them"}`;
}

export function naturalLinearArithmeticPresentation(
  kernel: Kernel, line: number, scope: SurfaceScope,
): LinearArithmeticPresentation {
  let presentation = linearArithmeticPresentations.get(kernel);
  if (presentation) return presentation;
  const symbol = (name: string, kind: "function" | "predicate"): string => {
    const resolved = resolveOptional(name, scope, candidate =>
      kind === "function" ? kernel.functions.has(candidate) : kernel.predicates.has(candidate));
    if (!resolved) throw new SurfaceError(line, `linear arithmetic requires ${name}`);
    return resolved;
  };
  // The order lemmas live in Grace.Cumulus.Nat.Order; a module that has
  // not imported it is told which import arith needs.
  try {
    presentation = naturalPresentationParts(kernel, line, scope, symbol);
  } catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
    throw new SurfaceError(line, "arithmetic on naturals needs the order of ℕ: add import Grace.Cumulus.Nat.Order " +
      `(or import Grace.Cumulus.Nat); ${error.message.replace(/^line \d+:\s*/u, "")}`);
  }
  linearArithmeticPresentations.set(kernel, presentation);
  return presentation;
}

export function naturalPresentationParts(
  kernel: Kernel, line: number, scope: SurfaceScope, symbol: (name: string, kind: "function" | "predicate") => string,
): LinearArithmeticPresentation {
  return Object.freeze({
    carrier: "Nat",
    add: symbol("add", "function"),
    mul: symbol("mul", "function"),
    successor: symbol("succ", "function"),
    less: symbol("Less", "predicate"),
    lessEqual: symbol("LessEqual", "predicate"),
    strictGap: resolveProof(kernel, "Grace.Cumulus.Nat.Order.Less.gap", line, scope),
    lessEqualReflexive: resolveProof(kernel, "Grace.Core.Nat.Order.LessEqual.reflexive", line, scope),
    lessEqualZero: resolveProof(kernel, "Grace.Core.Nat.Order.LessEqual.zero", line, scope),
    lessEqualAddRight: resolveProof(kernel, "Grace.Core.Nat.Order.LessEqual.add_right", line, scope),
    lessEqualAddLeftCancel: resolveProof(kernel, "Grace.Cumulus.Nat.Order.LessEqual.add_left_cancel", line, scope),
    lessEqualAntisymmetric: resolveProof(kernel, "Grace.Cumulus.Nat.Order.LessEqual.antisymmetric", line, scope),
    lessIrreflexive: resolveProof(kernel, "Grace.Cumulus.Nat.Order.Less.irreflexive", line, scope),
    lessTransitiveLessEqual: resolveProof(kernel, "Grace.Cumulus.Nat.Order.Less.transitive_LessEqual", line, scope),
    lessOfNotLessEqual: resolveProof(kernel, "Grace.Cumulus.Nat.Order.Less.of_not_LessEqual", line, scope),
    lessEqualOfNotLess: resolveProof(kernel, "Grace.Cumulus.Nat.Order.LessEqual.of_not_Less", line, scope),
    addLessLess: resolveProof(kernel, "Grace.Cumulus.Nat.Order.Less.add", line, scope),
    addLessLessEqual: resolveProof(kernel, "Grace.Cumulus.Nat.Order.Less.add_LessEqual", line, scope),
    addLessEqualLess: resolveProof(kernel, "Grace.Cumulus.Nat.Order.LessEqual.add_Less", line, scope),
    addLessEqualLessEqual: resolveProof(kernel, "Grace.Cumulus.Nat.Order.LessEqual.add", line, scope),
  });
}
