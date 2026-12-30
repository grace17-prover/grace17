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
import { ringPrograms } from "./state.ts";
import type { SourceLine } from "./syntax.ts";
import { substituteManyTerm } from "./structures.ts";
import { splitTacticLine } from "./theorems.ts";
import type { TacticGoal } from "./theorems.ts";
import { elaborateTacticTheorem } from "./tactic-engine.ts";
import { goalDisplayOptions, proveCarrierMembership } from "./tactic-support.ts";
import { resolveOptional, resolveRules, scopeVisibility, visibleInfixNotationGroups, visibleInstanceNames } from "./resolution.ts";
import { boundedCarrierType } from "./binders.ts";
import { matchImplicitTerm } from "./sorts.ts";

export function preparedRingRules(kernel: Kernel, line: number, scope: SurfaceScope): PreparedRewrites {
  let rules = ringPrograms.get(kernel);
  if (rules) return rules;
  rules = prepareRewrites(kernel, resolveRules(kernel, [
    "Grace.Core.Nat.Algebra.add.right_unit",
    "Grace.Core.Nat.Algebra.mul.right_zero",
    "Grace.Core.Nat.Algebra.mul.left_unit",
    "Grace.Core.Nat.Algebra.mul.right_unit",
    "Grace.Core.Nat.Algebra.mul.commutative",
    "Grace.Core.Nat.Algebra.mul.distributes_right",
    "Grace.Core.Nat.Algebra.mul.distributes_left",
    "Grace.Core.Nat.Algebra.mul.associative",
    "Grace.Cumulus.Nat.Core.add.four_shuffle",
  ], line, scope));
  ringPrograms.set(kernel, rules);
  return rules;
}

/** Constant membership from an already checked local ring certificate.
 * Tau cannot infer operation parameters absent from the membership conclusion.
 * Inspect only local evidence, with fixed projections and no recursive search.
 */
/**
 * `m ∈ n` for literal naturals with m < n, decided by simplification with
 * the successor membership laws of the ordinals, as the library proves
 * `2 ∈ 5`; undefined when the goal is not of that shape or the laws are
 * not loaded.
 */
/**
 * The scaled equations of a `linear_combination` expression: the top-level
 * sum of pieces `c * h`, `h`, and `-h`, with a parenthesized combination
 * distributed, so `c * (h₁ - h₂)` is `c * h₁ - c * h₂` and a coefficient
 * inside the parentheses multiplies with the one outside.
 */
export function linearCombinationPieces(expression: string, line: number): { readonly text: string; readonly negative: boolean }[] {
  const pieces: { text: string; negative: boolean }[] = [];
  const collect = (text: string, negated: boolean, coefficient: string | undefined): void => {
    let depth = 0;
    let start = 0;
    let negative = negated;
    if (text.startsWith("+") || text.startsWith("-")) {
      if (text[0] === "-") negative = !negative;
      start = 1;
    }
    const piece = (slice: string, sign: boolean): void => {
      const item = slice.trim();
      if (!item) throw new SurfaceError(line, "malformed linear combination");
      // A piece ending in a parenthesized group is a combination under a
      // coefficient, or a bare group; its matching parenthesis is found
      // from the end, and the group is distributed.
      if (item.endsWith(")")) {
        let level = 0;
        let open = -1;
        for (let index = item.length - 1; index >= 0; index -= 1) {
          if (item[index] === ")") level += 1;
          else if (item[index] === "(") { level -= 1; if (level === 0) { open = index; break; } }
        }
        if (open >= 0) {
          const prefix = item.slice(0, open).trim();
          const inner = item.slice(open + 1, -1).trim();
          if (prefix === "") { collect(inner, sign, coefficient); return; }
          if (prefix.endsWith("*")) {
            const factor = prefix.slice(0, -1).trim();
            collect(inner, sign, coefficient === undefined ? `(${factor})` : `${coefficient} * (${factor})`);
            return;
          }
        }
      }
      pieces.push({ text: coefficient === undefined ? item : `${coefficient} * ${item}`, negative: sign });
    };
    for (let index = start; index < text.length; index += 1) {
      const character = text[index]!;
      if (character === "(") depth += 1;
      else if (character === ")") depth -= 1;
      else if (depth === 0 && (character === "+" || character === "-")) {
        piece(text.slice(start, index), negative);
        negative = negated !== (character === "-");
        start = index + 1;
      }
    }
    const last = text.slice(start).trim();
    if (last) piece(last, negative);
  };
  collect(expression, false, undefined);
  return pieces;
}

export function proveNumeralMembership(
  kernel: Kernel, goal: Formula, current: TacticGoal, line: SourceLine, scope: SurfaceScope,
): Proof | undefined {
  if (goal.tag !== "pred" || goal.pred !== "in" || goal.args.length !== 2) return undefined;
  const member = naturalValue(goal.args[0]!);
  const bound = naturalValue(goal.args[1]!);
  if (member === undefined || bound === undefined || member >= bound) return undefined;
  const laws = ["next.natural", "next.membership"].map(name =>
    resolveOptional(name, scope, candidate => kernel.theorems.has(candidate)) ??
    [...kernel.theorems.keys()].find(candidate => candidate.endsWith(`.${name}`)));
  if (laws.some(law => law === undefined)) return undefined;
  const script = [{ number: line.number, text: `simp [${laws.join(", ")}]`, indent: line.indent + 2 }];
  try {
    const nested = elaborateTacticTheorem(kernel, "", [], [], [], goal, script, scope,
      { assumptions: current.assumptions, locals: current.locals, variables: current.variables });
    return nested?.proof;
  } catch {
    return undefined;
  }
}

export function proveRingConstantMembership(kernel: Kernel, goal: Formula,
  assumptions: readonly Formula[], facts: readonly Proof[]): Proof | undefined {
  if (goal.tag !== "pred" || goal.pred !== "in" || goal.args.length !== 2) return undefined;
  const [value, carrier] = goal.args;
  const core = "Grace.Cumulus.Algebra.Ring.Core.";
  const project = (name: string, args: readonly Term[], evidence: Proof): Proof | undefined =>
    kernel.theorems.has(name) ? impElim(at(theorem(name), ...args), evidence) : undefined;
  const candidates = function* () {
    for (const formula of assumptions) yield { formula, proof: assume(formula) };
    for (const proof of facts) yield { formula: kernel.checkProof(proof, assumptions), proof };
  };
  for (const { formula, proof } of candidates()) {
    if (formula.tag !== "pred" || formula.args.length !== 6 ||
        !termEquals(formula.args[0]!, carrier!)) continue;
    const commutative = formula.pred === "Grace.Cumulus.Algebra.Ring.Defs.IsCommRing";
    if (!commutative && formula.pred !== "Grace.Cumulus.Algebra.Foundation.Algebra.IsRing") continue;
    const isZero = termEquals(value!, formula.args[2]!);
    const isOne = termEquals(value!, formula.args[5]!);
    if (!isZero && !isOne) continue;
    const ordinary = commutative ? project(core + "IsCommRing.ring", formula.args, proof) : proof;
    if (!ordinary) continue;
    if (isZero) {
      const result = project(core + "IsRing.zero_in_carrier", formula.args, ordinary);
      if (result) return result;
    }
    if (isOne) {
      const monoid = project(core + "IsRing.multiplicative", formula.args, ordinary);
      const result = monoid && project("Grace.Cumulus.Algebra.Group.Core.IsMonoid.unit_in_carrier",
        [carrier!, formula.args[4]!, formula.args[5]!], monoid);
      if (result) return result;
    }
  }
  return undefined;
}

/** An untrusted polynomial computation accompanied by ordinary ring-law proofs. */
/** Computational budget of the ring normalizer, settable per call as `ring (monomials := 4096)`. */
export interface RingOptions {
  readonly monomials: number;
  /** A proof of a nonzero premise `¬(k = 0)` a field law needs, for a numeral divisor; absent, division stays an atom. */
  readonly nonzero?: (goal: Formula) => Proof | undefined;
  /** Unfold division by any divisor, not only by a numeral, so that `ring` can cancel `t * t⁻¹` where `t ≠ 0` is proved. */
  readonly everyDivisor?: boolean;
}
export const defaultRingOptions: RingOptions = { monomials: 256 };

/**
 * A nonzero premise of a field law, `(8:R) ≠ 0` for the divisor of a
 * quotient, is proved by a local fact of that statement or by `linarith`,
 * which knows the order of the numerals; nothing is assumed.
 */
export function numeralNonzeroProver(kernel: Kernel, current: TacticGoal, line: SourceLine, scope: SurfaceScope): (goal: Formula) => Proof | undefined {
  return goal => {
    const local = [...current.locals.values()].find(item => formulaEquals(item.formula, goal));
    if (local) return local.proof;
    const assumed = current.assumptions.find(item => formulaEquals(item, goal));
    if (assumed) return assume(assumed);
    const script = [{ number: line.number, text: "linarith", indent: line.indent + 2 }].flatMap(splitTacticLine);
    try {
      return elaborateTacticTheorem(kernel, "", [], [], [], goal, script, scope,
        { assumptions: current.assumptions, locals: current.locals, variables: current.variables })?.proof;
    } catch (error) {
      if (error instanceof SurfaceError) return undefined;
      throw error;
    }
  };
}

/** A monomial of the ring normal form: a product of factors, a numeral coefficient first, with a sign. */
export interface RingMonomial { readonly factors: readonly Term[]; readonly negative: boolean }
export type RingSession = NonNullable<ReturnType<typeof prepareCommutativeRing>>;

/**
 * A law of a field read off its statement: `a / b = a * inv(b)` with the
 * quotient on the left, or `b * inv(b) = 1` in either order of the product.
 * The laws are found by shape, so the division, the inverse, and the ring
 * they belong to are never named here; a scope sees the laws its
 * declarations see.
 */
export interface FieldLaw {
  readonly name: string;
  readonly variables: readonly string[];
  readonly variableSet: ReadonlySet<string>;
  readonly left: Term;
  readonly right: Term;
}
export interface FieldLawIndex { readonly division: readonly FieldLaw[]; readonly cancellation: readonly FieldLaw[] }
export const fieldLawIndices = new WeakMap<Kernel, { readonly stamp: number; readonly call2: string; readonly index: FieldLawIndex }>();
export function fieldLawIndex(kernel: Kernel, call2: string): FieldLawIndex {
  const cached = fieldLawIndices.get(kernel);
  if (cached && cached.stamp === kernel.theorems.size && cached.call2 === call2) return cached.index;
  const division: FieldLaw[] = [];
  const cancellation: FieldLaw[] = [];
  for (const [name, statement] of kernel.theorems) {
    let formula: Formula = statement;
    const variables: string[] = [];
    while (formula.tag === "forall") { variables.push(formula.variable); formula = formula.body; }
    while (formula.tag === "imp") formula = formula.right;
    if (formula.tag !== "eq") continue;
    const { left, right } = formula;
    if (left.tag !== "app" || left.fn !== call2 || left.args.length !== 3) continue;
    const bound = (term: Term): boolean => term.tag === "var" && variables.includes(term.name);
    const mentions = (term: Term, variable: Term): boolean => variable.tag === "var" && freeTermVariables(term).has(variable.name);
    const [x, y] = [left.args[1]!, left.args[2]!];
    const law: FieldLaw = { name, variables, variableSet: new Set(variables), left, right };
    if (bound(x) && bound(y) && !termEquals(x, y) && right.tag === "app" && right.fn === call2 && right.args.length === 3 &&
        !termEquals(right.args[0]!, left.args[0]!) && termEquals(right.args[1]!, x) &&
        right.args[2]!.tag === "app" && mentions(right.args[2]!, y) && !mentions(right.args[2]!, x)) {
      division.push(law);
    } else if ((bound(y) && x.tag === "app" && mentions(x, y)) || (bound(x) && y.tag === "app" && mentions(y, x))) {
      cancellation.push(law);
    }
  }
  const index = { division, cancellation };
  fieldLawIndices.set(kernel, { stamp: kernel.theorems.size, call2, index });
  return index;
}

/**
 * The laws that a product of nonzero factors is nonzero, read off their
 * statements: `… → ¬(x * y = 0)` with the product of two bound variables
 * on the left, whatever the premises. Found by shape, as the field laws
 * are; each use is checked by the kernel.
 */
export const nonzeroLawIndices = new WeakMap<Kernel, { readonly stamp: number; readonly call2: string; readonly laws: readonly FieldLaw[] }>();
export function nonzeroLawIndex(kernel: Kernel, call2: string): readonly FieldLaw[] {
  const cached = nonzeroLawIndices.get(kernel);
  if (cached && cached.stamp === kernel.theorems.size && cached.call2 === call2) return cached.laws;
  const laws: FieldLaw[] = [];
  for (const [name, statement] of kernel.theorems) {
    let formula: Formula = statement;
    const variables: string[] = [];
    while (formula.tag === "forall") { variables.push(formula.variable); formula = formula.body; }
    while (formula.tag === "imp" && formula.right.tag !== "bottom") formula = formula.right;
    if (formula.tag !== "imp" || formula.right.tag !== "bottom" || formula.left.tag !== "eq") continue;
    const { left, right } = formula.left;
    if (left.tag !== "app" || left.fn !== call2 || left.args.length !== 3) continue;
    const [x, y] = [left.args[1]!, left.args[2]!];
    if (x.tag !== "var" || y.tag !== "var" || x.name === y.name || !variables.includes(x.name) || !variables.includes(y.name)) continue;
    if (freeTermVariables(right).size > 0) continue;
    laws.push({ name, variables, variableSet: new Set(variables), left, right });
  }
  nonzeroLawIndices.set(kernel, { stamp: kernel.theorems.size, call2, laws });
  return laws;
}

/**
 * Close `left = right` from a combination of equations, as
 * `linear_combination` does: the right side plus the difference of the
 * combination's sides normalizes to the left side, and the combination's
 * equation substitutes that difference away.
 */
export function closeByRingCombination(
  kernel: Kernel, session: RingSession, left: Term, right: Term, combined: Proof, assumptions: readonly Formula[],
): Proof | undefined {
  const ops = session.operations;
  const plus = (a: Term, b: Term): Term => app(ops.call2, ops.add, a, b);
  const minus = (a: Term): Term => app(ops.call1, ops.neg, a);
  const equation = kernel.checkProof(combined, assumptions);
  if (equation.tag !== "eq") return undefined;
  const corrected = plus(right, plus(equation.left, minus(equation.right)));
  const normalized = session.normalize([left, corrected]);
  if (!normalized || !termEquals(normalized[0]!.term, normalized[1]!.term)) return undefined;
  const substitution = congr(ops.call2, refl(ops.add), refl(right),
    congr(ops.call2, refl(ops.add), combined, refl(minus(equation.right))));
  return calc(normalized[0]!.proof, symm(normalized[1]!.proof), substitution, session.cancelDifference(right, equation.right));
}

/**
 * The combination of cancellation laws `k * k⁻¹ = 1` under which
 * `left = right` is a ring identity, when the normal form of `left - right`
 * mentions the inverses of numeral literals that division introduced. Each
 * monomial `c · k⁻¹ · m` whose coefficient `k` divides is `(c / k) · m`
 * plus `(c / k) · m · (k · k⁻¹ - 1)`, and the difference is an identity when
 * what remains cancels. When a coefficient does not divide, the difference
 * is scaled by the product `M` of the divisors' powers, which every
 * coefficient then divides, and the scaling is undone with the same laws:
 * `d = Π k⁻¹ · M · d + (1 - Π (k · k⁻¹)) · d`, the second term telescoping
 * into the laws. The result is the equation `Σ cᵢ · (kᵢ · kᵢ⁻¹) = Σ cᵢ · 1`
 * that `closeByRingCombination` substitutes; undefined when no inverse
 * occurs, when a cancellation law is not established, or when the identity
 * does not hold.
 */
export function numeralInverseCombination(
  kernel: Kernel, session: RingSession, assumptions: readonly Formula[], left: Term, right: Term,
): Proof | undefined {
  const ops = session.operations;
  const inverses = session.numeralInverses;
  const plus = (a: Term, b: Term): Term => app(ops.call2, ops.add, a, b);
  const times = (a: Term, b: Term): Term => app(ops.call2, ops.mul, a, b);
  const minus = (a: Term): Term => app(ops.call1, ops.neg, a);
  const polynomial = (terms: readonly Term[]): Term => terms.length ? terms.reduce((a, b) => plus(a, b)) : session.ring.zero;
  const difference = plus(left, minus(right));
  let normalized: readonly { readonly items: readonly RingMonomial[] }[] | undefined;
  try { normalized = session.normalize([difference]); } catch { return undefined; }
  if (!normalized) return undefined;
  const exponents = new Map<bigint, number>();
  const monomials = normalized[0]!.items.map(item => {
    const counts = new Map<bigint, number>();
    const rest: Term[] = [];
    for (const factor of inverses.body(item)) {
      const value = inverses.numeral(factor);
      if (value === undefined) rest.push(factor);
      else counts.set(value, (counts.get(value) ?? 0) + 1);
    }
    for (const [value, count] of counts) exponents.set(value, Math.max(exponents.get(value) ?? 0, count));
    return { coefficient: inverses.coefficient(item), negative: item.negative, counts, rest };
  });
  if (exponents.size === 0) return undefined;
  const divisors = [...exponents.keys()].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  const pairs = new Map(divisors.map(value => [value, inverses.of(value)] as const));
  if ([...pairs.values()].some(pair => pair === undefined)) return undefined;
  interface Cofactor { readonly coefficient: bigint; readonly body: readonly Term[]; readonly negative: boolean }
  const inverseFactors = (counts: ReadonlyMap<bigint, number>): Term[] =>
    divisors.flatMap(value => Array.from({ length: counts.get(value) ?? 0 }, () => pairs.get(value)!.inverse));
  const reduce = (scale: bigint): Map<bigint, Cofactor[]> | undefined => {
    const cofactors = new Map<bigint, Cofactor[]>();
    const residual = new Map<string, bigint>();
    for (const monomial of monomials) {
      let coefficient = monomial.coefficient * scale;
      const counts = new Map(monomial.counts);
      for (const value of divisors) {
        for (let step = counts.get(value) ?? 0; step > 0; step -= 1) {
          if (coefficient % value !== 0n) return undefined;
          coefficient /= value;
          counts.set(value, step - 1);
          const body = [...monomial.rest, ...inverseFactors(counts)];
          const bucket = cofactors.get(value) ?? [];
          bucket.push({ coefficient, body, negative: monomial.negative });
          cofactors.set(value, bucket);
        }
      }
      const key = monomial.rest.map(termCanonical).join("\u0000");
      residual.set(key, (residual.get(key) ?? 0n) + (monomial.negative ? -coefficient : coefficient));
    }
    if ([...residual.values()].some(value => value !== 0n)) return undefined;
    return cofactors;
  };
  let cofactors = reduce(1n);
  const scaled = cofactors === undefined;
  if (!cofactors) {
    const scale = divisors.reduce((product, value) => product * value ** BigInt(exponents.get(value)!), 1n);
    cofactors = reduce(scale);
    if (!cofactors) return undefined;
  }
  const laws = new Map<bigint, Proof>();
  for (const value of divisors) {
    const law = inverses.cancellation(value);
    if (!law) return undefined;
    laws.set(value, law);
  }
  const inverseProduct = divisors
    .flatMap(value => Array.from({ length: exponents.get(value)! }, () => pairs.get(value)!.inverse))
    .reduce((a, b) => times(a, b));
  let prefix: Term = session.ring.one;
  const pieces: Proof[] = [];
  for (const value of divisors) {
    const pair = pairs.get(value)!;
    const base = polynomial((cofactors.get(value) ?? []).map(item => inverses.monomial(item.coefficient, item.body, item.negative)));
    let coefficient = base;
    if (scaled) {
      const unit = times(pair.divisor, pair.inverse);
      const exponent = exponents.get(value)!;
      const powers: Term[] = [];
      let power: Term = session.ring.one;
      for (let step = 0; step < exponent; step += 1) { powers.push(power); power = times(power, unit); }
      coefficient = plus(times(inverseProduct, base), minus(times(difference, times(prefix, polynomial(powers)))));
      prefix = times(prefix, power);
    }
    pieces.push(congr(ops.call2, refl(ops.mul), refl(coefficient), laws.get(value)!));
  }
  return pieces.reduce((a, b) => congr(ops.call2, refl(ops.add), a, b));
}

/**
 * The combination of cancellation laws `tᵢ * uᵢ = 1`, uᵢ the inverse of a
 * term tᵢ proved nonzero, under which `left = right` is a ring identity:
 * the denominators are cleared. Write d = left − right, whose monomials are
 * m · Π uᵢ^kᵢ with m free of the inverses, eᵢ the largest kᵢ, aᵢ = tᵢ · uᵢ,
 * and P = Σ m · Π tᵢ^(eᵢ−kᵢ), the numerator d · Π tᵢ^eᵢ once every aᵢ is 1.
 * With Gᵢ(k) = (Σ_{s<kᵢ} aᵢ^s) · Π_{j>i} aⱼ^kⱼ, so that Π aⱼ^kⱼ − 1 =
 * Σᵢ Gᵢ(k) · (aᵢ − 1), the cofactors
 * gᵢ = −d · Gᵢ(e) + Π uⱼ^eⱼ · Σ m · Π tⱼ^(eⱼ−kⱼ) · Gᵢ(k)
 * make d − Σ gᵢ · (aᵢ − 1) = Π uⱼ^eⱼ · P, which the normalizer reads as 0
 * exactly when P is 0. Returns the equation Σ gᵢ · aᵢ = Σ gᵢ · 1 for
 * `closeByRingCombination`, or the numerator's normal form when it is not
 * zero, or undefined when no inverse of a nonzero term occurs.
 */
/**
 * `ring` across division by terms: a session that unfolds every division
 * and proves each divisor nonzero (from a fact, by `linarith`, or by the
 * product and power laws), then the cleared-denominator combination. The
 * note says which divisor was not proved nonzero, or what the cleared
 * difference is when it is not zero.
 */
export function closeByClearingDenominators(
  kernel: Kernel, current: TacticGoal, line: SourceLine, scope: SurfaceScope, options: RingOptions,
): { readonly proof?: Proof; readonly note?: string } {
  const goal = current.goal;
  if (goal.tag !== "eq") return {};
  let session: RingSession | undefined;
  try {
    session = prepareCommutativeRing(kernel, [goal.left, goal.right], current.assumptions,
      [...current.locals.values()].map(item => item.proof), scope, line.number,
      { ...options, monomials: Math.max(options.monomials, 4096), everyDivisor: true,
        nonzero: numeralNonzeroProver(kernel, current, line, scope) });
  } catch (error) {
    if (error instanceof SurfaceError) return {};
    throw error;
  }
  if (!session) return {};
  try {
    const sides = session.normalize([goal.left, goal.right]);
    if (sides && termEquals(sides[0]!.term, sides[1]!.term)) return { proof: calc(sides[0]!.proof, symm(sides[1]!.proof)) };
    const result = fieldCombination(session, goal.left, goal.right);
    if (!result) return {};
    if ("numerator" in result) {
      const display = goalDisplayOptions(kernel, scope, [...current.locals.values()].map(item => item.formula), [goal]);
      if (result.unproved.length) {
        return { note: `; ring could not prove ${result.unproved.map(term => `${formatTerm(term, display)} ≠ 0`).join(", ")
        }, so it does not clear that division (state it as a fact)` };
      }
      return { note: `; with the denominators cleared the difference is ${formatTerm(result.numerator, display)}, not 0` };
    }
    const closed = closeByRingCombination(kernel, session, goal.left, goal.right, result.combination, current.assumptions);
    return closed ? { proof: closed } : {};
  } catch (error) {
    if (error instanceof SurfaceError) return {};
    throw error;
  }
}

export function termOccurs(term: Term, sought: Term): boolean {
  return termEquals(term, sought) || (term.tag === "app" && term.args.some(argument => termOccurs(argument, sought)));
}

export function fieldCombination(
  session: RingSession, left: Term, right: Term,
): { readonly combination: Proof } | { readonly numerator: Term; readonly unproved: readonly Term[] } | undefined {
  const ops = session.operations;
  const inverses = session.numeralInverses;
  const plus = (a: Term, b: Term): Term => app(ops.call2, ops.add, a, b);
  const times = (a: Term, b: Term): Term => app(ops.call2, ops.mul, a, b);
  const minus = (a: Term): Term => app(ops.call1, ops.neg, a);
  const one = session.ring.one;
  const sum = (terms: readonly Term[]): Term => terms.length ? terms.reduce((a, b) => plus(a, b)) : session.ring.zero;
  const product = (terms: readonly Term[]): Term => terms.length ? terms.reduce((a, b) => times(a, b)) : one;
  const power = (term: Term, exponent: number): Term[] => Array.from({ length: exponent }, () => term);
  const difference = plus(left, minus(right));
  let normalized: readonly { readonly items: readonly RingMonomial[] }[] | undefined;
  try { normalized = session.normalize([difference]); } catch { return undefined; }
  if (!normalized) return undefined;
  interface Inverse { readonly atom: Term; readonly divisor: Term; readonly law: Proof; readonly unit: Term; exponent: number }
  const found: Inverse[] = [];
  const unproved: Term[] = [];
  const indexOf = new Map<string, number>();
  const seen = new Set<string>();
  const monomials = normalized[0]!.items.map(item => {
    const counts: number[] = [];
    const rest: Term[] = [];
    for (const factor of inverses.body(item)) {
      const key = termCanonical(factor);
      if (!seen.has(key)) {
        seen.add(key);
        const law = inverses.inverseLaw(factor);
        if (law?.proof) {
          indexOf.set(key, found.length);
          found.push({ atom: factor, divisor: law.divisor, law: law.proof, unit: times(law.divisor, factor), exponent: 0 });
        } else if (law) {
          unproved.push(law.divisor);
        }
      }
      const index = indexOf.get(key);
      if (index === undefined) rest.push(factor);
      else counts[index] = (counts[index] ?? 0) + 1;
    }
    return { term: inverses.monomial(inverses.coefficient(item), rest, item.negative), counts };
  });
  if (found.length === 0) return unproved.length ? { numerator: difference, unproved } : undefined;
  // A divisor that itself holds an inverse is not cleared by this scaling.
  if (found.some(item => found.some(other => termOccurs(item.divisor, other.atom)))) return undefined;
  for (const monomial of monomials) {
    found.forEach((item, index) => { item.exponent = Math.max(item.exponent, monomial.counts[index] ?? 0); });
  }
  const exponentOf = (counts: readonly number[], index: number): number => counts[index] ?? 0;
  const numerator = sum(monomials.map(monomial => product([monomial.term,
    ...found.flatMap((item, index) => power(item.divisor, item.exponent - exponentOf(monomial.counts, index)))])));
  let numeratorNormal: readonly { readonly term: Term; readonly items: readonly RingMonomial[] }[] | undefined;
  try { numeratorNormal = session.normalize([numerator]); } catch { return undefined; }
  if (!numeratorNormal) return undefined;
  if (numeratorNormal[0]!.items.length > 0) return { numerator: numeratorNormal[0]!.term, unproved };
  const telescope = (counts: readonly number[], index: number): Term | undefined => {
    const exponent = exponentOf(counts, index);
    if (exponent === 0) return undefined;
    const unit = found[index]!.unit;
    const geometric = sum(Array.from({ length: exponent }, (_, step) => product(power(unit, step))));
    return product([geometric, ...found.slice(index + 1).flatMap((item, later) => power(item.unit, exponentOf(counts, index + 1 + later)))]);
  };
  const exponents = found.map(item => item.exponent);
  const inverseProduct = product(found.flatMap(item => power(item.atom, item.exponent)));
  const pieces: Proof[] = [];
  found.forEach((item, index) => {
    const whole = telescope(exponents, index);
    const parts = monomials.flatMap(monomial => {
      const piece = telescope(monomial.counts, index);
      return piece ? [product([monomial.term,
        ...found.flatMap((other, at) => power(other.divisor, other.exponent - exponentOf(monomial.counts, at))), piece])] : [];
    });
    const terms: Term[] = [];
    if (whole) terms.push(minus(times(difference, whole)));
    if (parts.length) terms.push(times(inverseProduct, sum(parts)));
    if (!terms.length) return;
    pieces.push(congr(ops.call2, refl(ops.mul), refl(sum(terms)), item.law));
  });
  if (!pieces.length) return undefined;
  return { combination: pieces.reduce((a, b) => congr(ops.call2, refl(ops.add), a, b)) };
}

/**
 * How far the ring certificate opens defining bodies to find the operations
 * of a goal: the body of a symbol applied in the goal, at the goal's
 * arguments, and the bodies of the symbols in it. Two levels reach a
 * power's recursion through the definition that names it,
 * Ring.pow(R, x, n) := monoidPow(Ring.mul(R), Ring.one(R), x, n), which is
 * as far as the normalizer itself opens a term before it is an atom.
 */
export const DEFINING_BODY_LEVELS = 2;

/**
 * The defining bodies of the function symbol of a term, at the term's
 * arguments: the body of an explicit definition, or the right side of each
 * equation of a recursive function, with the arguments substituted for the
 * parameters the patterns bind outright. A variable bound inside a
 * constructor pattern, the n of succ(n), is renamed so that it captures
 * nothing of the goal. Untrusted: the bodies only propose operations, and
 * every operation is confirmed by the instance search.
 */
export function definingBodies(kernel: Kernel, term: Term): Term[] {
  if (term.tag !== "app") return [];
  const explicit = kernel.functionBodies.get(term.fn);
  if (explicit) {
    if (explicit.parameters.length !== term.args.length) return [];
    return [substituteManyTerm(explicit.body,
      new Map(explicit.parameters.map((name, index) => [name, term.args[index]!])))];
  }
  const recursive = kernel.recursiveFunctions.get(term.fn);
  if (!recursive) return [];
  return recursive.equations.flatMap(equation => {
    if (equation.patterns.length !== term.args.length) return [];
    const substitution = new Map<string, Term>();
    const rename = (pattern: Pattern): void => {
      if (pattern.tag === "bind") substitution.set(pattern.name, v(`__defining_${pattern.name}`));
      else pattern.args.forEach(rename);
    };
    equation.patterns.forEach((pattern, index) => {
      if (pattern.tag === "bind") substitution.set(pattern.name, term.args[index]!);
      else rename(pattern);
    });
    return [substituteManyTerm(equation.body, substitution)];
  });
}

export function normalizeCommutativeRing(kernel: Kernel, terms: readonly Term[],
  assumptions: readonly Formula[], facts: readonly Proof[], scope: SurfaceScope, line: number,
  options: RingOptions = defaultRingOptions,
): readonly { term: Term; proof: Proof }[] | undefined {
  return prepareCommutativeRing(kernel, terms, assumptions, facts, scope, line, options)?.normalize(terms);
}

// All caches belong to this one fixed kernel/context/carrier. No evidence is
// retained across tactic invocations or changes to assumptions.
export function prepareCommutativeRing(kernel: Kernel, terms: readonly Term[],
  assumptions: readonly Formula[], facts: readonly Proof[], scope: SurfaceScope, line: number,
  options: RingOptions = defaultRingOptions) {
  // The six-place IsCommRing over separate pieces; the bundled CommRing(R)
  // of a ring structure reaches this path through the instance
  // CommRing.parts, which reads the pieces off the projections.
  const className = resolveOptional("IsCommRing", scope, candidate => kernel.predicates.get(candidate) === 6) ??
    [...kernel.predicates.keys()].find(name => name.endsWith(".IsCommRing") && kernel.predicates.get(name) === 6);
  if (!className) return undefined;
  // A locally constructed ring (for example a polynomial or quotient ring)
  // is checked evidence just like a structure hypothesis. Keep it in this
  // tactic's context-local instance index; do not register it globally.
  const visibility = scopeVisibility(kernel, scope);
  const instances = prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope), assumptions, facts, {}, visibility);
  // A checked `.notation` equation may present an operation through a value
  // function instead of a definitionally equal graph application. Look up only
  // the alias being used; never search the theorem database for rewrites.
  interface NotationBridge { name: string; operation: Term; arity: number }
  const notationBridges = new Map<string, NotationBridge | undefined>();
  const notationBridge = (fn: string): NotationBridge | undefined => {
    if (notationBridges.has(fn)) return notationBridges.get(fn);
    notationBridges.set(fn, undefined);
    const short = `${fn.split(".").at(-1)}.notation`;
    const name = resolveOptional(short, scope, name => kernel.theorems.has(name));
    if (!name) return undefined;
    let statement = kernel.theorems.get(name)!;
    const variables: string[] = [];
    while (statement.tag === "forall") { variables.push(statement.variable); statement = statement.body; }
    while (statement.tag === "imp") statement = statement.right;
    if (statement.tag !== "eq") return undefined;
    for (const [alias, graph] of [[statement.left, statement.right], [statement.right, statement.left]]) {
      if (alias!.tag !== "app" || alias!.fn !== fn || alias!.args.length !== variables.length ||
          !alias!.args.every((arg, i) => arg.tag === "var" && arg.name === variables[i]) ||
          graph!.tag !== "app" || !(graph!.fn.endsWith(".Algebra.call2") || graph!.fn === "apply") ||
          graph!.args.length !== variables.length + 1 || !graph!.args[0] ||
          freeTermVariables(graph!.args[0]).size ||
          !graph!.args.slice(1).every((arg, i) => arg.tag === "var" && arg.name === variables[i])) continue;
      const result = { name, operation: graph!.args[0], arity: variables.length };
      notationBridges.set(fn, result);
      return result;
    }
    return undefined;
  };
  const operations: Term[] = [];
  const seenOperations = new Set<string>();
  // Prefer the shallowest polynomial operations across all goal/equation
  // roots. A depth-first walk of f(-x) = -f(x) would pick the source ring
  // hidden inside f's argument before the target ring governing the equality.
  // Keep deeper operations as fallbacks; this is a linear traversal and does
  // not add proof search or retain evidence across contexts.
  // A defined operation names its ring only through its body: Ring.sub(R, a, b)
  // is call2(Ring.add(R), a, apply(Ring.neg(R), b)), a numeral R[k] is a sum
  // of ones under Ring.add(R), and Ring.pow(R, x, k) is a monoid power under
  // Ring.mul(R). The body of a function symbol applied in the goal is read at
  // the goal's arguments, and the symbols of that body once more, so that a
  // power's defining equations are reached through the definition that
  // names them; the terms so opened come after the goal's own, as deeper
  // operations do. This is the opening the normalizer performs when it
  // expands the term, so the ring the operations select is the ring the
  // certificate is built in.
  const operationQueue: { readonly term: Term; readonly opened: number }[] = terms.map(term => ({ term, opened: 0 }));
  for (let index = 0; index < operationQueue.length; index++) {
    const { term, opened } = operationQueue[index]!;
    if (term.tag !== "app") continue;
    // An operation graph applied to arguments: call2(op, a, b), or a unary
    // operation applied as a function, op(a), with a variable, constant, or
    // projection graph such as Ring.neg(R). A sequence applied to an index
    // also matches; when no candidate resolves, the alias ranking below
    // still finds the ring.
    if ((term.fn.endsWith(".Algebra.call2") || (term.fn === "apply" && term.args.length === 2 &&
        (term.args[0]!.tag === "var" || term.args[0]!.tag === "app"))) && term.args[0]) {
      const key = termCanonical(term.args[0]);
      if (!seenOperations.has(key)) { seenOperations.add(key); operations.push(term.args[0]); }
    }
    const bridge = notationBridge(term.fn);
    if (bridge && bridge.arity === term.args.length) {
      const key = termCanonical(bridge.operation);
      if (!seenOperations.has(key)) { seenOperations.add(key); operations.push(bridge.operation); }
    }
    operationQueue.push(...term.args.map(argument => ({ term: argument, opened })));
    if (opened < DEFINING_BODY_LEVELS) {
      for (const body of definingBodies(kernel, term)) operationQueue.push({ term: body, opened: opened + 1 });
    }
  }
  // A goal written only with a carrier's own numerals and value functions,
  // as realNumeral(2) = realAddValue(1, 1), names no operation graph; the
  // numeral's bridge theorem `<numeral>.numeral` does, through ringNat.
  if (operations.length === 0) {
    const templates = visibleInfixNotationGroups(kernel, scope, line, "function", "numeral").get("_") ?? [];
    const seen = new Set<string>();
    const seed = (term: Term): void => {
      if (term.tag !== "app") return;
      const template = templates.find(item => item.target === term.fn);
      if (template && !seen.has(term.fn)) {
        seen.add(term.fn);
        let statement = kernel.theorems.get(`${term.fn}.numeral`);
        while (statement?.tag === "forall") statement = statement.body;
        while (statement?.tag === "imp") statement = statement.right;
        if (statement?.tag === "eq" && statement.right.tag === "app" && statement.right.args.length === 4 &&
            statement.right.fn.endsWith(".ringNat")) {
          const key = termCanonical(statement.right.args[0]!);
          if (!seenOperations.has(key)) { seenOperations.add(key); operations.push(statement.right.args[0]!); }
        }
      }
      term.args.forEach(seed);
    };
    terms.forEach(seed);
  }
  if (operations.length === 0 && !terms.some(term => term.tag === "app" &&
      [...(kernel.definitions.get(term.fn)?.properties.values() ?? [])].some(property =>
        /\.Algebra\.call[12]"/.test(JSON.stringify(property))))) return undefined;
  let certificate: Proof | undefined;
  for (const operation of operations) {
    for (const position of [1, 3, 4]) {
      const requested: Array<Term | undefined> = Array(6).fill(undefined);
      requested[position] = operation;
      const found = instances.resolve(className, requested);
      if (found) { certificate = found.proof; break; }
    }
    if (certificate) break;
  }
  if (!certificate) {
    const aliases = new Set<string>();
    const collectAliases = (term: Term): void => {
      if (term.tag !== "app") return;
      if (kernel.definitions.has(term.fn)) aliases.add(term.fn);
      term.args.forEach(collectAliases);
    };
    terms.forEach(collectAliases);
    const ranked = [...visibleInstanceNames(kernel, scope)].flatMap(name => {
      const formula = kernel.theorems.get(name);
      if (formula?.tag !== "pred" || formula.pred !== className || formula.args.length !== 6) return [];
      const symbols = [formula.args[1], formula.args[3], formula.args[4]]
        .filter((item): item is Term & { tag: "app" } => item?.tag === "app" && item.args.length === 0)
        .map(item => `"fn":"${item.fn}"`);
      const score = [...aliases].filter(alias => {
        const record = kernel.definitions.get(alias);
        return record && symbols.some(symbol => JSON.stringify([...record.properties.values()]).includes(symbol));
      }).length;
      return score ? [{ name, score }] : [];
    }).sort((left, right) => right.score - left.score);
    if (ranked.length && (ranked.length === 1 || ranked[0]!.score > ranked[1]!.score))
      certificate = theorem(ranked[0]!.name);
    try {
      certificate ??= instances.resolve(className, Array(6).fill(undefined))?.proof;
    } catch (error) {
      // An unconstrained polynomial must not select an arbitrary carrier.
      // Let the natural-number path handle it if several rings are visible.
      if (!(error instanceof InstanceResolutionError)) throw error;
    }
  }
  if (!certificate) {
    const orderedName = resolveOptional("OrderedRing", scope, candidate => kernel.predicates.get(candidate) === 7);
    const projection = resolveOptional("OrderedRing.comm_ring", scope, candidate => kernel.theorems.has(candidate)) ??
      [...kernel.theorems.keys()].find(name => name.endsWith(".OrderedRing.comm_ring"));
    if (orderedName && projection) {
      const requests: Array<Array<Term | undefined>> = [];
      for (const operation of operations) for (const position of [1, 3, 4]) {
        const requested: Array<Term | undefined> = Array(7).fill(undefined);
        requested[position] = operation;
        requests.push(requested);
      }
      if (operations.length === 0) requests.push(Array(7).fill(undefined));
      for (const requested of requests) {
        const ordered = instances.resolve(orderedName, requested);
        if (!ordered) continue;
        const orderedFormula = kernel.checkProof(ordered.proof, assumptions);
        if (orderedFormula.tag !== "pred" || orderedFormula.args.length !== 7) continue;
        certificate = impElim(at(theorem(projection), ...orderedFormula.args), ordered.proof);
        break;
      }
    }
  }
  // A commutative semiring, ℕ among them, when no ring is: the same
  // normal forms with the semiring's laws, and no negation.
  let semiring = false;
  if (!certificate) {
    const semiringName = resolveOptional("CommSemiring", scope, candidate => kernel.predicates.get(candidate) === 5) ??
      [...kernel.predicates.keys()].find(name => name.endsWith(".CommSemiring") && kernel.predicates.get(name) === 5);
    if (semiringName) {
      for (const operation of operations) {
        for (const position of [1, 3]) {
          const requested: Array<Term | undefined> = Array(5).fill(undefined);
          requested[position] = operation;
          try {
            const found = instances.resolve(semiringName, requested);
            if (found) { certificate = found.proof; break; }
          } catch (error) { if (!(error instanceof InstanceResolutionError)) throw error; }
        }
        if (certificate) break;
      }
      semiring = Boolean(certificate);
    }
  }
  if (!certificate) return undefined;
  const formula = kernel.checkProof(certificate, assumptions);
  if (formula.tag !== "pred" || formula.args.length !== (semiring ? 5 : 6)) return undefined;
  const [carrier, add, zero, neg, mul, one] = semiring
    ? [formula.args[0]!, formula.args[1]!, formula.args[2]!, app("__semiring_has_no_negation"), formula.args[3]!, formula.args[4]!]
    : formula.args as [Term, Term, Term, Term, Term, Term];
  const ringTheoremCache = new Map<string, string | undefined>();
  const ringTheorem = (written: string): string | undefined => {
    // In a semiring every law is the semiring's own: IsCommRing.add_comm
    // and IsRing.mul_closed are CommSemiring.add_comm and .mul_closed.
    const name = semiring ? written.replace(/^Is(?:Comm)?Ring\./u, "CommSemiring.") : written;
    if (!ringTheoremCache.has(name)) ringTheoremCache.set(name,
      resolveOptional(name, scope, item => kernel.theorems.has(item)) ??
      [...kernel.theorems.keys()].find(item => item.endsWith(`.${name}`)));
    return ringTheoremCache.get(name);
  };
  const projection = semiring ? undefined : ringTheorem("IsCommRing.ring");
  if (!projection && !semiring) return undefined;
  const ordinary = projection ? impElim(at(theorem(projection), ...formula.args), certificate) : certificate;
  const call2 = [...kernel.functions.keys()].find(name => name.endsWith(".Algebra.call2"));
  const call1 = "apply";
  if (!call2) return undefined;
  // Compact structural keys retain sharing after AST-interning eviction
  // without serializing each polynomial suffix as a complete source tree.
  // IDs and evidence are local to this fixed carrier and assumption context.
  const termIds = new WeakMap<Term, number>();
  const structuralIds = new Map<string, number>();
  const termId = (term: Term): number => {
    const known = termIds.get(term);
    if (known !== undefined) return known;
    const numeral = term.tag === "nat" || term.tag === "app" &&
      (term.fn === "zero" || term.fn === "succ") ? naturalValue(term) : undefined;
    const shape = numeral !== undefined ? ["nat", numeral.toString()] :
      term.tag === "nat" ? ["nat", term.value] :
      term.tag === "var" ? ["var", term.name] : ["app", term.fn, ...term.args.map(termId)];
    const key = JSON.stringify(shape);
    let id = structuralIds.get(key);
    if (id === undefined) { id = structuralIds.size; structuralIds.set(key, id); }
    termIds.set(term, id);
    return id;
  };
  // Compact proof assembly is untrusted: final equality certificates are
  // still replayed by the kernel and both export checkers.
  const identities = new WeakMap<Term, Proof>();
  const identity = (term: Term): Proof => {
    let proof = identities.get(term);
    if (!proof) { proof = refl(term); identities.set(term, proof); }
    return proof;
  };
  const reverse = (proof: Proof): Proof => proof.rule === "refl" ? proof :
    proof.rule === "symm" ? proof.proof : symm(proof);
  const chain = (first: Proof, ...rest: Proof[]): Proof => {
    const steps = [first, ...rest].filter(proof => proof.rule !== "refl");
    return steps.length ? calc(steps[0]!, ...steps.slice(1)) : first;
  };
  const lift = (fn: string, ...proofs: Proof[]): Proof => {
    if (proofs.every(proof => proof.rule === "refl"))
      return identity(app(fn, ...proofs.map(proof => proof.term)));
    return congr(fn, ...proofs);
  };
  const plus = (a: Term, b: Term): Term => app(call2, add, a, b);
  const times = (a: Term, b: Term): Term => app(call2, mul, a, b);
  const minus = (a: Term): Term => app(call1, neg, a);
  const sum = (term: Term): readonly [Term, Term] | undefined => term.tag === "app" &&
    term.fn === call2 && termEquals(term.args[0]!, add) ? [term.args[1]!, term.args[2]!] : undefined;
  const product = (term: Term): readonly [Term, Term] | undefined => term.tag === "app" &&
    term.fn === call2 && termEquals(term.args[0]!, mul) ? [term.args[1]!, term.args[2]!] : undefined;
  const opposite = (term: Term): Term | undefined => term.tag === "app" &&
    term.fn === call1 && termEquals(term.args[0]!, neg) ? term.args[1] : undefined;
  const refinements = prepareRefinementProver(kernel, assumptions, facts, visibility);
  const memberCache = new Map<number, Proof | undefined>();
  const carrierSoftType = boundedCarrierType(kernel, carrier);
  let localFacts: Map<number, Proof> | undefined;
  const member = (term: Term): Proof | undefined => {
    const key = termId(term);
    if (memberCache.has(key)) return memberCache.get(key);
    const goal = pred("in", term, carrier);
    let proof = assumptions.find(item => formulaEquals(item, goal));
    let result: Proof | undefined = proof ? assume(proof) : undefined;
    if (!result) {
      localFacts ??= new Map(facts.flatMap(item => {
        const statement = kernel.checkProof(item, assumptions);
        return statement.tag === "pred" && statement.pred === "in" && statement.args.length === 2 &&
          termEquals(statement.args[1]!, carrier) ? [[termId(statement.args[0]!), item] as const] : [];
      }));
      result = localFacts.get(key);
    }
    if (!result && termEquals(term, zero)) {
      const name = ringTheorem("IsRing.zero_in_carrier");
      if (name) {
        result = impElim(at(theorem(name), ...formula.args), ordinary);
      }
    }
    if (!result && termEquals(term, one)) {
      const monoid = impElim(at(theorem(ringTheorem("IsRing.multiplicative")!), ...formula.args), ordinary);
      const name = ringTheorem("IsMonoid.unit_in_carrier");
      if (name) result = impElim(at(theorem(name), carrier, mul, one), monoid);
    }
    if (!result && numeralValue(term) !== undefined && term.tag === "app") {
      result = numeralLaw("IsRing.numeral_closed", [term.args[3]!]);
    }
    // A sum of carrier elements under the ring's addition.
    if (!result && term.tag === "app" && term.fn.split(".").at(-1) === "bigSum" && term.args.length === 4 &&
        termEquals(term.args[0]!, add) && termEquals(term.args[1]!, zero)) {
      result = proveCarrierMembership(kernel, scope, line, goal, assumptions, facts);
    }
    // x ^ n in the multiplicative monoid, n not a literal.
    if (!result && term.tag === "app" && term.fn.endsWith(".monoidPow") && term.args.length === 4 &&
        termEquals(term.args[0]!, mul) && termEquals(term.args[1]!, one)) {
      const base = member(term.args[2]!);
      const closedName = ringTheorem("monoidPow.closed");
      const monoidName = ringTheorem("IsRing.multiplicative");
      const natural = refinements.prove(term.args[3]!, "Nat");
      if (base && closedName && monoidName && natural) {
        try {
          const monoid = impElim(at(theorem(monoidName), ...formula.args), ordinary);
          let proof: Proof = at(theorem(closedName), carrier, mul, one, term.args[2]!, term.args[3]!);
          for (let step = 0; step < 4; step += 1) {
            const statement = kernel.checkProof(proof, assumptions);
            if (statement.tag !== "imp") break;
            const premise = statement.left;
            const evidence = premise.tag === "pred" && premise.args.length === 1 ? natural
              : premise.tag === "pred" && premise.pred === "in" ? base : monoid;
            proof = impElim(proof, evidence);
          }
          if (formulaEquals(kernel.checkProof(proof, assumptions), pred("in", term, carrier))) result = proof;
        } catch { /* left to the other routes */ }
      }
    }
    // R[n] at a natural n that is not a literal, R[m choose k].
    if (!result && term.tag === "app" && term.fn.endsWith(".ringNat") && term.args.length === 4 &&
        termEquals(term.args[0]!, add) && termEquals(term.args[1]!, zero) && termEquals(term.args[2]!, one)) {
      try { result = numeralLaw("IsRing.numeral_closed", [term.args[3]!]); } catch { /* not known natural */ }
    }
    if (!result) {
      const parts = sum(term) ?? product(term);
      const inner = opposite(term);
      if (parts || inner) {
        const name = ringTheorem(parts ? sum(term) ? "IsRing.add_closed" : "IsRing.mul_closed" :
          "IsRing.neg_closed");
        const premises = parts ? parts.map(member) : [member(inner!)];
        if (name && premises.every(Boolean)) {
          result = at(theorem(name), ...formula.args, ...(parts ?? [inner!]));
          result = impElim(result, ordinary);
          for (const premise of premises) result = impElim(result, premise!);
        }
      }
    }
    if (!result) {
      // Ask Tau for the atom's soft type, then use its checked carrier
      // definition. This avoids requiring users to name x.real, y.real, etc.
      const softType = carrierSoftType;
      const evidence = softType && refinements.prove(term, softType);
      if (softType && evidence) {
        try {
          result = settle(kernel, goal, { using: resolveRules(kernel, [softType], line, scope),
            assumptions, facts: [evidence], fuel: 100, visibility });
        } catch { /* Keep the ordinary checked membership fallbacks. */ }
      }
    }
    if (!result) {
      const alias = unfoldAlias(term);
      const evidence = alias && member(alias.term);
      if (alias && evidence) {
        let variable = "__ring_member";
        const used = new Set([...freeTermVariables(term), ...freeTermVariables(carrier)]);
        while (used.has(variable)) variable += "_";
        result = eqElim(alias.proof, variable, pred("in", v(variable), carrier), evidence, true);
      }
    }
    if (!result) {
      // The certified typing rules, as `typecheck` reads them: closure
      // instances such as Ring.pow_mem and the membership instances of
      // defined operands place a compound the structural cases above miss.
      result = proveRefinement(kernel, carrier, "in", [term], assumptions, facts, visibility) ??
        proveSumMembership(kernel, term, carrier, assumptions, facts, visibility);
    }
    if (!result) {
      try {
        result = settle(kernel, goal, { using: resolveRules(kernel, ["Real"], line, scope),
          assumptions, facts, fuel: 100, visibility });
      } catch { /* An untyped atom cannot enter the polynomial. */ }
    }
    if (result && !formulaEquals(kernel.checkProof(result, assumptions), goal)) result = undefined;
    memberCache.set(key, result);
    return result;
  };
  interface LawNode { children: Map<number, LawNode>; proof?: Proof }
  const lawCache = new Map<string, LawNode>();
  const specializedLaws = new Map<string, Proof>();
  const law = (name: string, args: readonly Term[]): Proof => {
    let node = lawCache.get(name);
    if (!node) { node = { children: new Map() }; lawCache.set(name, node); }
    for (const arg of args) {
      const key = termId(arg);
      let child = node.children.get(key);
      if (!child) { child = { children: new Map() }; node.children.set(key, child); }
      node = child;
    }
    if (node.proof) return node.proof;
    const theoremName = ringTheorem(name);
    if (!theoremName) throw new Error(`missing checked ring law ${name}`);
    let specialized = specializedLaws.get(theoremName);
    if (!specialized) {
      // Discharge the fixed structure hypothesis once, before substituting
      // polynomial operands into the law. Re-quantification is first-order logic;
      // the kernel checks freshness and the resulting proof like any other.
      const used = new Set(assumptions.flatMap(item => [...freeFormulaVariables(item)]));
      for (const arg of formula.args) for (const variable of freeTermVariables(arg)) used.add(variable);
      const variables = args.map((_, index) => {
        let variable = `__ring_arg${index}`;
        while (used.has(variable)) variable += "_";
        used.add(variable);
        return variable;
      });
      const fixed = impElim(at(theorem(theoremName), ...formula.args, ...variables.map(v)),
        name.startsWith("IsRing.") ? ordinary : certificate!);
      specialized = variables.reduceRight<Proof>((proof, variable) => forallIntro(variable, proof), fixed);
      specializedLaws.set(theoremName, specialized);
    }
    let proof = at(specialized, ...args);
    for (const arg of args) {
      const evidence = member(arg);
      if (!evidence) throw new Error(`ring could not establish ${formatTerm(arg)} ∈ ${formatTerm(carrier)}`);
      proof = impElim(proof, evidence);
    }
    node.proof = proof;
    return proof;
  };
  const equation = (name: string, args: readonly Term[], a: Term, b: Term): Proof => {
    const proof = law(name, args);
    const actual = kernel.checkProof(proof, assumptions);
    if (formulaEquals(actual, eq(a, b))) return proof;
    if (formulaEquals(actual, eq(b, a))) return reverse(proof);
    throw new Error(`ring law ${name} has a different conclusion`);
  };
  // Scoped-ring numerals: ringNat(add, zero, one, k) is the k-fold sum of one.
  // A numeral is an ordinary factor that sorts first inside a product, so a
  // monomial carries at most one, in front, as its coefficient; the numeral
  // laws of Algebra.Ring.Numeral add and multiply coefficients, with the
  // arithmetic on the naturals closed by a computation certificate.
  const ringNatName = [...kernel.functions.keys()].find(name => name.endsWith(".ringNat") && kernel.functions.get(name) === 4);
  const numeralValue = (term: Term): bigint | undefined =>
    ringNatName === undefined ? undefined : ringNumeralValue(term, { add, zero, one });
  const numeralTerm = (value: bigint): Term => value === 1n ? one : app(ringNatName!, add, zero, one, nat(value));
  // Without the numeral module, like monomials of one sign stay side by side,
  // as x + x, and only opposite monomials cancel.
  const numeralsAvailable = ringNatName !== undefined && ["IsRing.numeral_closed", "IsRing.numeral_one",
    "IsCommRing.numeral_add", "IsCommRing.numeral_mul"].every(name => ringTheorem(name) !== undefined);
  const numeralLaw = (name: string, naturals: readonly Term[]): Proof => {
    const theoremName = ringTheorem(name);
    if (!theoremName) throw new Error(`missing checked ring law ${name}`);
    let proof: Proof = at(theorem(theoremName), ...formula.args, ...naturals);
    while (true) {
      const statement = kernel.checkProof(proof, assumptions);
      if (statement.tag !== "imp" || statement.left.tag !== "pred") return proof;
      const premise = statement.left;
      if (premise.args.length === formula.args.length && premise.args.length >= 5) { proof = impElim(proof, name.startsWith("IsRing.") ? ordinary : certificate!); continue; }
      if (premise.args.length !== 1) return proof;
      const evidence = refinements.prove(premise.args[0]!, premise.pred);
      if (!evidence) throw new Error(`ring could not establish ${formatFormula(premise)}`);
      proof = impElim(proof, evidence);
    }
  };
  // num(a) ⊕ num(b) = num(a ⊕ b) for ⊕ the ring's addition or multiplication,
  // where num(1) is the ring's one.
  const numeralCombine = (operation: "add" | "mul", a: bigint, b: bigint): Proof => {
    const lawName = operation === "add" ? "IsCommRing.numeral_add" : "IsCommRing.numeral_mul";
    const total = operation === "add" ? a + b : a * b;
    const raw = numeralLaw(lawName, [nat(a), nat(b)]);
    const statement = kernel.checkProof(raw, assumptions);
    if (statement.tag !== "eq" || statement.left.tag !== "app") throw new Error(`ring law ${lawName} has a different conclusion`);
    const computed = kernel.proveComputation(statement.left.args[3]!, nat(total));
    const literal = lift(ringNatName!, identity(add), identity(zero), identity(one), computed);
    const bridge = (value: bigint): Proof => value === 1n ? numeralLaw("IsRing.numeral_one", []) : identity(numeralTerm(value));
    const operands = lift(call2, identity(operation === "add" ? add : mul), bridge(a), bridge(b));
    return chain(reverse(operands), reverse(raw), literal, bridge(total));
  };
  // A concrete carrier may spell its numerals through its own function, as
  // realNat(k) for ℝ, declared by a numeral template; the theorem
  // `<function>.numeral` bridges it to ringNat for normalization.
  const carrierType = boundedCarrierType(kernel, carrier);
  const numeralTemplate = carrierType
    ? (visibleInfixNotationGroups(kernel, scope, line, "function", "numeral").get("_") ?? [])
      .find(item => item.operandType === carrierType)
    : undefined;
  const aliasBridge = numeralTemplate && kernel.theorems.has(`${numeralTemplate.target}.numeral`)
    ? `${numeralTemplate.target}.numeral` : undefined;
  const aliasValue = (term: Term): bigint | undefined => {
    if (!numeralTemplate || term.tag !== "app" || term.fn !== numeralTemplate.target) return undefined;
    const leading = numeralTemplate.leadingArguments ?? [];
    if (term.args.length !== leading.length + 1 || !leading.every((arg, i) => termEquals(arg, term.args[i]!))) return undefined;
    return naturalValue(term.args.at(-1)!);
  };
  const factorKey = (term: Term): string => {
    const value = numeralValue(term);
    return value === undefined ? termCanonical(term) : `\u0000${value.toString().padStart(40, "0")}`;
  };
  interface Mono { readonly factors: readonly Term[]; readonly negative: boolean }
  type Poly = readonly Mono[];
  const productTerm = (factors: readonly Term[]): Term => factors.length === 0 ? one :
    factors.slice(0, -1).reduceRight<Term>((tail, head) => times(head, tail), factors.at(-1)!);
  const coefficientOf = (item: Mono): bigint =>
    item.factors.length ? numeralValue(item.factors[0]!) ?? 1n : 1n;
  const bodyOf = (item: Mono): readonly Term[] =>
    item.factors.length && numeralValue(item.factors[0]!) !== undefined ? item.factors.slice(1) : item.factors;
  const scaled = (coefficient: bigint, body: readonly Term[], negative: boolean): Mono =>
    ({ factors: coefficient === 1n ? body : [numeralTerm(coefficient), ...body], negative });
  const monoTerm = (item: Mono): Term => item.negative ? minus(productTerm(item.factors)) : productTerm(item.factors);
  const polynomialTerms = new WeakMap<Poly, Term>();
  const polyTerm = (items: Poly): Term => {
    const cached = polynomialTerms.get(items);
    if (cached) return cached;
    const term = items.length === 0 ? zero : items.slice(0, -1)
      .reduceRight<Term>((tail, item) => plus(monoTerm(item), tail), monoTerm(items.at(-1)!));
    polynomialTerms.set(items, term);
    return term;
  };
  const append = (a: Poly, b: Poly): Proof => {
    if (a.length === 0) return equation("IsRing.add_left_identity", [polyTerm(b)], plus(zero, polyTerm(b)), polyTerm(b));
    if (b.length === 0) return equation("IsRing.add_right_identity", [polyTerm(a)], plus(polyTerm(a), zero), polyTerm(a));
    if (a.length === 1) return identity(plus(monoTerm(a[0]!), polyTerm(b)));
    const head = monoTerm(a[0]!);
    const tail = polyTerm(a.slice(1));
    const end = polyTerm(b);
    return chain(equation("IsCommRing.add_assoc", [head, tail, end],
      plus(plus(head, tail), end), plus(head, plus(tail, end))),
      lift(call2, identity(add), identity(head), append(a.slice(1), b)));
  };
  const bodyKey = (item: Mono): string => bodyOf(item).map(termCanonical).join("\u0000");
  const monoKey = (item: Mono): string => `${bodyKey(item)}\u0001${item.negative ? 1 : 0}`;
  // Two monomials over the same factors combine into one: coefficients of one
  // sign add, opposite signs subtract or cancel. Every step is an application
  // of a checked ring law or numeral law.
  const combineLike = (a: Mono, b: Mono): { items: Mono[]; proof: Proof } => {
    const body = bodyOf(a);
    const [c1, c2] = [coefficientOf(a), coefficientOf(b)];
    const body0 = productTerm(body);
    const positive = (coefficient: bigint): Term => productTerm(scaled(coefficient, body, false).factors);
    // positive(c) = num(c) * body0, as a scaled product even when c = 1.
    const unscale = (coefficient: bigint): Proof => coefficient === 1n && body.length
      ? reverse(equation("IsCommRing.one_left", [body0], times(one, body0), body0))
      : identity(positive(coefficient));
    // num(x) * body0 + num(y) * body0 = num(x + y) * body0 for a nonempty body.
    const addScaled = (x: bigint, y: bigint): Proof => body.length === 0 ? numeralCombine("add", x, y) : chain(
      lift(call2, identity(add), unscale(x), unscale(y)),
      reverse(equation("IsCommRing.add_mul", [numeralTerm(x), numeralTerm(y), body0],
        times(plus(numeralTerm(x), numeralTerm(y)), body0), plus(times(numeralTerm(x), body0), times(numeralTerm(y), body0)))),
      lift(call2, identity(mul), numeralCombine("add", x, y), identity(body0)));
    if (a.negative === b.negative) {
      const item = scaled(c1 + c2, body, a.negative);
      if (!a.negative) return { items: [item], proof: addScaled(c1, c2) };
      return { items: [item], proof: chain(
        reverse(equation("IsCommRing.neg_add", [positive(c1), positive(c2)],
          minus(plus(positive(c1), positive(c2))), plus(minus(positive(c1)), minus(positive(c2))))),
        lift(call1, identity(neg), addScaled(c1, c2))) };
    }
    // Put the positive monomial first.
    if (a.negative) {
      const swapped = combineLike(b, a);
      return { items: swapped.items, proof: chain(equation("IsCommRing.add_comm", [monoTerm(a), monoTerm(b)],
        plus(monoTerm(a), monoTerm(b)), plus(monoTerm(b), monoTerm(a))), swapped.proof) };
    }
    const [x, y] = [positive(c1), positive(c2)];
    if (c1 === c2) return { items: [], proof: equation("IsRing.add_inverse_right", [x], plus(x, minus(x)), zero) };
    if (c1 > c2) {
      // x = d + y, so x + -y = d + (y + -y) = d.
      const d = positive(c1 - c2);
      return { items: [scaled(c1 - c2, body, false)], proof: chain(
        lift(call2, identity(add), chain(reverse(addScaled(c1 - c2, c2))), identity(minus(y))),
        equation("IsCommRing.add_assoc", [d, y, minus(y)], plus(plus(d, y), minus(y)), plus(d, plus(y, minus(y)))),
        lift(call2, identity(add), identity(d), equation("IsRing.add_inverse_right", [y], plus(y, minus(y)), zero)),
        equation("IsRing.add_right_identity", [d], plus(d, zero), d)) };
    }
    // y = x + d, so x + -y = (x + -x) + -d = -d.
    const d = positive(c2 - c1);
    return { items: [scaled(c2 - c1, body, true)], proof: chain(
      lift(call2, identity(add), identity(x), lift(call1, identity(neg), reverse(addScaled(c1, c2 - c1)))),
      lift(call2, identity(add), identity(x), equation("IsCommRing.neg_add", [x, d], minus(plus(x, d)), plus(minus(x), minus(d)))),
      reverse(equation("IsCommRing.add_assoc", [x, minus(x), minus(d)], plus(plus(x, minus(x)), minus(d)), plus(x, plus(minus(x), minus(d))))),
      lift(call2, identity(add), equation("IsRing.add_inverse_right", [x], plus(x, minus(x)), zero), identity(minus(d))),
      equation("IsRing.add_left_identity", [minus(d)], plus(zero, minus(d)), minus(d))) };
  };
  // Merge already normalized pieces instead of bubbling each monomial through
  // a growing sum. Opposite heads cancel immediately, before we construct
  // certificates for moving them across unrelated terms. Every rearrangement
  // below is still an application of an existing checked ring law.
  const mergePolynomial = (a: Poly, b: Poly): { items: Mono[]; proof: Proof } => {
    if (a.length === 0) return { items: [...b], proof: equation("IsRing.add_left_identity",
      [polyTerm(b)], plus(zero, polyTerm(b)), polyTerm(b)) };
    if (b.length === 0) return { items: [...a], proof: equation("IsRing.add_right_identity",
      [polyTerm(a)], plus(polyTerm(a), zero), polyTerm(a)) };
    const aKey = monoKey(a[0]!);
    const bKey = monoKey(b[0]!);
    const headA = monoTerm(a[0]!);
    const headB = monoTerm(b[0]!);
    const likeHeads = bodyKey(a[0]!) === bodyKey(b[0]!) && (numeralsAvailable || a[0]!.negative !== b[0]!.negative);
    // A singleton followed by a later normalized sum is already in normal
    // form. Do not manufacture x + 0 and then prove the zero disappears.
    if (!likeHeads && a.length === 1 && aKey <= bKey)
      return { items: [...a, ...b], proof: identity(plus(headA, polyTerm(b))) };
    if (a.length === 1 && b.length === 1) {
      if (likeHeads) return combineLike(a[0]!, b[0]!);
      return { items: [b[0]!, a[0]!], proof: equation("IsCommRing.add_comm", [headA, headB],
        plus(headA, headB), plus(headB, headA)) };
    }
    const tailA = polyTerm(a.slice(1));
    const tailB = polyTerm(b.slice(1));
    const split = (items: Poly): Proof => items.length === 1
      ? reverse(equation("IsRing.add_right_identity", [monoTerm(items[0]!)],
        plus(monoTerm(items[0]!), zero), monoTerm(items[0]!)))
      : identity(polyTerm(items));
    if (likeHeads) {
      const rest = mergePolynomial(a.slice(1), b.slice(1));
      const tails = plus(tailA, tailB);
      const like = combineLike(a[0]!, b[0]!);
      const likeTerm = polyTerm(like.items);
      const restTerm = polyTerm(rest.items);
      return { items: [...like.items, ...rest.items], proof: chain(
        lift(call2, identity(add), split(a), split(b)),
        equation("IsCommRing.add_assoc", [headA, tailA, plus(headB, tailB)],
          plus(plus(headA, tailA), plus(headB, tailB)), plus(headA, plus(tailA, plus(headB, tailB)))),
        lift(call2, identity(add), identity(headA), equation("IsCommRing.add_swap", [tailA, headB, tailB],
          plus(tailA, plus(headB, tailB)), plus(headB, tails))),
        reverse(equation("IsCommRing.add_assoc", [headA, headB, tails],
          plus(plus(headA, headB), tails), plus(headA, plus(headB, tails)))),
        lift(call2, identity(add), like.proof, rest.proof),
        like.items.length === 0
          ? equation("IsRing.add_left_identity", [restTerm], plus(zero, restTerm), restTerm)
          : rest.items.length === 0
            ? equation("IsRing.add_right_identity", [likeTerm], plus(likeTerm, zero), likeTerm)
            : identity(plus(likeTerm, restTerm))) };
    }
    if (aKey > bKey) {
      const merged = mergePolynomial(b, a);
      return { items: merged.items, proof: chain(
        equation("IsCommRing.add_comm", [polyTerm(a), polyTerm(b)],
          plus(polyTerm(a), polyTerm(b)), plus(polyTerm(b), polyTerm(a))), merged.proof) };
    }
    const rest = mergePolynomial(a.slice(1), b);
    const items = [a[0]!, ...rest.items];
    return { items, proof: chain(
      lift(call2, identity(add), split(a), identity(polyTerm(b))),
      equation("IsCommRing.add_assoc", [headA, tailA, polyTerm(b)],
        plus(plus(headA, tailA), polyTerm(b)), plus(headA, plus(tailA, polyTerm(b)))),
      lift(call2, identity(add), identity(headA), rest.proof),
      rest.items.length ? identity(polyTerm(items)) : equation("IsRing.add_right_identity", [headA],
        plus(headA, zero), headA)) };
  };
  const sortPolynomial = (items: Poly): { items: Mono[]; proof: Proof } => {
    if (items.length < 2) return { items: [...items], proof: identity(polyTerm(items)) };
    const middle = Math.floor(items.length / 2);
    const left = items.slice(0, middle);
    const right = items.slice(middle);
    const a = sortPolynomial(left);
    const b = sortPolynomial(right);
    const merged = mergePolynomial(a.items, b.items);
    return { items: merged.items, proof: chain(reverse(append(left, right)),
      lift(call2, identity(add), a.proof, b.proof), merged.proof) };
  };
  const productSwap = (factors: readonly Term[], index: number): Proof => {
    if (index > 0) return lift(call2, identity(mul), identity(factors[0]!), productSwap(factors.slice(1), index - 1));
    const [x, y] = factors;
    const exchanged = [y!, x!, ...factors.slice(2)];
    return factors.length === 2 ? equation("IsCommRing.mul_comm", [x!, y!],
      productTerm(factors), productTerm(exchanged)) :
      equation("IsCommRing.mul_swap", [x!, y!, productTerm(factors.slice(2))],
        productTerm(factors), productTerm(exchanged));
  };
  const multiplyFactors = (a: readonly Term[], b: readonly Term[]): { factors: Term[]; proof: Proof } => {
    if (a.length === 0) return { factors: [...b], proof: equation("IsCommRing.one_left", [productTerm(b)],
      times(one, productTerm(b)), productTerm(b)) };
    if (b.length === 0) return { factors: [...a], proof: equation("IsCommRing.one_right", [productTerm(a)],
      times(productTerm(a), one), productTerm(a)) };
    const factors = [...a, ...b];
    const join = (items: readonly Term[]): Proof => {
      if (items.length === 1) return identity(times(items[0]!, productTerm(b)));
      const head = items[0]!;
      const tail = productTerm(items.slice(1));
      const end = productTerm(b);
      return chain(equation("IsCommRing.mul_assoc", [head, tail, end],
        times(times(head, tail), end), times(head, times(tail, end))),
        lift(call2, identity(mul), identity(head), join(items.slice(1))));
    };
    let proof = join(a);
    const keys = factors.map(factorKey);
    for (let target = 0; target < factors.length; target += 1) {
      let selected = target;
      for (let next = target + 1; next < factors.length; next += 1)
        if (keys[next]! < keys[selected]!) selected = next;
      while (selected > target) {
        proof = chain(proof, productSwap(factors, selected - 1));
        [factors[selected - 1], factors[selected]] = [factors[selected]!, factors[selected - 1]!];
        [keys[selected - 1], keys[selected]] = [keys[selected]!, keys[selected - 1]!];
        selected -= 1;
      }
    }
    // Two leading numerals multiply into one coefficient.
    while (factors.length >= 2) {
      const [x, y] = [numeralValue(factors[0]!), numeralValue(factors[1]!)];
      if (x === undefined || y === undefined) break;
      const rest = factors.slice(2);
      const combined = numeralCombine("mul", x, y);
      proof = rest.length === 0 ? chain(proof, combined) : chain(proof,
        reverse(equation("IsCommRing.mul_assoc", [factors[0]!, factors[1]!, productTerm(rest)],
          times(times(factors[0]!, factors[1]!), productTerm(rest)), times(factors[0]!, times(factors[1]!, productTerm(rest))))),
        lift(call2, identity(mul), combined, identity(productTerm(rest))));
      factors.splice(0, 2, numeralTerm(x * y));
    }
    return { factors, proof };
  };
  const multiplyMono = (a: Mono, b: Mono): { item: Mono; proof: Proof } => {
    const x = productTerm(a.factors);
    const y = productTerm(b.factors);
    const signs = a.negative && b.negative ? law("IsCommRing.neg_mul_neg", [x, y]) :
      a.negative ? law("IsRing.neg_mul", [x, y]) :
      b.negative ? law("IsCommRing.mul_neg", [x, y]) : identity(times(x, y));
    const merged = multiplyFactors(a.factors, b.factors);
    const negative = a.negative !== b.negative;
    return { item: { factors: merged.factors, negative }, proof: chain(signs,
      negative ? lift(call1, identity(neg), merged.proof) : merged.proof) };
  };
  const negatePoly = (items: Poly): { items: Mono[]; proof: Proof } => {
    if (items.length === 1) {
      const item = items[0]!;
      const flipped = { factors: item.factors, negative: !item.negative };
      return { items: [flipped], proof: item.negative
        ? equation("IsCommRing.neg_neg", [productTerm(item.factors)], minus(monoTerm(item)), monoTerm(flipped))
        : identity(minus(monoTerm(item))) };
    }
    if (items.length === 0) return { items: [], proof: equation("IsCommRing.neg_zero", [], minus(zero), zero) };
    const head = monoTerm(items[0]!);
    const tail = polyTerm(items.slice(1));
    const first = negatePoly([items[0]!]);
    const rest = negatePoly(items.slice(1));
    return { items: [...first.items, ...rest.items], proof: chain(
      equation("IsCommRing.neg_add", [head, tail], minus(polyTerm(items)), plus(minus(head), minus(tail))),
      lift(call2, identity(add), first.proof, rest.proof),
      append(first.items, rest.items)) };
  };
  const expandRight = (a: Mono, bs: Poly): { items: Mono[]; proof: Proof } => {
    if (bs.length === 1) {
      const merged = multiplyMono(a, bs[0]!);
      return { items: [merged.item], proof: merged.proof };
    }
    const x = monoTerm(a);
    const y = monoTerm(bs[0]!);
    const tail = polyTerm(bs.slice(1));
    const first = multiplyMono(a, bs[0]!);
    const rest = expandRight(a, bs.slice(1));
    return { items: [first.item, ...rest.items], proof: chain(
      equation("IsCommRing.mul_add", [x, y, tail], times(x, polyTerm(bs)),
        plus(times(x, y), times(x, tail))),
      lift(call2, identity(add), first.proof, rest.proof), append([first.item], rest.items)) };
  };
  const multiplyPoly = (as: Poly, bs: Poly): { items: Mono[]; proof: Proof } => {
    if (as.length * bs.length > options.monomials) throw new Error(
      `polynomial expansion exceeds ${options.monomials} monomials; raise the budget with ring (monomials := ${options.monomials * 4})`);
    if (as.length === 0) return { items: [], proof: equation("IsRing.zero_mul", [polyTerm(bs)],
      times(zero, polyTerm(bs)), zero) };
    if (bs.length === 0) return { items: [], proof: equation("IsRing.mul_zero", [polyTerm(as)],
      times(polyTerm(as), zero), zero) };
    if (as.length === 1) return expandRight(as[0]!, bs);
    const x = monoTerm(as[0]!);
    const tail = polyTerm(as.slice(1));
    const y = polyTerm(bs);
    const first = expandRight(as[0]!, bs);
    const rest = multiplyPoly(as.slice(1), bs);
    return { items: [...first.items, ...rest.items], proof: chain(
      equation("IsCommRing.add_mul", [x, tail, y], times(polyTerm(as), y),
        plus(times(x, y), times(tail, y))),
      lift(call2, identity(add), first.proof, rest.proof), append(first.items, rest.items)) };
  };
  const unfoldAlias = (term: Term): { term: Term; proof: Proof } | undefined => {
    if (term.tag !== "app" || term.fn === call2 || term.fn === call1) return undefined;
    const bridgeInfo = notationBridge(term.fn);
    if (bridgeInfo && bridgeInfo.arity === term.args.length) {
      let bridge: Proof = at(theorem(bridgeInfo.name), ...term.args);
      let statement = kernel.checkProof(bridge, assumptions);
      while (statement.tag === "imp" && statement.left.tag === "pred" && statement.left.args.length === 1) {
        const evidence = refinements.prove(statement.left.args[0]!, statement.left.pred);
        if (!evidence) break;
        bridge = impElim(bridge, evidence);
        statement = kernel.checkProof(bridge, assumptions);
      }
      if (statement.tag === "eq") {
        const forward = termEquals(statement.left, term);
        const backward = termEquals(statement.right, term);
        const value = forward ? statement.right : backward ? statement.left : undefined;
        if (value?.tag === "app" && (
            value.fn === call2 && value.args.length === 3 && [add, mul].some(op => termEquals(op, value.args[0]!)) ||
            value.fn === call1 && value.args.length === 2 && termEquals(neg, value.args[0]!)))
          return { term: value, proof: forward ? bridge : reverse(bridge) };
      }
    }
    const record = kernel.definitions.get(term.fn);
    if (!record || record.kind !== "function" || record.parameters.length !== term.args.length) return undefined;
    let proof: Proof = at(definition(term.fn), ...term.args);
    while (true) {
      const statement = kernel.checkProof(proof, assumptions);
      if (statement.tag !== "imp" || statement.left.tag !== "pred" || statement.left.args.length !== 1) break;
      const evidence = refinements.prove(statement.left.args[0]!, statement.left.pred);
      if (!evidence) return undefined;
      proof = impElim(proof, evidence);
    }
    const statement = kernel.checkProof(proof, assumptions);
    if (statement.tag !== "eq" || !termEquals(statement.left, term)) return undefined;
    let value = statement.right;
    for (const operation of [add, mul]) {
      if (term.args.length !== 2) continue;
      const candidate = app(call2, operation, term.args[0]!, term.args[1]!);
      const bridge = at(definition(call2), operation, term.args[0]!, term.args[1]!);
      const bridgeFormula = kernel.checkProof(bridge, assumptions);
      if (bridgeFormula.tag === "eq" && termEquals(bridgeFormula.left, candidate) &&
          termEquals(bridgeFormula.right, value)) {
        return { term: candidate, proof: chain(proof, reverse(bridge)) };
      }
    }
    if (termEquals(value, term)) return undefined;
    if (value.tag !== "app" || !(
      value.fn === call2 && [add, mul].some(operation => termEquals(operation, value.args[0]!)) ||
      value.fn === call1 && termEquals(value.args[0]!, neg))) return undefined;
    return { term: value, proof };
  };
  // Division by a nonzero numeral literal is multiplication by the
  // literal's inverse, through the field's division law found by its
  // shape; the inverse is an atom whose cancellation law, `k * k⁻¹ = 1`
  // under `k ≠ 0`, the tactics combine in through `numeralInverses`. The
  // nonzero premise is proved by the caller's prover, never assumed.
  const fieldLaws = fieldLawIndex(kernel, call2);
  const lawVisible = (item: FieldLaw): boolean => visibility === undefined || visibility.declaration(item.name);
  // A nonzero premise `t ≠ 0`: the caller's prover first; for division by
  // a term, a literal power is its product and a product is nonzero by a
  // law of that shape, `a ≠ 0 → b ≠ 0 → a * b ≠ 0`, found by its statement.
  let nonzeroDepth = 0;
  const nonzeroOf = (premise: Formula): Proof | undefined => {
    const given = options.nonzero?.(premise);
    if (given || !options.everyDivisor || nonzeroDepth > 4) return given;
    if (premise.tag !== "imp" || premise.left.tag !== "eq" || premise.right.tag !== "bottom") return undefined;
    const target = premise.left.left;
    const nothing = premise.left.right;
    nonzeroDepth += 1;
    try {
      const power = expandLiteralPower(kernel, target, assumptions, refinements);
      if (power) {
        const inner = nonzeroOf(imp(eq(power.term, nothing), bottom));
        if (inner) {
          const vanishes = eq(target, nothing);
          return impIntro(vanishes, impElim(inner, calc(symm(power.proof), assume(vanishes))));
        }
      }
      for (const item of nonzeroLawIndex(kernel, call2)) {
        if (!lawVisible(item)) continue;
        const substitution = new Map<string, Term>();
        if (!matchImplicitTerm(item.left, target, item.variableSet, substitution) ||
            item.variables.some(name => !substitution.has(name))) continue;
        let proof: Proof | undefined;
        try { proof = relieveLawPremises(at(theorem(item.name), ...item.variables.map(name => substitution.get(name)!)), true); } catch { proof = undefined; }
        if (proof && formulaEquals(kernel.checkProof(proof, assumptions), premise)) return proof;
      }
      return undefined;
    } finally {
      nonzeroDepth -= 1;
    }
  };
  const relieveLawPremises = (proof: Proof, negated = false): Proof | undefined => {
    for (;;) {
      const statement = kernel.checkProof(proof, assumptions);
      if (statement.tag !== "imp" || (negated && statement.right.tag === "bottom")) return proof;
      const premise = statement.left;
      let evidence: Proof | undefined;
      const assumed = assumptions.find(item => formulaEquals(item, premise));
      if (assumed) evidence = assume(assumed);
      else if (premise.tag === "pred" && premise.args.length > 0) {
        evidence = refinements.prove(premise.args.at(-1)!, premise.pred, premise.args.slice(0, -1));
        if (!evidence) { try { evidence = instances.prove(premise.args.at(-1)!, premise.pred, premise.args.slice(0, -1)); } catch { evidence = undefined; } }
      } else if (premise.tag === "imp" && premise.right.tag === "bottom" && premise.left.tag === "eq") {
        evidence = nonzeroOf(premise);
      }
      if (!evidence) return undefined;
      proof = impElim(proof, evidence);
    }
  };
  const applyFieldLaw = (item: FieldLaw, target: Term): { readonly proof: Proof; readonly right: Term } | undefined => {
    const substitution = new Map<string, Term>();
    if (!matchImplicitTerm(item.left, target, item.variableSet, substitution) || item.variables.some(name => !substitution.has(name))) return undefined;
    let proof: Proof | undefined;
    try { proof = relieveLawPremises(at(theorem(item.name), ...item.variables.map(name => substitution.get(name)!))); } catch { return undefined; }
    if (!proof) return undefined;
    const statement = kernel.checkProof(proof, assumptions);
    if (statement.tag !== "eq" || !termEquals(statement.left, target)) return undefined;
    return { proof, right: statement.right };
  };
  const inverseAtoms = new Map<number, bigint>();
  // The divisors of the inverses that division by a term introduced.
  const inverseDivisors = new Map<number, Term>();
  const divisorPairs = new Map<bigint, { readonly divisor: Term; readonly inverse: Term }>();
  const unfoldDivision = (term: Term): { term: Term; proof: Proof } | undefined => {
    if (term.tag !== "app" || term.fn !== call2 || term.args.length !== 3 || fieldLaws.division.length === 0) return undefined;
    const operation = term.args[0]!;
    if (termEquals(operation, add) || termEquals(operation, mul)) return undefined;
    const divisor = aliasValue(term.args[2]!) ?? numeralValue(term.args[2]!);
    if ((divisor === undefined && !options.everyDivisor) || divisor === 0n) return undefined;
    for (const item of fieldLaws.division) {
      if (!lawVisible(item)) continue;
      const applied = applyFieldLaw(item, term);
      if (!applied) continue;
      const value = applied.right;
      if (value.tag !== "app" || value.fn !== call2 || value.args.length !== 3 || !termEquals(value.args[0]!, mul) ||
          !termEquals(value.args[1]!, term.args[1]!)) continue;
      if (divisor === undefined) {
        inverseDivisors.set(termId(value.args[2]!), term.args[2]!);
        return { term: value, proof: applied.proof };
      }
      inverseAtoms.set(termId(value.args[2]!), divisor);
      if (!divisorPairs.has(divisor)) divisorPairs.set(divisor, { divisor: term.args[2]!, inverse: value.args[2]! });
      return { term: value, proof: applied.proof };
    }
    return undefined;
  };
  // The cancellation law `t * t⁻¹ = 1` of a divisor and its inverse, with
  // its nonzero premise proved, in that order of the product.
  const cancellationOf = (divisor: Term, inverse: Term): Proof | undefined => {
    const forward = times(divisor, inverse);
    const backward = times(inverse, divisor);
    for (const item of fieldLaws.cancellation) {
      if (!lawVisible(item)) continue;
      const direct = applyFieldLaw(item, forward);
      if (direct && termEquals(direct.right, one)) return direct.proof;
      const swapped = applyFieldLaw(item, backward);
      if (swapped && termEquals(swapped.right, one)) {
        return chain(equation("IsCommRing.mul_comm", [divisor, inverse], forward, backward), swapped.proof);
      }
    }
    return undefined;
  };
  const cancellationCache = new Map<bigint, Proof | undefined>();
  const cancellation = (value: bigint): Proof | undefined => {
    if (cancellationCache.has(value)) return cancellationCache.get(value);
    cancellationCache.set(value, undefined);
    const pair = divisorPairs.get(value);
    if (!pair) return undefined;
    const proof = cancellationOf(pair.divisor, pair.inverse);
    cancellationCache.set(value, proof);
    return proof;
  };
  // An atom that is the inverse of a term: one that division introduced,
  // or one a cancellation law's inverse matches, `realInvValue(t)` written
  // out. Its cancellation law needs `t ≠ 0`, which the nonzero prover must
  // establish; nothing is assumed.
  const inverseLawCache = new Map<number, { readonly divisor: Term; readonly proof?: Proof } | undefined>();
  const inverseLaw = (atom: Term): { readonly divisor: Term; readonly proof?: Proof } | undefined => {
    const key = termId(atom);
    if (inverseLawCache.has(key)) return inverseLawCache.get(key);
    inverseLawCache.set(key, undefined);
    const divisors: Term[] = [];
    const introduced = inverseDivisors.get(key);
    if (introduced) divisors.push(introduced);
    else if (atom.tag === "app") {
      for (const item of fieldLaws.cancellation) {
        if (!lawVisible(item)) continue;
        const [x, y] = [item.left.args[1]!, item.left.args[2]!];
        const [pattern, base] = x.tag === "app" ? [x, y] : [y, x];
        if (base.tag !== "var" || pattern.tag !== "app" || pattern.fn !== atom.fn) continue;
        const substitution = new Map<string, Term>();
        if (!matchImplicitTerm(pattern, atom, item.variableSet, substitution)) continue;
        const divisor = substitution.get(base.name);
        if (divisor && !divisors.some(other => termEquals(other, divisor))) divisors.push(divisor);
      }
    }
    for (const divisor of divisors) {
      const proof = cancellationOf(divisor, atom);
      if (proof) {
        const result = { divisor, proof };
        inverseLawCache.set(key, result);
        return result;
      }
    }
    // An inverse whose divisor is not proved nonzero: named in the error.
    const result = divisors.length ? { divisor: divisors[0]! } : undefined;
    inverseLawCache.set(key, result);
    return result;
  };
  const normalCache = new Map<number, { items: Mono[]; proof: Proof }>();
  const normalize = (term: Term): { items: Mono[]; proof: Proof } => {
    const key = termId(term);
    const cached = normalCache.get(key);
    if (cached) return cached;
    const result = normalizeFresh(term);
    normalCache.set(key, result);
    return result;
  };
  const normalizeFresh = (term: Term): { items: Mono[]; proof: Proof } => {
    if (termEquals(term, zero)) return { items: [], proof: identity(term) };
    if (termEquals(term, one)) return { items: [{ factors: [], negative: false }], proof: identity(term) };
    const aliased = aliasValue(term);
    if (aliased !== undefined && aliasBridge && ringNatName) {
      let bridge: Proof = at(theorem(aliasBridge), nat(aliased));
      while (true) {
        const statement = kernel.checkProof(bridge, assumptions);
        if (statement.tag !== "imp" || statement.left.tag !== "pred" || statement.left.args.length !== 1) break;
        const evidence = refinements.prove(statement.left.args[0]!, statement.left.pred);
        if (!evidence) throw new Error(`ring could not establish ${formatFormula(statement.left)}`);
        bridge = impElim(bridge, evidence);
      }
      const inner = normalize(app(ringNatName, add, zero, one, nat(aliased)));
      return { items: inner.items, proof: chain(bridge, inner.proof) };
    }
    const numeral = numeralValue(term);
    if (numeral !== undefined) {
      if (numeral === 0n) {
        const name = ringTheorem("ringNat.zero");
        if (!name) throw new Error("missing checked ring law ringNat.zero");
        return { items: [], proof: at(theorem(name), add, zero, one) };
      }
      if (numeral === 1n) return { items: [{ factors: [], negative: false }], proof: numeralLaw("IsRing.numeral_one", []) };
      return { items: [{ factors: [term], negative: false }], proof: identity(term) };
    }
    // A power with a literal exponent is its product: A ^ 2 is A * A.
    const power = expandLiteralPower(kernel, term, assumptions, refinements);
    if (power) {
      const inner = normalize(power.term);
      return { items: inner.items, proof: chain(power.proof, inner.proof) };
    }
    const alias = unfoldAlias(term);
    if (alias) {
      const inner = normalize(alias.term);
      return { items: inner.items, proof: chain(alias.proof, inner.proof) };
    }
    const divided = unfoldDivision(term);
    if (divided) {
      const inner = normalize(divided.term);
      return { items: inner.items, proof: chain(divided.proof, inner.proof) };
    }
    const summed = sum(term);
    if (summed) {
      const a = normalize(summed[0]);
      const b = normalize(summed[1]);
      const merged = mergePolynomial(a.items, b.items);
      return { items: merged.items, proof: chain(
        lift(call2, identity(add), a.proof, b.proof), merged.proof) };
    }
    const negated = opposite(term);
    if (negated) {
      const inner = normalize(negated);
      const flipped = negatePoly(inner.items);
      // A normalized polynomial has only one sign for each factor sequence.
      // Flipping every sign preserves factor order and cannot create a pair
      // of opposite monomials, so another sorting certificate is unnecessary.
      return { items: flipped.items, proof: chain(
        lift(call1, identity(neg), inner.proof), flipped.proof) };
    }
    const multiplied = product(term);
    if (multiplied) {
      const a = normalize(multiplied[0]);
      const b = normalize(multiplied[1]);
      const expanded = multiplyPoly(a.items, b.items);
      const sorted = sortPolynomial(expanded.items);
      return { items: sorted.items, proof: chain(
        lift(call2, identity(mul), a.proof, b.proof), expanded.proof, sorted.proof) };
    }
    if (!member(term)) throw new Error(`ring could not establish ${formatTerm(term)} ∈ ${formatTerm(carrier)}`);
    return { items: [{ factors: [term], negative: false }], proof: identity(term) };
  };
  return {
    member,
    operations: { call1, call2, add, neg, mul },
    // The ring as a notation scope, so that a coefficient written beside
    // the goal, `2 * h`, reads its numerals and operations in the carrier.
    ring: { name: "ring", carrier, add, zero, neg, mul, one, call1, call2, plainLiterals: true } as RingNotation,
    // Collapse a + (b - b) directly. Expanding b twice only to cancel it
    // creates a large, redundant polynomial certificate.
    cancelDifference: (a: Term, b: Term): Proof => chain(
      lift(call2, identity(add), identity(a), equation("IsRing.add_inverse_right", [b],
        plus(b, minus(b)), zero)),
      equation("IsRing.add_right_identity", [a], plus(a, zero), a)),
    // The inverses of numeral literals that division introduced: their
    // atoms, the divisor and inverse terms of a literal, the cancellation
    // law of one, and the monomial pieces the combination is built from.
    numeralInverses: {
      numeral: (term: Term): bigint | undefined => inverseAtoms.get(termId(term)),
      of: (value: bigint): { readonly divisor: Term; readonly inverse: Term } | undefined => divisorPairs.get(value),
      cancellation,
      coefficient: (item: RingMonomial): bigint => coefficientOf(item),
      body: (item: RingMonomial): readonly Term[] => bodyOf(item),
      monomial: (coefficient: bigint, body: readonly Term[], negative: boolean): Term => monoTerm(scaled(coefficient, body, negative)),
      inverseLaw,
    },
    normalize: (inputs: readonly Term[]): readonly { term: Term; proof: Proof; items: readonly RingMonomial[] }[] | undefined => {
      try {
        return inputs.map(term => {
          const result = normalize(term);
          return { term: polyTerm(result.items), proof: result.proof, items: result.items };
        });
      } catch (error) {
        if (typeof process !== "undefined" && process.env?.G17_RING_DEBUG) console.error("[ring]", error);
        if (operations.length === 0) return undefined;
        throw new SurfaceError(line, `ring could not build a checked CommRing certificate: ${
          error instanceof Error ? error.message : String(error)}`);
      }
    },
  };
}

/** The literal exponents `ring` expands: t ^ k is the k-fold product. */
export const LITERAL_POWER_LIMIT = 16n;

/**
 * Expand a power with a literal exponent, `t ^ k` for k ≤ 16, into the
 * product its defining equations give: f(…, x, k) = op(x, f(…, x, k − 1))
 * down to the unit of f(…, x, 0). The certificate chains the recursive
 * function's own equations, with each numeral exponent bridged to its
 * successor form by a computation certificate; a power written through a
 * definition, as `realPow(A, n) := monoidPow(realMul, realOne, A, n)`, is
 * unfolded first. Leading soft-type premises of the equations are
 * discharged by the refinement prover. Returns undefined when the term is
 * not such a power.
 */
export function expandLiteralPower(
  kernel: Kernel, term: Term, assumptions: readonly Formula[], refinements: RefinementProver,
): { readonly term: Term; readonly proof: Proof } | undefined {
  if (term.tag !== "app" || term.args.length === 0) return undefined;
  const exponent = naturalValue(term.args.at(-1)!);
  if (exponent === undefined || exponent > LITERAL_POWER_LIMIT) return undefined;
  const relieve = (proof: Proof): Proof | undefined => {
    let result = proof;
    for (;;) {
      const statement = kernel.checkProof(result, assumptions);
      if (statement.tag !== "imp") return result;
      if (statement.left.tag !== "pred" || statement.left.args.length === 0) return undefined;
      const evidence = refinements.prove(statement.left.args.at(-1)!, statement.left.pred, statement.left.args.slice(0, -1));
      if (!evidence) return undefined;
      result = impElim(result, evidence);
    }
  };
  const record = kernel.recursiveFunctions.get(term.fn);
  if (!record) {
    // A power named through a definition, whose body is a recursive power
    // at the definition's last parameter, unfolds to that power.
    const explicit = kernel.functionBodies.get(term.fn);
    const body = explicit?.body;
    if (!explicit || explicit.parameters.length !== term.args.length || body?.tag !== "app" ||
        !kernel.recursiveFunctions.has(body.fn) || body.args.at(-1)?.tag !== "var" ||
        (body.args.at(-1) as Extract<Term, { tag: "var" }>).name !== explicit.parameters.at(-1)) return undefined;
    const unfolded = relieve(at(definition(term.fn), ...term.args));
    if (!unfolded) return undefined;
    const statement = kernel.checkProof(unfolded, assumptions);
    if (statement.tag !== "eq" || !termEquals(statement.left, term) || statement.right.tag !== "app" ||
        !kernel.recursiveFunctions.has(statement.right.fn) ||
        naturalValue(statement.right.args.at(-1) ?? v("")) !== exponent) return undefined;
    const inner = expandLiteralPower(kernel, statement.right, assumptions, refinements);
    return inner ? { term: inner.term, proof: calc(unfolded, inner.proof) } : undefined;
  }
  const last = term.args.length - 1;
  if (record.decreasingParameter !== last || record.equations.length !== 2) return undefined;
  const rootOf = (index: number): string | undefined => {
    const root = record.equations[index]!.patterns[last];
    return root?.tag === "ctor" ? root.name : undefined;
  };
  const zeroIndex = [0, 1].find(index => rootOf(index) === "zero");
  const succIndex = [0, 1].find(index => rootOf(index) === "succ");
  if (zeroIndex === undefined || succIndex === undefined) return undefined;
  if (!record.equations.every(item => item.patterns.slice(0, last).every(pattern => pattern.tag === "bind"))) return undefined;
  const succRoot = record.equations[succIndex]!.patterns[last]!;
  if (succRoot.tag !== "ctor" || succRoot.args.length !== 1 || succRoot.args[0]!.tag !== "bind") return undefined;
  const leading = term.args.slice(0, last);
  const call = (power: Term): Term => app(term.fn, ...leading, power);
  // The numeral exponent in the form the equation's left side has.
  const bridge = (from: Term, to: Term): Proof | undefined => {
    if (termEquals(from, to)) return undefined;
    try { return congr(term.fn, ...leading.map(refl), kernel.proveComputation(from, to)); } catch { return undefined; }
  };
  const expand = (power: bigint): { readonly term: Term; readonly proof: Proof } | undefined => {
    if (power === 0n) {
      const base = relieve(at(definition(term.fn, `equation.${zeroIndex}`), ...leading));
      if (!base) return undefined;
      const statement = kernel.checkProof(base, assumptions);
      if (statement.tag !== "eq" || statement.left.tag !== "app" || statement.left.fn !== term.fn) return undefined;
      const step = bridge(nat(0n), statement.left.args[last]!);
      if (!termEquals(statement.left, call(statement.left.args[last]!))) return undefined;
      return { term: statement.right, proof: step ? calc(step, base) : base };
    }
    const equation = relieve(at(definition(term.fn, `equation.${succIndex}`), ...leading, nat(power - 1n)));
    if (!equation) return undefined;
    const statement = kernel.checkProof(equation, assumptions);
    if (statement.tag !== "eq" || statement.left.tag !== "app" || statement.left.fn !== term.fn ||
        !termEquals(statement.left, call(statement.left.args[last]!))) return undefined;
    const step = bridge(nat(power), statement.left.args[last]!);
    if (statement.right.tag !== "app") return undefined;
    const recursive = call(nat(power - 1n));
    const positions = statement.right.args.flatMap((argument, index) => termEquals(argument, recursive) ? [index] : []);
    if (positions.length !== 1) return undefined;
    const inner = expand(power - 1n);
    if (!inner) return undefined;
    const replaced = app(statement.right.fn, ...statement.right.args.map((argument, index) => index === positions[0] ? inner.term : argument));
    const lifted = congr(statement.right.fn, ...statement.right.args.map((argument, index) => index === positions[0] ? inner.proof : refl(argument)));
    return { term: replaced, proof: step ? calc(step, equation, lifted) : calc(equation, lifted) };
  };
  const result = expand(exponent);
  if (!result) return undefined;
  const bridged = bridge(term.args[last]!, nat(exponent));
  return bridged ? { term: result.term, proof: calc(bridged, result.proof) } : result;
}

export interface SemiringMonomial { readonly factors: readonly Term[] }

export interface SemiringNormalForm {
  readonly term: Term;
  readonly proof: Proof;
  readonly monomials: readonly SemiringMonomial[];
}
