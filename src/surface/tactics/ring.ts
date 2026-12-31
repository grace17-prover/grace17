// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { arithmeticTactic } from "../tactics/arithmetic.ts";
import { closingBracket, requiresClause } from "../declaration-syntax.ts";
import { afterHead, bracketed, isIdentifier, leadingIdentifier, simpRules, splitAtFirstWord, splitAtToken, splitAtWord, tacticStep } from "../tactic-syntax.ts";
import { NameResolutionIndex, AmbiguousNameError } from "../../name-resolution.ts";
import { resolveImportName } from "../../module-names.ts";
import { and, app, bottom, canonical, canonicalDigest, clearInternedNodes, containsFunction, eq, exists, forall, foralls, firstDifference, formulaEquals, formulaCanonical, freeFormulaVariables, freeTermVariables, iff, imp, nat, naturalValue, not, or, pred, substituteFormula, substituteTerm, termCanonical, termEquals, v, type Formula, type Term } from "../../ast.ts";
import { sha256Hex } from "../../hash.ts";
import { bodyAt, domainOf, lambdaContent, lambdaExtensionality, lambdasAvailable, lambdaValueAt, liftedInFormula, liftLambda, proveBoundedTyping, proveLambdaTyping, proveSumMembership, proveSumTyping } from "../../lambda.ts";
import { bind, ctor, isLiftedSymbol, Kernel, KernelError, type ConstructorSpec, type DatatypeRecord, type DefinitionRecord, type EvaluationStats, type KernelAdmissionEvent, type Pattern, type RecursiveEquation } from "../../kernel.ts";
import { compute,
  andElimLeft, andElimRight, andIntro, assume, at, axiom, calc, congr, definition, dne, eqElim, existsElim, existsIntro,
  falseElim, forallElim, forallIntro, iffIntro, iffElimLeft, iffElimRight, impElim, impIntro, induction, orElim,
  orIntroLeft, orIntroRight, rationalClassCompute, refl, symm, trans, wellFoundedInduction,
  theorem, type Proof,
} from "../../proof.ts";
import { CARRIER_ARGUMENT_FUNCTIONS, conditionDisplay, formatFormula, formatTerm, registerConditionDisplay, fromSuperscript, registerStructureMember, ringNumeralValue, structureMember, structureProjection as structureFieldSymbol, type CarrierNotation, type FunctionNotation, type OperationNotation, type PredicateNotation, type PrettyOptions, type RingNotation, type RingPiece, type ScopedArgument } from "../../pretty.ts";
import { evaluateNative, nativeValueToTerm } from "../../runtime.ts";
import { InstanceResolutionError, InstanceResolutionLimitError, instancePredicates, prepareInstanceProver, prepareRefinementProver, proveRefinement, type InstanceProver, type InstanceSynthesisResult, type RefinementProver, forkTypeIndex, moveTypeIndex,
  functionValueSorts, isBindingPredicate, isTransparentPredicate, openGuardFact, proveClosedDisequality, proveLiteralDisequality, proveLiteralDistinctnessGoal, refuteLiteralEquation, registerGuardPredicate,
  type GuardFact, type ScopeVisibility,
} from "../../type-system.ts";
import { asUserRewrite, betaReduceTerm, closedNumeralEquation, matchFormula, normalizeLambdas, replaceFormulaTerm, withCarrierMembership, withSuccessorAlignment } from "../../tactics.ts";
import { createSimpSession, prepareRewrites, rewriteFact, simplifyFactThroughLambdas, rewriteGoal, RewriteMismatch, settle, simplifyEqualityFact, simplifyEqualityGoal, simplifyFormulaFact, simplifyFormulaGoal, boundedComputation, unfoldedSize, withinComputeBudget, DEFAULT_COMPUTE_BUDGET, type BackchainOptions, type GoalRewrite, type PreparedRewrites, type SettleStats } from "../../tactics.ts";
import { excludedMiddle, proveCongruence, proveTautology } from "../../decision-procedures.ts";
import { proveFirstOrder } from "../../first-order.ts";
import { integerEqualitySplits, proveRealLinearArithmetic, unplacedRealAtoms, type RealLinearArithmeticContext } from "../../real-linarith.ts";
import { proveRationalLinearArithmetic } from "../../rational-linarith.ts";
import { decideFiniteSet, FiniteDecideError, type FiniteNames } from "../../finite-decide.ts";
import type { ProofNarrativeEntry, TacticScopeEntry, TacticStateSnapshot, TacticSuggestion, TacticTrace, TacticTraceStep } from "../../tactic-trace.ts";
import { RewriteInstancesError, SurfaceError } from "../errors.ts";
import type { SurfaceScope } from "../types.ts";
import { arithmeticCancellation, surfaceEnvironments, surfaceState } from "../state.ts";
import { SIMPLE_IDENTIFIER, surfaceSymbol } from "../syntax.ts";
import type { Binder, SourceLine } from "../syntax.ts";
import { proofWitnesses } from "../measured.ts";
import { expandUserTactic, formulaMentionsFunction, goalOperationGraphs } from "../structures.ts";
import { registeredArithmeticFacts, registrationTables } from "../registrations.ts";
import { lambdaPointwiseGoal } from "../definitions.ts";
import { admitSorry, finiteInductionCases, finiteInductionShape, parseDestructurePattern, shortName, splitPatternItems, splitTacticLine } from "../theorems.ts";
import type { DestructurePattern, DestructureSplit, DestructuredState, LocalProof, TacticGoal, TacticScriptResult, TacticScriptSeed } from "../theorems.ts";
import { absorbBottom, atomOpeningRule, bridgeDefinition, decideTruthValues, definitionEquations, fieldReadingRules, formulaHasBinder, goalDisplayOptions, isTruth, openedGuardFacts, parseSimpSettings, polynomialArgumentIndices, proveCarrierMembership, readFieldsInFact, readFieldsInGoal, readFieldsInRule, resolveLocalProof, routineGuardPredicate, setBuilderUnfoldHint, truth, truthProof, unfoldFormula, unfoldGoal, unfoldNamedPredicates, unfoldPredicateFact, unfoldPredicateGoal, unfoldThroughout, withNegationEquivalences } from "../tactic-support.ts";
import { applySuggestions, closedLiteralEquation, describeSuggestion, exactSuggestions, foldGoalLiterals, foldLiteralArithmetic, naturalTransport, parseProofExpression, quotientAtomNote, resolveProof, rewriteSuggestions } from "../proof-expressions.ts";
import { arithDisequalitySplit, arithmeticTypingFacts, openedMembershipFacts, orderTypingFacts, predicatesInPlay, replaceFormulaSubterm, replaceSubterm, setBuilderNames, tautologyOpening } from "../cases.ts";
import { closeByClearingDenominators, closeByRingCombination, defaultRingOptions, linearCombinationPieces, normalizeCommutativeRing, numeralInverseCombination, numeralNonzeroProver, prepareCommutativeRing, preparedRingRules, proveNumeralMembership, proveRingConstantMembership } from "../ring.ts";
import type { RingOptions, SemiringMonomial, SemiringNormalForm } from "../ring.ts";
import { cachedComputation, closedNaturalOrder, computationCertificates, naturalLinearArithmeticPresentation, normalizeNaturalSemiring, realComparisonSides, unplacedAtomsClause } from "../natural-arithmetic.ts";
import { defaultGroundRules, defaultSettleRules, defaultSimpRules, notationTypeLabel, qualifyDeclaration, resolveExisting, resolveOptional, resolveRules, scopeVisibility, visibleDeclaration, visibleInfixNotationGroups, visibleInstanceNames } from "../resolution.ts";
import { binderAssumptions, existentialWitness, freshSurfaceVariable, parseBinderGroups, predicateSoftGuardCount, resolveBinderTypes } from "../binders.ts";
import { applicationRule, findTopLevel, findTopLevelWord, formulaLike, lastTopLevelWord, outerParenthesized, parseFormula } from "../formula-parser.ts";
import { constructorClash, ringNumeral, selfMatchingEquation, typedNumeral } from "../sorts.ts";
import { provePositivity, splitConditional } from "../positivity.ts";
import { NATURAL_ADDITION, parseTerm, splitTopLevel, successorTrivial } from "../term-parser.ts";
import { elaborateTacticTheorem } from "../tactic-engine.ts";
import type { TacticStepSyntax } from "../tactic-syntax.ts";

/** What ringTactic reads of the tactic engine's state for the step it runs. */
export interface RingTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly ring: readonly (string | undefined)[] | null;
  readonly ringOptions: RingOptions;
  readonly scope: SurfaceScope;
  readonly visibility: ScopeVisibility;
}

/** ring: an equation of a commutative ring by normalizing both sides, clearing denominators proved nonzero. */
export function ringTactic(context: RingTacticContext): void {
  const { assumptions, close, current, kernel, line, ring, ringOptions, scope, visibility } = context;
  if (!ring[1] && current.goal.tag === "eq") {
    const session = prepareCommutativeRing(kernel, [current.goal.left, current.goal.right],
      current.assumptions, [...current.locals.values()].map(item => item.proof), scope, line.number,
      { ...ringOptions, nonzero: numeralNonzeroProver(kernel, current, line, scope) });
    const generic = session?.normalize([current.goal.left, current.goal.right]);
    if (generic) {
      if (termEquals(generic[0]!.term, generic[1]!.term)) {
        close(line, calc(generic[0]!.proof, symm(generic[1]!.proof)));
        return;
      }
      // Sides that differ by the inverses of numeral literals, x / 2 +
      // x / 2 against x, meet through the cancellation laws k * k⁻¹ = 1.
      const inverse = numeralInverseCombination(kernel, session!, current.assumptions, current.goal.left, current.goal.right);
      const cancelled = inverse && closeByRingCombination(kernel, session!, current.goal.left, current.goal.right, inverse, current.assumptions);
      if (cancelled) { close(line, cancelled); return; }
      // Match an available equality modulo the same checked normalizer.
      // This mirrors Nat ring's existing contextual equality behavior;
      // it does not search for combinations of hypotheses.
      let matched: Proof | undefined;
      const goalVariables = freeFormulaVariables(current.goal);
      for (const local of current.locals.values()) {
        if (local.formula.tag !== "eq" ||
            ![...freeFormulaVariables(local.formula)].some(variable => goalVariables.has(variable))) continue;
        const normalized = normalizeCommutativeRing(kernel, [local.formula.left, local.formula.right],
          current.assumptions, [...current.locals.values()].map(item => item.proof), scope, line.number, ringOptions);
        if (!normalized) continue;
        const equality = calc(symm(normalized[0]!.proof), local.proof, normalized[1]!.proof);
        if (termEquals(generic[0]!.term, normalized[0]!.term) &&
            termEquals(generic[1]!.term, normalized[1]!.term)) matched = equality;
        else if (termEquals(generic[0]!.term, normalized[1]!.term) &&
            termEquals(generic[1]!.term, normalized[0]!.term)) matched = symm(equality);
        if (matched) break;
      }
      if (!matched) {
        // Division by a term proved nonzero: clear the denominators.
        const cleared = closeByClearingDenominators(kernel, current, line, scope, ringOptions);
        if (cleared.proof) { close(line, cleared.proof); return; }
        throw new SurfaceError(line.number, `the two ring polynomials have different normal forms${
          cleared.note ?? quotientAtomNote(kernel, current.goal, scope)}`);
      }
      close(line, calc(generic[0]!.proof, matched, symm(generic[1]!.proof)));
      return;
    }
  }
  // Local Nat(t) and t ∈ ℕ facts type the opaque atoms of the goal.
  const polynomialRefinements = prepareRefinementProver(kernel, current.assumptions,
    arithmeticTypingFacts(current.locals), visibility);
  if (ring[1]) {
    const local = current.locals.get(ring[1]);
    if (!local) throw new SurfaceError(line.number, `unknown local proof ${ring[1]}`);
    if (local.formula.tag !== "eq") throw new SurfaceError(line.number, "ring at requires an equality hypothesis");
    const generic = normalizeCommutativeRing(kernel, [local.formula.left, local.formula.right],
      current.assumptions, [...current.locals.values()].map(item => item.proof), scope, line.number);
    const left = generic?.[0] ?? normalizeNaturalSemiring(kernel, local.formula.left, line.number, scope, current.assumptions, polynomialRefinements);
    const right = generic?.[1] ?? normalizeNaturalSemiring(kernel, local.formula.right, line.number, scope, current.assumptions, polynomialRefinements);
    current.locals.set(ring[1], {
      formula: eq(left.term, right.term),
      proof: calc(symm(left.proof), local.proof, right.proof),
    });
    return;
  }
  if (current.goal.tag !== "eq") throw new SurfaceError(line.number, "ring requires an equality goal");
  // No commutative ring has the goal's operations, so ring falls back to
  // natural arithmetic. When the goal is written with structure
  // operations, a failure there is about the missing ring, not about the
  // natural-number lemmas the fallback would use.
  const structureOperations = [...new Set(goalOperationGraphs(current.goal).map(term => formatTerm(term)))];
  let goalLeft: { term: Term; proof: Proof };
  let goalRight: { term: Term; proof: Proof };
  try {
    goalLeft = normalizeNaturalSemiring(kernel, current.goal.left, line.number, scope, current.assumptions, polynomialRefinements);
    goalRight = normalizeNaturalSemiring(kernel, current.goal.right, line.number, scope, current.assumptions, polynomialRefinements);
  } catch (error) {
    if (!structureOperations.length || !(error instanceof SurfaceError)) throw error;
    throw new SurfaceError(line.number, `ring found no commutative ring with the operations ${structureOperations.slice(0, 3).join(", ")}; ` +
      "add a hypothesis such as CommRing(R), or one of a structure that extends it, so that an instance supplies IsCommRing for them");
  }
  if (termEquals(goalLeft.term, goalRight.term)) {
    close(line, calc(goalLeft.proof, symm(goalRight.proof)));
    return;
  }
  const goalVariables = freeFormulaVariables(current.goal);
  let closedFromEquality = false;
  for (const item of current.locals.values()) {
    if (item.formula.tag !== "eq" ||
        ![...freeFormulaVariables(item.formula)].some(variable => goalVariables.has(variable))) continue;
    const factLeft = normalizeNaturalSemiring(kernel, item.formula.left, line.number, scope, current.assumptions, polynomialRefinements);
    const factRight = normalizeNaturalSemiring(kernel, item.formula.right, line.number, scope, current.assumptions, polynomialRefinements);
    if (termEquals(goalLeft.term, factLeft.term) && termEquals(factRight.term, goalRight.term)) {
      close(line, calc(goalLeft.proof, symm(factLeft.proof), item.proof, factRight.proof, symm(goalRight.proof)));
      closedFromEquality = true;
      break;
    }
    if (termEquals(goalLeft.term, factRight.term) && termEquals(factLeft.term, goalRight.term)) {
      close(line, calc(goalLeft.proof, symm(factRight.proof), symm(item.proof), factLeft.proof, symm(goalRight.proof)));
      closedFromEquality = true;
      break;
    }
  }
  if (closedFromEquality) return;
  const relevantEqualities: Proof[] = [];
  for (const item of current.locals.values()) {
    if (item.formula.tag === "eq" && !termEquals(item.formula.left, item.formula.right) &&
        [...freeFormulaVariables(item.formula)].some(variable => goalVariables.has(variable))) {
      relevantEqualities.push(item.proof);
    }
  }
  // The typing facts reach settle's guard prover only; they are not
  // equalities, so they add no rewrite.
  close(line, settle(kernel, current.goal, {
    using: preparedRingRules(kernel, line.number, scope), assumptions: current.assumptions, visibility,
    facts: [...relevantEqualities, ...arithmeticTypingFacts(current.locals)],
    useContextEqualities: false, fuel: 50_000,
  }));
}

/** What ringNormalFormTactic reads of the tactic engine's state for the step it runs. */
export interface RingNormalFormTacticContext {
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly ringNormalForm: readonly (string | undefined)[] | null;
  readonly scope: SurfaceScope;
  readonly visibility: ScopeVisibility;
}

/** ring_nf: the goal or a fact in the ring normal form. */
export function ringNormalFormTactic(context: RingNormalFormTacticContext): void {
  const { close, current, kernel, line, replaceWith, ringNormalForm, scope, visibility } = context;
  const normalizeTerms = (terms: readonly Term[]) =>
    normalizeCommutativeRing(kernel, terms, current.assumptions,
      [...current.locals.values()].map(item => item.proof), scope, line.number);
  // Local Nat(t) and t ∈ ℕ facts type the opaque atoms of the goal.
  const polynomialRefinements = prepareRefinementProver(kernel, current.assumptions,
    arithmeticTypingFacts(current.locals), visibility);
  if (ringNormalForm[1]) {
    const local = current.locals.get(ringNormalForm[1]);
    if (!local) throw new SurfaceError(line.number, `unknown local proof ${ringNormalForm[1]}`);
    if (local.formula.tag === "eq") {
      const generic = normalizeTerms([local.formula.left, local.formula.right]);
      const left = generic?.[0] ?? normalizeNaturalSemiring(kernel, local.formula.left, line.number, scope, current.assumptions, polynomialRefinements);
      const right = generic?.[1] ?? normalizeNaturalSemiring(kernel, local.formula.right, line.number, scope, current.assumptions, polynomialRefinements);
      current.locals.set(ringNormalForm[1], {
        formula: eq(left.term, right.term),
        proof: calc(symm(left.proof), local.proof, right.proof),
      });
      return;
    }
    if (local.formula.tag !== "pred") {
      throw new SurfaceError(line.number, "ring_nf at requires an equality or predicate hypothesis");
    }
    // Replace each argument in its own position: a rewrite rule for one
    // argument must not touch its occurrences inside the others.
    let normalizedFormula: Formula = local.formula;
    let normalizedProof = local.proof;
    const indices = polynomialArgumentIndices(local.formula);
    const generic = normalizeTerms(indices.map(index => local.formula.args[index]!));
    const forbidden = freeFormulaVariables(local.formula);
    let placeholder = "__ring_nf";
    while (forbidden.has(placeholder)) placeholder += "_";
    for (const [position, index] of indices.entries()) {
      const argument = local.formula.args[index]!;
      const result = generic?.[position] ??
        normalizeNaturalSemiring(kernel, argument, line.number, scope, current.assumptions, polynomialRefinements);
      if (termEquals(argument, result.term)) continue;
      if (normalizedFormula.tag !== "pred") break;
      const motive = pred(normalizedFormula.pred,
        ...normalizedFormula.args.map((item, slot) => slot === index ? v(placeholder) : item));
      normalizedProof = eqElim(result.proof, placeholder, motive, normalizedProof);
      normalizedFormula = pred(normalizedFormula.pred,
        ...normalizedFormula.args.map((item, slot) => slot === index ? result.term : item));
    }
    current.locals.set(ringNormalForm[1], { formula: normalizedFormula, proof: normalizedProof });
    return;
  }
  if (current.goal.tag === "eq") {
    const generic = normalizeTerms([current.goal.left, current.goal.right]);
    const left = generic?.[0] ?? normalizeNaturalSemiring(kernel, current.goal.left, line.number, scope, current.assumptions, polynomialRefinements);
    const right = generic?.[1] ?? normalizeNaturalSemiring(kernel, current.goal.right, line.number, scope, current.assumptions, polynomialRefinements);
    // Sides with the same normal form close the goal outright.
    if (termEquals(left.term, right.term)) { close(line, calc(left.proof, symm(right.proof))); return; }
    replaceWith(line, [{ goal: eq(left.term, right.term) }], ([proof]) =>
      calc(left.proof, proof!, symm(right.proof)));
    return;
  }
  if (current.goal.tag !== "pred") {
    throw new SurfaceError(line.number, "ring_nf requires an equality or predicate goal");
  }
  let goal = current.goal as Formula;
  let lift = (proof: Proof): Proof => proof;
  const indices = polynomialArgumentIndices(current.goal);
  const generic = normalizeTerms(indices.map(index => current.goal.args[index]!));
  for (const [position, index] of indices.entries()) {
    const argument = current.goal.args[index]!;
    const result = generic?.[position] ??
      normalizeNaturalSemiring(kernel, argument, line.number, scope, current.assumptions, polynomialRefinements);
    if (termEquals(argument, result.term)) continue;
    const rewritten = rewriteGoal(kernel, goal, result.proof, current.assumptions,
      [...current.locals.values()].map(item => item.proof), false, false, undefined, visibility);
    goal = rewritten.goal;
    const previous = lift;
    lift = proof => previous(rewritten.lift(proof));
  }
  replaceWith(line, [{ goal }], ([proof]) => lift(proof!));
}

/** What ringWithTactic reads of the tactic engine's state for the step it runs. */
export interface RingWithTacticContext {
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly have: readonly (string | undefined)[] | null;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly name: string;
  readonly ringWith: readonly (string | undefined)[] | null;
  readonly scope: SurfaceScope;
  readonly step: TacticStepSyntax;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** ring [h₁, h₂]: ring after rewriting with the listed equations. */
export function ringWithTactic(context: RingWithTacticContext): void {
  const { close, current, have, kernel, line, name, ringWith, scope, step, variables, visibility } = context;
  if (current.goal.tag !== "eq") throw new SurfaceError(line.number, "ring [rules] requires an equality goal");
  const presentation = naturalLinearArithmeticPresentation(kernel, line.number, scope);
  const refinements = prepareRefinementProver(kernel, current.assumptions,
    arithmeticTypingFacts(current.locals), visibility);
  const normalize = (term: Term): SemiringNormalForm =>
    normalizeNaturalSemiring(kernel, term, line.number, scope, current.assumptions, refinements);
  interface Monomial { coefficient: bigint; readonly atoms: Map<string, { readonly term: Term; power: number }> }
  interface Rule { readonly name: string; readonly left: SemiringNormalForm; readonly right: SemiringNormalForm; readonly proof: Proof }
  const monomialOf = (item: SemiringMonomial): Monomial => {
    const result: Monomial = { coefficient: 1n, atoms: new Map() };
    for (const factor of item.factors) {
      const value = factor.tag === "nat" ? naturalValue(factor) : undefined;
      if (value !== undefined) { result.coefficient *= value; continue; }
      const key = termCanonical(factor);
      const entry = result.atoms.get(key);
      if (entry) entry.power += 1; else result.atoms.set(key, { term: factor, power: 1 });
    }
    return result;
  };
  const atomsKey = (monomial: Monomial): string =>
    [...monomial.atoms.entries()].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)).map(([key, entry]) => `${key}^${entry.power}`).join("*");
  const divide = (divisor: Monomial, monomial: Monomial): Monomial | undefined => {
    if (monomial.coefficient % divisor.coefficient !== 0n) return undefined;
    const atoms = new Map([...monomial.atoms].map(([key, entry]) => [key, { term: entry.term, power: entry.power }]));
    for (const [key, entry] of divisor.atoms) {
      const have = atoms.get(key);
      if (!have || have.power < entry.power) return undefined;
      if (have.power === entry.power) atoms.delete(key); else have.power -= entry.power;
    }
    return { coefficient: monomial.coefficient / divisor.coefficient, atoms };
  };
  const times = (left: Monomial, right: Monomial): Monomial => {
    const atoms = new Map([...left.atoms].map(([key, entry]) => [key, { term: entry.term, power: entry.power }]));
    for (const [key, entry] of right.atoms) {
      const have = atoms.get(key);
      if (have) have.power += entry.power; else atoms.set(key, { term: entry.term, power: entry.power });
    }
    return { coefficient: left.coefficient * right.coefficient, atoms };
  };
  const subtract = (whole: readonly Monomial[], part: readonly Monomial[]): Monomial[] | undefined => {
    const result = new Map(whole.map(item => [atomsKey(item), { coefficient: item.coefficient, atoms: item.atoms }]));
    for (const item of part) {
      const have = result.get(atomsKey(item));
      if (!have || have.coefficient < item.coefficient) return undefined;
      if (have.coefficient === item.coefficient) result.delete(atomsKey(item)); else have.coefficient -= item.coefficient;
    }
    return [...result.values()];
  };
  const monomialTerm = (monomial: Monomial): Term => {
    const factors: Term[] = [];
    if (monomial.coefficient !== 1n || monomial.atoms.size === 0) factors.push(nat(monomial.coefficient));
    for (const entry of monomial.atoms.values()) for (let index = 0; index < entry.power; index += 1) factors.push(entry.term);
    return factors.slice(0, -1).reduceRight<Term>((tail, head) => app(presentation.mul, head, tail), factors.at(-1)!);
  };
  const sumTerm = (terms: readonly Term[]): Term =>
    terms.slice(0, -1).reduceRight<Term>((tail, head) => app(presentation.add, head, tail), terms.at(-1)!);
  let rules: Rule[] = splitTopLevel(ringWith[1]!, ",").map(item => item.trim()).filter(Boolean).map(name => {
    const proof = parseProofExpression(kernel, name, current, variables, line.number, scope);
    const formula = kernel.checkProof(proof, current.assumptions);
    if (formula.tag !== "eq") throw new SurfaceError(line.number, `ring rule ${name} must be an equation`);
    const left = normalize(formula.left);
    const right = normalize(formula.right);
    if (left.monomials.length === 0) throw new SurfaceError(line.number, `ring rule ${name} has a zero left side`);
    return { name, left, right, proof: calc(symm(left.proof), proof, right.proof) };
  });
  const reduce = (start: Term, using: readonly Rule[]): { readonly term: Term; readonly proof: Proof } => {
    let term = start;
    let chain: Proof | undefined;
    for (let fuel = 0; fuel < 64; fuel += 1) {
      const form = normalize(term);
      const polynomial = form.monomials.map(monomialOf);
      let found: { readonly rule: Rule; readonly quotient: Monomial; readonly rest: Monomial[] } | undefined;
      search: for (const rule of using) {
        const left = rule.left.monomials.map(monomialOf);
        for (const pivot of left) for (const monomial of polynomial) {
          const quotient = divide(pivot, monomial);
          if (!quotient) continue;
          const rest = subtract(polynomial, left.map(item => times(quotient, item)));
          if (rest) { found = { rule, quotient, rest }; break search; }
        }
      }
      if (!found) break;
      const product = app(presentation.mul, monomialTerm(found.quotient), found.rule.left.term);
      const exposed = found.rest.length ? app(presentation.add, product, sumTerm(found.rest.map(monomialTerm))) : product;
      const exposedForm = normalize(exposed);
      if (!termEquals(exposedForm.term, form.term)) throw new SurfaceError(line.number, `ring [rules] could not expose ${found.rule.name} in ${formatTerm(term)}`);
      let placeholder = "__ring_rule";
      const forbidden = new Set([...freeTermVariables(exposed), ...freeTermVariables(found.rule.right.term)]);
      while (forbidden.has(placeholder)) placeholder += "_";
      const hole = app(presentation.mul, monomialTerm(found.quotient), v(placeholder));
      const withHole = found.rest.length ? app(presentation.add, hole, sumTerm(found.rest.map(monomialTerm))) : hole;
      const rewritten = substituteTerm(withHole, placeholder, found.rule.right.term);
      const step = calc(form.proof, symm(exposedForm.proof), eqElim(found.rule.proof, placeholder, eq(exposed, withHole), refl(exposed)));
      chain = chain ? calc(chain, step) : step;
      term = rewritten;
    }
    return { term, proof: chain ?? refl(start) };
  };
  // The rules reduce one another first: a step law stated with (n + 1)!
  // is usable on a goal in terms of n! once the factorial law has been
  // applied inside it.
  for (let round = 0; round < 8; round += 1) {
    let changed = false;
    rules = rules.map((rule, index) => {
      const others = rules.filter((_, position) => position !== index);
      const leftReduced = reduce(rule.left.term, others);
      const rightReduced = reduce(rule.right.term, others);
      if (termEquals(leftReduced.term, rule.left.term) && termEquals(rightReduced.term, rule.right.term)) return rule;
      changed = true;
      const left = normalize(leftReduced.term);
      const right = normalize(rightReduced.term);
      if (left.monomials.length === 0) throw new SurfaceError(line.number, `ring rule ${rule.name} reduces to a zero left side`);
      return { name: rule.name, left, right, proof: calc(symm(left.proof), symm(leftReduced.proof), rule.proof, rightReduced.proof, right.proof) };
    });
    if (!changed) break;
  }
  const left = reduce(current.goal.left, rules);
  const right = reduce(current.goal.right, rules);
  const leftForm = normalize(left.term);
  const rightForm = normalize(right.term);
  if (!termEquals(leftForm.term, rightForm.term)) {
    throw new SurfaceError(line.number,
      `ring [rules] did not close the goal; the sides reduce to ${formatTerm(leftForm.term)} and ${formatTerm(rightForm.term)}`);
  }
  close(line, calc(left.proof, leftForm.proof, symm(rightForm.proof), symm(right.proof)));
}
