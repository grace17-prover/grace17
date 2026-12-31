// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { simpAtTactic, simpTactic, simpaTactic } from "../tactics/simp.ts";
import { rewriteTactic, unfoldTactic } from "../tactics/rewrite.ts";
import { finiteInductionTactic, membershipInductionTactic } from "../tactics/induction.ts";
import { refineTactic } from "../tactics/refine.ts";
import { ringNormalFormTactic, ringTactic, ringWithTactic } from "../tactics/ring.ts";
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

/** What casesConjunctionTactic reads of the tactic engine's state for the step it runs. */
export interface CasesConjunctionTacticContext {
  readonly casesConjunction: readonly (string | undefined)[] | null;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly line: SourceLine;
  readonly name: string;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly subjectProof: (text: string) => LocalProof;
}

/** cases h with ⟨a, b⟩ on a conjunction: its parts as facts. */
export function casesConjunctionTactic(context: CasesConjunctionTacticContext): void {
  const { casesConjunction, current, goal, line, name, replaceWith, subjectProof } = context;
  const source = casesConjunction[1]!;
  const leftName = casesConjunction[2]!.trim();
  const rightName = casesConjunction[3]!.trim();
  if (![leftName, rightName].every(name => SIMPLE_IDENTIFIER.test(name))) throw new SurfaceError(line.number, "malformed conjunction case names");
  const local = subjectProof(source);
  if (local.formula.tag !== "and") throw new SurfaceError(line.number, `cases requires ${source} to prove a conjunction`);
  const locals = new Map(current.locals);
  locals.set(leftName, { formula: local.formula.left, proof: andElimLeft(local.proof) });
  locals.set(rightName, { formula: local.formula.right, proof: andElimRight(local.proof) });
  replaceWith(line, [{ goal: current.goal, locals }], ([proof]) => proof!);
}

/** What byCasesTactic reads of the tactic engine's state for the step it runs. */
export interface ByCasesTacticContext {
  readonly assumptions: readonly Formula[];
  readonly byCases: readonly (string | undefined)[] | null;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** by_cases h : P: the two cases P and ¬P. */
export function byCasesTactic(context: ByCasesTacticContext): void {
  const { assumptions, byCases, current, goal, kernel, line, replaceWith, scope, variables } = context;
  const name = byCases[1] ?? "h";
  if (current.locals.has(name)) throw new SurfaceError(line.number, `local proof ${name} already exists`);
  const proposition = parseFormula(byCases[2]!, kernel, variables, line.number, scope);
  const branch = (formula: Formula) => {
    const locals = new Map(current.locals);
    locals.set(name, { formula, proof: assume(formula) });
    return { goal: current.goal, assumptions: [...current.assumptions, formula], locals };
  };
  replaceWith(line, [branch(proposition), branch(not(proposition))],
    ([positive, negative]) => orElim(excludedMiddle(proposition), positive!, negative!));
}

/** What disjunctionCasesTactic reads of the tactic engine's state for the step it runs. */
export interface DisjunctionCasesTacticContext {
  readonly alternativePatterns: readonly string[];
  readonly assumptions: readonly Formula[];
  readonly current: TacticGoal;
  readonly destructureState: (line: SourceLine, current: Pick<TacticGoal, "goal" | "assumptions" | "locals">, pattern: DestructurePattern, sourceFormula: Formula, sourceProof: Proof, replaceableName?: string, shadowLocals?: boolean) => DestructuredState;
  readonly disjunctionCases: readonly (string | undefined)[] | null;
  readonly expandSplits: (line: SourceLine, state: DestructuredState) => { branches: DestructuredState[]; combine: (proofs: readonly Proof[]) => Proof };
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly subjectProof: (text: string) => LocalProof;
}

/** cases h with a | b on a disjunction: one goal for each alternative. */
export function disjunctionCasesTactic(context: DisjunctionCasesTacticContext): void {
  const { alternativePatterns, assumptions, current, destructureState, disjunctionCases, expandSplits, goal, kernel, line, replaceWith, scope, subjectProof } = context;
  const source = disjunctionCases[1]!;
  const patterns = alternativePatterns.map(item => {
    try {
      return parseDestructurePattern(item, line.number);
    } catch {
      throw new SurfaceError(line.number, "malformed disjunction case names");
    }
  });
  const names = patterns.map(item => item.tag === "bind" ? item.name : "_");
  let local = subjectProof(source);
  // A defined predicate splits through its definition.
  if (local.formula.tag === "pred") {
    const unfolded = unfoldPredicateFact(kernel, scope, line.number, local, current.assumptions, ["or"]);
    if (unfolded) local = unfolded;
  }
  const alternatives: Formula[] = [];
  const collectAlternatives = (formula: Formula): void => {
    if (formula.tag === "or") {
      collectAlternatives(formula.left);
      collectAlternatives(formula.right);
    } else alternatives.push(formula);
  };
  if (names.length === 2 && local.formula.tag === "or") {
    alternatives.push(local.formula.left, local.formula.right);
  } else collectAlternatives(local.formula);
  if (alternatives.length !== names.length) {
    throw new SurfaceError(line.number,
      `cases has ${names.length} names but ${source} has ${alternatives.length} alternatives`);
  }
  const combines: ((proofs: readonly Proof[]) => Proof)[] = [];
  const counts: number[] = [];
  const specifications = alternatives.flatMap((alternative, index) => {
    const pattern = patterns[index]!;
    const assumptions = [...current.assumptions, alternative];
    if (pattern.tag === "bind") {
      const locals = new Map(current.locals);
      if (pattern.name !== "_") locals.set(pattern.name, { formula: alternative, proof: assume(alternative) });
      combines.push(([proof]) => proof!);
      counts.push(1);
      return [{ goal: current.goal, assumptions, locals }];
    }
    const state = destructureState(line, { goal: current.goal, assumptions, locals: current.locals },
      pattern, alternative, assume(alternative), undefined, true);
    // A pattern with alternatives of its own opens further branches.
    const expanded = expandSplits(line, state);
    combines.push(expanded.combine);
    counts.push(expanded.branches.length);
    return expanded.branches.map(branch => ({ goal: branch.goal, assumptions: branch.assumptions, locals: branch.locals }));
  });
  replaceWith(line, specifications, branches => {
    let offset = 0;
    const proofs = combines.map((combine, index) => {
      const slice = branches.slice(offset, offset + counts[index]!);
      offset += counts[index]!;
      return combine(slice);
    });
    if (names.length === 2) {
      if (local.formula.tag !== "or") throw new Error("malformed disjunction");
      return orElim(local.proof, proofs[0]!, proofs[1]!);
    }
    let cursor = 0;
    const assemble = (formula: Formula, disjunction: Proof): Proof => {
      if (formula.tag !== "or") return proofs[cursor++]!;
      return orElim(disjunction,
        assemble(formula.left, assume(formula.left)),
        assemble(formula.right, assume(formula.right)));
    };
    return assemble(local.formula, local.proof);
  });
}
