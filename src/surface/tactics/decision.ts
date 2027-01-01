// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { applyTactic, binderHaveTactic, changeTactic, exactTactic, haveTactic, introTactic, introsTactic, localHaveTactic, setTactic, witnessTactic } from "../tactics/hypotheses.ts";
import { byCasesTactic, casesConjunctionTactic, disjunctionCasesTactic } from "../tactics/cases.ts";
import { simpAtTactic, simpTactic, simpaTactic } from "../tactics/simp.ts";
import { rewriteTactic, unfoldTactic } from "../tactics/rewrite.ts";
import { finiteInductionTactic, membershipInductionTactic, relationInductionTactic } from "../tactics/induction.ts";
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

/** What congruenceTactic reads of the tactic engine's state for the step it runs. */
export interface CongruenceTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly congruence: readonly (string | undefined)[] | null;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** cc and congruence [facts]: congruence closure over the facts. */
export function congruenceTactic(context: CongruenceTacticContext): void {
  const { assumptions, close, command, congruence, current, kernel, line, scope, variables, visibility } = context;
  const guards = openedGuardFacts(kernel, current.assumptions, current.locals.values(), visibility);
  if (congruence[1] === undefined) {
    close(line, proveCongruence(kernel, current.goal, current.assumptions,
      [...[...current.locals.values()].map(item => item.proof), ...guards.map(item => item.proof)]));
    return;
  }
  // `cc [h, k, thm at a with facts]`: the listed facts alone, with the
  // opened guard facts, are the equalities the closure chains; a
  // listed theorem is instantiated as a `rw` or `simp` entry is, and
  // its statement joins them.
  const entries = splitTopLevel(congruence[1], ",").map(item => item.trim()).filter(Boolean);
  const listed = entries.map((entry): LocalProof => {
    const local = resolveLocalProof(current.locals, entry, line.number, { kernel, scope, assumptions: current.assumptions });
    if (local) return local;
    let proof: Proof;
    try { proof = parseProofExpression(kernel, entry, current, variables, line.number, scope, {}); }
    catch (error) {
      if (error instanceof SurfaceError && /^[\p{L}_][\p{L}\p{M}\p{N}_.']*$/u.test(entry)) {
        throw new SurfaceError(line.number, `${command.split(/[\s[]/)[0]}: ${entry} is neither a local fact nor a theorem`);
      }
      throw error;
    }
    return { formula: kernel.checkProof(proof, current.assumptions), proof };
  });
  close(line, proveCongruence(kernel, current.goal, current.assumptions, [],
    [...listed, ...guards].map(item => ({ formula: item.formula, proof: item.proof }))));
}

/** What contradictionTactic reads of the tactic engine's state for the step it runs. */
export interface ContradictionTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly visibility: ScopeVisibility;
}

/** contradiction: the goal from contradictory facts. */
export function contradictionTactic(context: ContradictionTacticContext): void {
  const { assumptions, close, command, current, kernel, line, visibility } = context;
  // A fact and its negation, or a fact ⊥, close the goal at once; the
  // search below is for contradictions that take reasoning.
  const facts: LocalProof[] = [
    ...current.assumptions.map(formula => ({ formula, proof: assume(formula) })),
    ...current.locals.values(),
  ];
  let absurdity: Proof | undefined = facts.find(item => item.formula.tag === "bottom")?.proof;
  for (const negation of absurdity ? [] : facts) {
    if (negation.formula.tag !== "imp" || negation.formula.right.tag !== "bottom") continue;
    const negated = negation.formula.left;
    const positive = facts.find(item => formulaEquals(item.formula, negated));
    if (positive) { absurdity = impElim(negation.proof, positive.proof); break; }
    if (negated.tag === "eq" && termEquals(negated.left, negated.right)) { absurdity = impElim(negation.proof, refl(negated.left)); break; }
  }
  if (!absurdity) {
    try {
      absurdity = settle(kernel, bottom, {
        using: [], assumptions: current.assumptions, facts: [...current.locals.values()].map(item => item.proof), visibility,
      });
    } catch {
      throw new SurfaceError(line.number,
        "contradiction found no fact together with its negation, no fact ⊥, and no t ≠ t among the facts, and the search " +
        "could not derive ⊥ from them; derive the contradicting fact with have first, or use exact h with k for ¬P and P");
    }
  }
  close(line, falseElim(current.goal, absurdity));
}

/** What positivityTactic reads of the tactic engine's state for the step it runs. */
export interface PositivityTacticContext {
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly name: string;
  readonly scope: SurfaceScope;
  readonly visibility: ScopeVisibility;
}

/** positivity: 0 < e, 0 ≤ e, e ≠ 0, and memberships in set-builders such as ℝ⁺. */
export function positivityTactic(context: PositivityTacticContext): void {
  const { close, command, current, goal, kernel, line, name, scope, visibility } = context;
  // The conjuncts of memberships in set-builders join the facts, ε ∈ ℝ⁺
  // giving 0 < ε, and a goal t ∈ ℝ⁺ is proved conjunct by conjunct:
  // t ∈ ℝ by the typing rules, 0 < t by positivity.
  const locals = new Map(current.locals);
  openedMembershipFacts(kernel, scope, line.number, current.locals, current.assumptions).forEach((fact, index) => {
    let name = `__memberFact${index}`;
    while (locals.has(name)) name += "'";
    locals.set(name, fact);
  });
  const opened: TacticGoal = { ...current, locals };
  const facts = [...locals.values()].map(item => item.proof);
  const conjunct = (goal: Formula): Proof | undefined => {
    if (goal.tag === "and") {
      const left = conjunct(goal.left), right = left && conjunct(goal.right);
      return left && right ? andIntro(left, right) : undefined;
    }
    const positive = provePositivity(kernel, scope, line, { ...opened, goal }, visibility);
    if (positive) return positive;
    if (goal.tag !== "pred" || !goal.args.length) return undefined;
    try { return proveRefinement(kernel, goal.args.at(-1)!, goal.pred, goal.args.slice(0, -1), current.assumptions, facts, visibility); }
    catch { return undefined; }
  };
  let proof = provePositivity(kernel, scope, line, opened, visibility);
  if (!proof && current.goal.tag === "pred" && current.goal.pred === "in") {
    const opening = atomOpeningRule(kernel, scope, line.number, current.goal);
    if (opening && !opening.guards) {
      try {
        const law = kernel.checkProof(opening.rule, current.assumptions);
        const parts = law.tag === "iff" && formulaEquals(law.left, current.goal) ? conjunct(law.right) : undefined;
        if (parts) proof = impElim(iffElimRight(opening.rule), parts);
      } catch { /* not a law at this goal */ }
    }
  }
  if (!proof) {
    const shown = formatFormula(current.goal, goalDisplayOptions(kernel, scope,
      [...current.assumptions, ...[...current.locals.values()].map(item => item.formula)], [current.goal]));
    throw new SurfaceError(line.number, `positivity could not prove ${shown}; it proves 0 < e, 0 ≤ e, and e ≠ 0 ` +
      "for a real e built from sums, products, quotients, powers, absolute values, square roots, exp, and terms whose sign is a fact in context");
  }
  close(line, proof);
}

/** What computeTactic reads of the tactic engine's state for the step it runs. */
export interface ComputeTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly name: string;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** compute: the goal by evaluating closed terms with the computation rules. */
export function computeTactic(context: ComputeTacticContext): void {
  const { assumptions, close, command, current, goal, kernel, line, name, scope, variables, visibility } = context;
  if (current.goal.tag !== "eq") {
    // A closed order goal over ℕ: both sides are evaluated and the
    // relation is certified through the order's definitions.
    const order = closedNaturalOrder(kernel, current.goal, line.number, scope);
    if (!order) {
      throw new SurfaceError(line.number,
        "compute requires an equality goal, or a closed natural-number order goal a < b, a ≤ b, or a ≠ b");
    }
    const nested = (goal: Formula, script: readonly string[]) => elaborateTacticTheorem(kernel, name, [], [], [], goal,
      script.map(text => ({ number: line.number, text, indent: line.indent + 2 })), scope,
      { assumptions: current.assumptions, locals: current.locals, variables })!.proof;
    if (order.relation !== "notEqual") {
      close(line, nested(current.goal, [`witness ${order.gap}`, "compute"]));
      return;
    }
    // a ≠ b: the smaller side is below the larger, so a = b would put a
    // natural number below itself.
    const irreflexive = resolveOptional("Less.irreflexive", scope, candidate => kernel.theorems.has(candidate)) ??
      [...kernel.theorems.keys()].find(candidate => candidate.endsWith(".Less.irreflexive"));
    if (!irreflexive) {
      throw new SurfaceError(line.number,
        "compute needs Less.irreflexive in scope for a ≠ b; import Grace.Cumulus.Nat.Order");
    }
    const [small, large] = order.leftSmaller ? [order.left, order.right] : [order.right, order.left];
    const below = nested(pred(order.less, small, large), [`witness ${order.gap}`, "compute"]);
    const equal = eq(order.left, order.right);
    let variable = "__compute";
    while (freeTermVariables(large).has(variable)) variable += "_";
    // From small = large, the strict comparison becomes large < large.
    const motive = pred(order.less, v(variable), large);
    const reflexive = eqElim(order.leftSmaller ? assume(equal) : symm(assume(equal)), variable, motive, below);
    let absurd: Proof = at(theorem(irreflexive), large);
    for (;;) {
      const statement = kernel.checkProof(absurd, [...current.assumptions, equal]);
      if (statement.tag !== "imp") break;
      if (formulaEquals(statement.left, pred(order.less, large, large))) { absurd = impElim(absurd, reflexive); break; }
      const guard = statement.left.tag === "pred" && statement.left.args.length > 0
        ? proveRefinement(kernel, statement.left.args.at(-1)!, statement.left.pred, statement.left.args.slice(0, -1),
          current.assumptions, [...current.locals.values()].map(item => item.proof), visibility)
        : undefined;
      if (!guard) throw new SurfaceError(line.number, `compute could not establish ${formatFormula(statement.left)}`);
      absurd = impElim(absurd, guard);
    }
    close(line, impIntro(equal, absurd));
    return;
  }
  const left = current.goal.left, right = current.goal.right;
  if (left.tag === "app" && right.tag === "app" &&
      left.fn === "Grace.Cumulus.Rat.Operations.rationalClass" && right.fn === left.fn) {
    kernel.checkRationalClassEquality(left, right);
    close(line, rationalClassCompute(left, right));
  } else {
    const certificate = cachedComputation(kernel, left, right);
    try { close(line, certificate.proof); }
    catch (error) {
      // A certificate from an earlier check of this process whose
      // definitions have changed since: rebuild it.
      if (!certificate.reused) throw error;
      computationCertificates.delete(certificate.key);
      close(line, kernel.proveComputation(left, right));
    }
  }
}

/** What synthesizeTactic reads of the tactic engine's state for the step it runs. */
export interface SynthesizeTacticContext {
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly visibility: ScopeVisibility;
}

/** synthesize: the goal by instance search. */
export function synthesizeTactic(context: SynthesizeTacticContext): void {
  const { close, command, current, kernel, line, scope, visibility } = context;
  if (current.goal.tag !== "pred" || current.goal.args.length === 0) {
    throw new SurfaceError(line.number, "synthesize requires a predicate goal");
  }
  try {
    const instances = prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope),
      current.assumptions, [...current.locals.values()].map(item => item.proof), {}, visibility);
    const evidence = instances.prove(current.goal.args.at(-1)!, current.goal.pred,
      current.goal.args.slice(0, -1));
    if (!evidence) throw new SurfaceError(line.number,
      `synthesize found no instance for ${formatFormula(current.goal)}`);
    close(line, evidence);
  } catch (error) {
    if (error instanceof InstanceResolutionError || error instanceof InstanceResolutionLimitError) {
      throw new SurfaceError(line.number, error.message);
    }
    throw error;
  }
}

/** What typecheckTactic reads of the tactic engine's state for the step it runs. */
export interface TypecheckTacticContext {
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly visibility: ScopeVisibility;
}

/** typecheck: soft-type and membership goals by the certified typing rules. */
export function typecheckTactic(context: TypecheckTacticContext): void {
  const { close, command, current, goal, kernel, line, scope, visibility } = context;
  // `m ≠ n` between distinct literals is a core refinement fact.
  const distinctLiterals = proveLiteralDistinctnessGoal(kernel, current.goal);
  if (distinctLiterals) { close(line, distinctLiterals); return; }
  if (current.goal.tag === "forall") {
    const bounded = proveBoundedTyping(kernel, current.goal, current.assumptions,
      [...current.locals.values()].map(item => item.proof), visibility);
    if (bounded) { close(line, bounded); return; }
  }
  if (current.goal.tag !== "pred" || current.goal.args.length === 0) {
    // t ∈ A for the carrier of a ring or semiring in scope.
    const member = proveCarrierMembership(kernel, scope, line.number, current.goal, current.assumptions,
      [...current.locals.values()].map(item => item.proof));
    if (member) { close(line, member); return; }
    throw new SurfaceError(line.number, "typecheck requires a soft-type or refinement goal, or ∀ k ∈ S, of one");
  }
  // Unary predicate goals are Tau soft-type queries.  The same certified
  // proof search generalizes to P(parameters..., term); it is
  // independent of mathematical `class` syntax and future type classes.
  // A membership fact in a set-builder, x ∈ H ∩ K, gives the conjuncts
  // its definition states, x ∈ H and x ∈ K, as typing facts.
  const openedFacts = openedMembershipFacts(kernel, scope, line.number, current.locals, current.assumptions).map(item => item.proof);
  const facts = [...[...current.locals.values()].map(item => item.proof), ...openedFacts];
  const typed = (goal: Formula, depth = 0): Proof | undefined => {
    if (goal.tag !== "pred" || goal.args.length === 0) return undefined;
    const direct = proveLambdaTyping(kernel, goal, current.assumptions, facts, visibility) ??
      proveSumTyping(kernel, goal, current.assumptions, facts, visibility) ??
      proveRefinement(kernel, goal.args.at(-1)!, goal.pred, goal.args.slice(0, -1), current.assumptions, facts, visibility) ??
      proveRingConstantMembership(kernel, goal, current.assumptions, facts) ??
      (depth === 0 ? proveNumeralMembership(kernel, goal, current, line, scope) : undefined);
    if (direct || depth > 2 || goal.pred !== "in") return direct;
    // A membership goal whose definition is a conjunction is typed part by part.
    const opening = atomOpeningRule(kernel, scope, line.number, goal);
    if (!opening || opening.guards) return undefined;
    let law: Formula;
    try { law = kernel.checkProof(opening.rule, current.assumptions); } catch { return undefined; }
    if (law.tag !== "iff" || !formulaEquals(law.left, goal) || law.right.tag !== "and") return undefined;
    const prove = (formula: Formula): Proof | undefined => {
      if (formula.tag === "and") {
        const left = prove(formula.left);
        const right = left && prove(formula.right);
        return left && right ? andIntro(left, right) : undefined;
      }
      return typed(formula, depth + 1);
    };
    const parts = prove(law.right);
    return parts ? impElim(iffElimRight(opening.rule), parts) : undefined;
  };
  const evidence = typed(current.goal);
  if (!evidence) {
    const member = proveCarrierMembership(kernel, scope, line.number, current.goal, current.assumptions,
      [...current.locals.values()].map(item => item.proof));
    if (member) { close(line, member); return; }
    throw new SurfaceError(line.number, `typecheck could not infer ${formatFormula(current.goal)}`);
  }
  close(line, evidence);
}

/** What decideTactic reads of the tactic engine's state for the step it runs. */
export interface DecideTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly name: string;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** decide: a closed proposition about finite data decided by evaluation. */
export function decideTactic(context: DecideTacticContext): void {
  const { assumptions, close, command, current, kernel, line, name, scope, variables } = context;
  // Closed statements about finite sets: evaluate, then certify with a
  // generated script over the Cumulus membership lemmas.
  const functionName = (name: string): string | undefined =>
    resolveOptional(name, scope, candidate => kernel.functions.has(candidate));
  const names: FiniteNames = {
    empty: functionName("empty") ?? "empty", pair: functionName("pair") ?? "pair",
    powerset: functionName("powerset") ?? "powerset", succ: functionName("succ") ?? "succ",
    singleton: functionName("singleton"), union2: functionName("union2"), insert: functionName("insert"),
    intersection: functionName("intersection"), difference: functionName("difference"),
    subset: resolveOptional("Subset", scope, candidate => kernel.predicates.has(candidate)),
    cardinality: functionName("cardinality"),
  };
  let script: string[];
  try {
    script = decideFiniteSet(current.goal, names, new Set([...current.variables, ...current.locals.keys()]));
  } catch (error) {
    if (error instanceof FiniteDecideError) throw new SurfaceError(line.number, `decide: ${error.message}`);
    throw error;
  }
  if (typeof process !== "undefined" && process.env?.G17_DECIDE_DEBUG) console.error(script.join("\n"));
  const scriptLines = script.map(text => ({
    number: line.number, text: text.trim(), indent: line.indent + 2 + (text.length - text.trimStart().length),
  })).flatMap(splitTacticLine);
  const nested = elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
    { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!;
  close(line, nested.proof);
}
