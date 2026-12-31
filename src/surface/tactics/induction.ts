// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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

/** What finiteInductionTactic reads of the tactic engine's state for the step it runs. */
export interface FiniteInductionTacticContext {
  readonly current: TacticGoal;
  readonly finiteInduction: readonly (string | undefined)[] | null;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly name: string;
  readonly pending: TacticGoal[];
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** induction S with G a: induction over a finite set, by its empty and insert cases. */
export function finiteInductionTactic(context: FiniteInductionTacticContext): void {
  const { current, finiteInduction, goal, kernel, line, name, pending, replaceWith, scope, variables } = context;
  const [, hypothesisName, memberName, pointName] = finiteInduction as unknown as [string, string, string, string];
  const shape = finiteInductionShape(kernel, line.number, scope);
  const isFinite = (formula: Formula): formula is Formula & { tag: "pred" } =>
    formula.tag === "pred" && formula.pred === shape.finite && formula.args.length === 1 && formula.args[0]!.tag === "var";
  const named = current.locals.get(hypothesisName);
  const fact = named ?? (variables.has(hypothesisName)
    ? current.assumptions.flatMap(formula => isFinite(formula) && (formula.args[0] as { name: string }).name === hypothesisName
      ? [{ formula, proof: assume(formula) }] : []).at(0)
    : undefined);
  if (!fact) throw new SurfaceError(line.number, `unknown hypothesis ${hypothesisName}; induction over a finite set expects a hypothesis Finite(F)`);
  if (!isFinite(fact.formula)) {
    throw new SurfaceError(line.number,
      `induction over a finite set expects a hypothesis Finite(F) for a variable F; ${hypothesisName} proves ${formatFormula(fact.formula)}`);
  }
  const target = fact.formula.args[0] as Term & { tag: "var" };
  const forbidden = new Set<string>(variables);
  freeFormulaVariables(current.goal).forEach(item => forbidden.add(item));
  current.assumptions.forEach(item => freeFormulaVariables(item).forEach(variable => forbidden.add(variable)));
  if (memberName === pointName) throw new SurfaceError(line.number, "induction over a finite set needs two distinct fresh names after with");
  for (const chosen of [memberName, pointName]) {
    if (forbidden.has(chosen)) throw new SurfaceError(line.number, `induction name ${chosen} is already in scope; choose a fresh name`);
  }
  const isBound = (formula: Formula): formula is Formula & { tag: "pred" } =>
    formula.tag === "pred" && formula.pred === shape.subset && formula.args.length === 2 && termEquals(formula.args[0]!, target);
  const bound = [...current.locals.values()].find(item => isBound(item.formula))
    ?? current.assumptions.flatMap(formula => isBound(formula) ? [{ formula, proof: assume(formula) }] : []).at(0);
  const library = (full: string, short: string): Proof =>
    kernel.theorems.has(full) ? theorem(full) : resolveProof(kernel, short, line.number, scope);
  const ambient: Term = bound ? (bound.formula as Formula & { tag: "pred" }).args[1]! : target;
  const boundProof: Proof = bound ? bound.proof
    : at(library("Grace.Cumulus.Set.Basic.Set.Subset.reflexive", "Subset.reflexive"), target);
  const powersetLaw = library("Grace.Cumulus.Set.Core.powerset.membership_iff", "powerset.membership_iff");
  const powersetStatement = kernel.checkProof(powersetLaw, []);
  const powersetName = powersetStatement.tag === "forall" && powersetStatement.body.tag === "forall" &&
    powersetStatement.body.body.tag === "iff" && powersetStatement.body.body.left.tag === "pred" &&
    powersetStatement.body.body.left.args[1]?.tag === "app" ? powersetStatement.body.body.left.args[1].fn : "powerset";
  const emptySubset = library("Grace.Cumulus.Set.Core.empty.subset", "empty.subset");
  const unionSubset = library("Grace.Cumulus.Set.Core.union2.subset", "union2.subset");
  // The membership law of the singleton symbol Finite.induction uses:
  // `∀ x, ∀ a, x ∈ {a} ↔ x = a`.
  const singletonLawName = [
    "Grace.Cumulus.Set.Basic.Set.singleton.membership", "Grace.Cumulus.Set.Finite.FiniteSet.singleton.membership",
    "bootstrap.singleton.membership", ...kernel.theorems.keys(),
  ].find(candidate => {
    const statement = kernel.theorems.get(candidate);
    return statement?.tag === "forall" && statement.body.tag === "forall" && statement.body.body.tag === "iff" &&
      statement.body.body.left.tag === "pred" && statement.body.body.left.pred === "in" &&
      statement.body.body.left.args[1]?.tag === "app" && statement.body.body.left.args[1].fn === shape.singleton &&
      statement.body.body.left.args[1].args.length === 1 && statement.body.body.right.tag === "eq" &&
      formulaEquals(statement.body.body.right, eq(statement.body.body.left.args[0]!, statement.body.body.left.args[1].args[0]!));
  });
  if (!singletonLawName) throw new SurfaceError(line.number, `no membership law for ${shape.singleton} is in scope`);
  const singletonLaw = theorem(singletonLawName);
  const member = v(memberName);
  const point = v(pointName);
  const motive = substituteFormula(current.goal, target.name, member);
  const motiveAt = (term: Term): Formula => substituteFormula(motive, memberName, term);
  const adjoined = app(shape.union2, member, app(shape.singleton, point));
  const memberSubset = pred(shape.subset, member, ambient);
  const memberFinite = pred(shape.finite, member);
  const pointMember = pred("in", point, ambient);
  const pointFresh = imp(pred("in", point, member), bottom);
  const stepGoal = forall(memberName, imp(memberSubset, imp(memberFinite,
    forall(pointName, imp(pointMember, imp(pointFresh, imp(motive, motiveAt(adjoined))))))));
  const free = new Set([...freeFormulaVariables(motive), ...freeTermVariables(ambient)]);
  const parameters = [...forbidden].filter(item => free.has(item) && item !== memberName);
  const helperBase = `${name || qualifyDeclaration("finiteInduction", scope)}.family`;
  let helper = helperBase;
  for (let count = 2; kernel.functions.has(helper) || kernel.theorems.has(helper) || kernel.definitions.has(helper); count += 1) {
    helper = `${helperBase}${count}`;
  }
  kernel.defineSubset(helper, parameters, memberName, app(powersetName, ambient), motive);
  const family = app(helper, ...parameters.map(v));
  const membership = (term: Term): Proof => at(definition(helper, "membership"), ...parameters.map(v), term);
  const inPowerset = (term: Term, subsetProof: Proof): Proof =>
    impElim(iffElimRight(at(powersetLaw, term, ambient)), subsetProof);
  replaceWith(line, [{ goal: motiveAt(shape.empty) }, { goal: stepGoal }], ([baseProof, stepProof]) => {
    const baseFamily = impElim(iffElimRight(membership(shape.empty)),
      andIntro(inPowerset(shape.empty, at(emptySubset, ambient)), baseProof!));
    // The step of Finite.induction is built over names distinct from the
    // ones the branch generalized, so the branch proof is instantiated
    // under assumptions it does not mention.
    const taken = new Set([...forbidden, memberName, pointName]);
    const stepMemberName = freshSurfaceVariable(`${memberName}Step`, taken);
    taken.add(stepMemberName);
    const stepPointName = freshSurfaceVariable(`${pointName}Step`, taken);
    taken.add(stepPointName);
    const stepMember = v(stepMemberName);
    const stepPoint = v(stepPointName);
    const stepAdjoined = app(shape.union2, stepMember, app(shape.singleton, stepPoint));
    const stepSubset = pred(shape.subset, stepMember, ambient);
    const stepFinite = pred(shape.finite, stepMember);
    const stepPointMember = pred("in", stepPoint, ambient);
    const stepPointFresh = imp(pred("in", stepPoint, stepMember), bottom);
    const stepFamilyMember = pred("in", stepMember, family);
    const motiveProof = andElimRight(impElim(iffElimLeft(membership(stepMember)), assume(stepFamilyMember)));
    let advanced: Proof = forallElim(stepProof!, stepMember);
    advanced = impElim(advanced, assume(stepSubset));
    advanced = impElim(advanced, assume(stepFinite));
    advanced = forallElim(advanced, stepPoint);
    advanced = impElim(advanced, assume(stepPointMember));
    advanced = impElim(advanced, assume(stepPointFresh));
    advanced = impElim(advanced, motiveProof);
    // {a} ⊆ E from a ∈ E, through the unfolded subset relation.
    const singletonGoal = pred(shape.subset, app(shape.singleton, stepPoint), ambient);
    const unfolded = unfoldPredicateGoal(kernel, scope, line.number, singletonGoal, [], new Map(), ["forall", "imp"]);
    if (!unfolded || unfolded.formula.tag !== "forall" || unfolded.formula.body.tag !== "imp") {
      throw new SurfaceError(line.number, `cannot unfold ${formatFormula(singletonGoal)} to a membership condition`);
    }
    const element = unfolded.formula.variable;
    const elementMember = unfolded.formula.body.left;
    const alias = freshSurfaceVariable("pointAlias", new Set([...taken, element]));
    const elementEquation = impElim(iffElimLeft(at(singletonLaw, v(element), stepPoint)), assume(elementMember));
    const elementIn = eqElim(elementEquation, alias, pred("in", v(alias), ambient), assume(stepPointMember), true);
    const pointSubset = unfolded.fold(forallIntro(element, impIntro(elementMember, elementIn)));
    const adjoinedSubset = impElim(impElim(at(unionSubset, stepMember, app(shape.singleton, stepPoint), ambient),
      assume(stepSubset)), pointSubset);
    const adjoinedFamily = impElim(iffElimRight(membership(stepAdjoined)),
      andIntro(inPowerset(stepAdjoined, adjoinedSubset), advanced));
    const stepFamily = forallIntro(stepMemberName, impIntro(stepSubset, impIntro(stepFinite,
      forallIntro(stepPointName, impIntro(stepPointMember, impIntro(stepPointFresh, impIntro(stepFamilyMember, adjoinedFamily)))))));
    const all = impElim(impElim(at(theorem(shape.induction), ambient, family), baseFamily), stepFamily);
    const targetFamily = impElim(impElim(forallElim(all, target), boundProof), fact.proof);
    return andElimRight(impElim(iffElimLeft(membership(target)), targetFamily));
  });
  finiteInductionCases.set(pending[0]!, { label: "empty", member: memberName, point: pointName });
  finiteInductionCases.set(pending[1]!, { label: "insert", member: memberName, point: pointName });
}

/** What membershipInductionTactic reads of the tactic engine's state for the step it runs. */
export interface MembershipInductionTacticContext {
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly membershipInduction: readonly (string | undefined)[] | null;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** induction x using membership: ∈-induction. */
export function membershipInductionTactic(context: MembershipInductionTacticContext): void {
  const { current, goal, kernel, line, membershipInduction, replaceWith, scope, variables } = context;
  const targetName = membershipInduction[1]!;
  if (!variables.has(targetName)) throw new SurfaceError(line.number, `unknown induction variable ${targetName}`);
  if (current.assumptions.some(item => freeFormulaVariables(item).has(targetName))) {
    throw new SurfaceError(line.number,
      `membership induction cannot keep an assumption depending on ${targetName}; revert it first`);
  }
  const forbidden = new Set<string>(variables);
  freeFormulaVariables(current.goal).forEach(item => forbidden.add(item));
  current.assumptions.forEach(item => freeFormulaVariables(item).forEach(variable => forbidden.add(variable)));
  const currentName = freshSurfaceVariable(`${targetName}MemberSet`, forbidden); forbidden.add(currentName);
  const predecessorName = freshSurfaceVariable(`${targetName}Member`, forbidden);
  const target = v(targetName);
  const currentTerm = v(currentName);
  const predecessor = v(predecessorName);
  const motive = substituteFormula(current.goal, targetName, currentTerm);
  const predecessorMotive = substituteFormula(motive, currentName, predecessor);
  const memberPremise = pred("in", predecessor, currentTerm);
  const plainHypothesis = forall(predecessorName, imp(memberPremise, predecessorMotive));
  const stepGoal = forall(currentName, imp(plainHypothesis, motive));

  replaceWith(line, [{ goal: stepGoal }], ([userStep]) =>
    membershipInductionProof(kernel, scope, line, target, currentName, predecessorName, motive, userStep!));
}

/**
 * The proof of motive[target] by ∈-induction from a step
 * ∀ current, (∀ predecessor, predecessor ∈ current → motive[predecessor]) → motive,
 * the motive written in currentName: well-founded induction along membership
 * restricted to the transitive closure of the target.
 */
export function membershipInductionProof(
  kernel: Kernel, scope: SurfaceScope, line: SourceLine, target: Term,
  currentName: string, predecessorName: string, motive: Formula, userStep: Proof,
): Proof {
  // The proof names the Foundation library's declarations in full: a module
  // whose closure also declares a `closure`, as the topology library does,
  // must not make the short names ambiguous.
  const currentTerm = v(currentName);
  const predecessor = v(predecessorName);
  const predecessorMotive = substituteFormula(motive, currentName, predecessor);
  const memberPremise = pred("in", predecessor, currentTerm);
  const foundation = "Grace.Cumulus.Set.Foundation";
  const foundationFunction = (short: string, kind: string): string =>
    kernel.functions.get(`${foundation}.${short}`) === 1
      ? `${foundation}.${short}`
      : resolveExisting(short, scope, candidate => kernel.functions.get(candidate) === 1, line.number, kind);
  const foundationProof = (short: string): Proof => kernel.theorems.has(`${foundation}.${short}`)
    ? theorem(`${foundation}.${short}`)
    : resolveProof(kernel, short, line.number, scope);
  const closureName = foundationFunction("closure", "transitive-closure function");
  const membershipName = foundationFunction("membershipOn", "restricted-membership relation");
  const contains = foundationProof("closure.contains");
  const transitive = foundationProof("closure.transitive");
  const relates = foundationProof("membershipOn.relates");
  const wellFounded = foundationProof("membershipOn.wellFounded");
  const domain = app(closureName, target);
  const relation = app(membershipName, domain);
  const inDomainCurrent = pred("in", currentTerm, domain);
  const inDomainPredecessor = pred("in", predecessor, domain);
  const relationPremise = pred("relates", relation, predecessor, currentTerm);
  const restrictedHypothesis = forall(predecessorName, imp(
    and(inDomainPredecessor, relationPremise), predecessorMotive,
  ));
  {
    const currentInDomain = assume(inDomainCurrent);
    const predecessorInCurrent = assume(memberPremise);
    let predecessorInDomain: Proof = at(transitive, target, currentTerm);
    predecessorInDomain = impElim(predecessorInDomain, currentInDomain);
    predecessorInDomain = forallElim(predecessorInDomain, predecessor);
    predecessorInDomain = impElim(predecessorInDomain, predecessorInCurrent);

    let restrictedRelation: Proof = at(relates, predecessor, currentTerm, domain);
    restrictedRelation = impElim(restrictedRelation, predecessorInDomain);
    restrictedRelation = impElim(restrictedRelation, currentInDomain);
    restrictedRelation = impElim(iffElimRight(restrictedRelation), predecessorInCurrent);

    let predecessorResult: Proof = forallElim(assume(restrictedHypothesis), predecessor);
    predecessorResult = impElim(predecessorResult, andIntro(predecessorInDomain, restrictedRelation));
    const plainProof = forallIntro(predecessorName, impIntro(memberPremise, predecessorResult));
    const branch = impElim(forallElim(userStep, currentTerm), plainProof);
    const restrictedStep = forallIntro(currentName, impIntro(inDomainCurrent,
      impIntro(restrictedHypothesis, branch)));
    const certificate = at(wellFounded, domain);
    const induction = wellFoundedInduction(
      relation, domain, currentName, predecessorName, motive, certificate, restrictedStep,
    );
    const atTarget = forallElim(induction, target);
    return impElim(atTarget, at(contains, target));
  }
}

/** What relationInductionTactic reads of the tactic engine's state for the step it runs. */
export interface RelationInductionTacticContext {
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly relationInduction: readonly (string | undefined)[] | null;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly step: TacticStepSyntax;
  readonly variables: Set<string>;
}

/** induction x over A ordered by R certified by w: well-founded induction along a relation. */
export function relationInductionTactic(context: RelationInductionTacticContext): void {
  const { current, goal, kernel, line, relationInduction, replaceWith, scope, step, variables } = context;
  const targetName = relationInduction[1]!;
  if (variables.has(targetName)) {
    throw new SurfaceError(line.number,
      `well-founded induction binder ${targetName} is already in scope; use it before introducing the quantified variable`);
  }
  const domain = parseTerm(relationInduction[2]!, kernel, variables, line.number, scope);
  const relation = parseTerm(relationInduction[3]!, kernel, variables, line.number, scope);
  const certificate = parseProofExpression(
    kernel, relationInduction[4]!, current, variables, line.number, scope,
  );
  const expectedCertificate = pred("wellFoundedOn", relation, domain);
  const actualCertificate = kernel.checkProof(certificate, current.assumptions);
  if (!formulaEquals(actualCertificate, expectedCertificate)) {
    throw new SurfaceError(line.number,
      `induction certificate proves ${formatFormula(actualCertificate)}, expected ${formatFormula(expectedCertificate)}`);
  }
  if (current.goal.tag !== "forall" || current.goal.variable !== targetName ||
      current.goal.body.tag !== "imp" ||
      !formulaEquals(current.goal.body.left, pred("in", v(targetName), domain))) {
    throw new SurfaceError(line.number,
      `well-founded induction expects a goal of the form ∀ ${targetName}, ${targetName} ∈ ${formatTerm(domain)} → P(${targetName})`);
  }
  const motive = current.goal.body.right;
  const forbidden = new Set<string>(variables);
  freeFormulaVariables(current.goal).forEach(item => forbidden.add(item));
  current.assumptions.forEach(item => freeFormulaVariables(item).forEach(variable => forbidden.add(variable)));
  const predecessorName = freshSurfaceVariable(`${targetName}Predecessor`, forbidden);
  const predecessorMotive = substituteFormula(motive, targetName, v(predecessorName));
  const inductionHypothesis = forall(predecessorName, imp(
    and(
      pred("in", v(predecessorName), domain),
      pred("relates", relation, v(predecessorName), v(targetName)),
    ),
    predecessorMotive,
  ));
  const stepGoal = forall(targetName, imp(
    pred("in", v(targetName), domain),
    imp(inductionHypothesis, motive),
  ));
  replaceWith(line, [{ goal: stepGoal }], ([step]) => wellFoundedInduction(
    relation, domain, targetName, predecessorName, motive, certificate, step!,
  ));
}

/** A proof with free occurrences of variables renamed to fresh ones that occur nowhere in it, so nothing is captured. */
function renameProofVariables(proof: Proof, renaming: ReadonlyMap<string, Term>): Proof {
  const formula = (item: Formula, live: ReadonlyMap<string, Term>): Formula => {
    let result = item;
    for (const [name, term] of live) result = substituteFormula(result, name, term);
    return result;
  };
  const term = (item: Term, live: ReadonlyMap<string, Term>): Term => {
    let result = item;
    for (const [name, value] of live) result = substituteTerm(result, name, value);
    return result;
  };
  const without = (live: ReadonlyMap<string, Term>, ...names: readonly string[]): ReadonlyMap<string, Term> => {
    if (!names.some(name => live.has(name))) return live;
    const next = new Map(live);
    for (const name of names) next.delete(name);
    return next;
  };
  const walk = (node: Proof, live: ReadonlyMap<string, Term>): Proof => {
    if (live.size === 0) return node;
    switch (node.rule) {
      case "assumption": return { ...node, formula: formula(node.formula, live) };
      case "axiom": case "theorem": case "definition": return node;
      case "refl": return { ...node, term: term(node.term, live) };
      case "compute": case "rationalClassCompute": return { ...node, left: term(node.left, live), right: term(node.right, live) };
      case "symm": return { ...node, proof: walk(node.proof, live) };
      case "trans": return { ...node, left: walk(node.left, live), right: walk(node.right, live) };
      case "congr": return { ...node, proofs: node.proofs.map(item => walk(item, live)) };
      case "eqElim": return { ...node, equality: walk(node.equality, live), motive: formula(node.motive, without(live, node.variable)), evidence: walk(node.evidence, live) };
      case "impIntro": return { ...node, assumption: formula(node.assumption, live), body: walk(node.body, live) };
      case "impElim": return { ...node, implication: walk(node.implication, live), argument: walk(node.argument, live) };
      case "forallIntro": return { ...node, body: walk(node.body, without(live, node.variable)) };
      case "forallElim": return { ...node, universal: walk(node.universal, live), term: term(node.term, live) };
      case "andIntro": return { ...node, left: walk(node.left, live), right: walk(node.right, live) };
      case "andElimLeft": case "andElimRight": return { ...node, conjunction: walk(node.conjunction, live) };
      case "orIntroLeft": return { ...node, proof: walk(node.proof, live), right: formula(node.right, live) };
      case "orIntroRight": return { ...node, left: formula(node.left, live), proof: walk(node.proof, live) };
      case "orElim": return { ...node, disjunction: walk(node.disjunction, live), left: walk(node.left, live), right: walk(node.right, live) };
      case "iffIntro": return { ...node, forward: walk(node.forward, live), backward: walk(node.backward, live) };
      case "iffElimLeft": case "iffElimRight": return { ...node, equivalence: walk(node.equivalence, live) };
      case "existsIntro": return { ...node, body: formula(node.body, without(live, node.variable)), witness: term(node.witness, live), evidence: walk(node.evidence, live) };
      case "existsElim": return { ...node, existential: walk(node.existential, live), body: walk(node.body, without(live, node.witness)) };
      case "falseElim": return { ...node, conclusion: formula(node.conclusion, live), absurdity: walk(node.absurdity, live) };
      case "dne": return { ...node, proposition: formula(node.proposition, live), proof: walk(node.proof, live) };
      case "induction": return {
        ...node, parameters: node.parameters.map(item => term(item, live)), motive: formula(node.motive, without(live, node.variable)),
        cases: node.cases.map(item => ({ ...item, proof: walk(item.proof, without(live, ...item.fields)) })),
      };
      case "wellFoundedInduction": return {
        ...node, relation: term(node.relation, live), domain: term(node.domain, live),
        motive: formula(node.motive, without(live, node.variable, node.predecessor)), wellFounded: walk(node.wellFounded, live), step: walk(node.step, live),
      };
    }
  };
  return walk(proof, renaming);
}

/** What strongInductionTactic reads of the tactic engine's state for the step it runs. */
export interface StrongInductionTacticContext {
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly target: string;
  readonly generalizing: readonly string[];
  readonly hypothesisName: string;
  readonly variables: Set<string>;
}

/**
 * induction n using strong [generalizing x …] [with ih]: strong induction
 * on a natural n. The goal stays as it is and ih : ∀ m, Nat(m) → m < n →
 * ∀ x …, (the facts about m and x …) → (the goal at m). Underneath it is
 * ∈-induction, m < n being m ∈ n for naturals, with the facts that mention
 * n or the generalized variables carried in the motive.
 */
export function strongInductionTactic(context: StrongInductionTacticContext): void {
  const { current, kernel, line, replaceWith, scope, target, generalizing, hypothesisName, variables } = context;
  if (!variables.has(target)) throw new SurfaceError(line.number, `unknown induction variable ${target}`);
  for (const name of generalizing) {
    if (!variables.has(name)) throw new SurfaceError(line.number, `unknown generalized variable ${name}`);
  }
  if (current.locals.has(hypothesisName)) throw new SurfaceError(line.number, `local proof ${hypothesisName} already exists`);
  const moving = new Set([target, ...generalizing]);
  const mentions = (formula: Formula): boolean => [...freeFormulaVariables(formula)].some(name => moving.has(name));
  const carried = current.assumptions.filter(mentions);
  const natural = carried.find(item => item.tag === "pred" && item.args.length === 1 && shortName(item.pred) === "Nat" &&
    item.args[0]!.tag === "var" && item.args[0]!.name === target);
  if (!natural || natural.tag !== "pred") {
    throw new SurfaceError(line.number, `strong induction on ${target} needs ${target} to be a natural, as a binder (${target} : Nat)`);
  }
  const ofLess = resolveOptional("membership.of_Less", scope, candidate => kernel.theorems.has(candidate));
  if (!ofLess) throw new SurfaceError(line.number, "strong induction needs membership.of_Less: import Grace.Cumulus.Nat.Order");
  const less = naturalLinearArithmeticPresentation(kernel, line.number, scope).less;
  const others = carried.filter(item => item !== natural);
  const forbidden = new Set<string>(variables);
  for (const item of [current.goal, ...current.assumptions]) freeFormulaVariables(item).forEach(name => forbidden.add(name));
  const fresh = (base: string): string => { const name = freshSurfaceVariable(base, forbidden); forbidden.add(name); return name; };
  // The goal at x with the generalized variables and the carried facts
  // quantified: ∀ x …, facts → goal.
  const generalized = generalizing.reduceRight<Formula>((body, name) => forall(name, body),
    others.reduceRight<Formula>((body, fact) => imp(fact, body), current.goal));
  const naturalAt = (term: Term): Formula => pred(natural.pred, term);
  const motive = (term: Term): Formula => imp(naturalAt(term), substituteFormula(generalized, target, term));
  const smaller = fresh("m");
  const hypothesisAt = (bound: Term): Formula => forall(smaller, imp(naturalAt(v(smaller)),
    imp(pred(less, v(smaller), bound), substituteFormula(generalized, target, v(smaller)))));
  const hypothesis = hypothesisAt(v(target));
  const locals = new Map(current.locals);
  locals.set(hypothesisName, { formula: hypothesis, proof: assume(hypothesis) });
  replaceWith(line, [{ goal: current.goal, assumptions: [...current.assumptions, hypothesis], locals }], ([userProof]) => {
    // The step is quantified over its own variable: the induction applies
    // it under facts about the current set.
    const currentName = fresh(`${target}Step`);
    const inductionName = fresh(`${target}Current`);
    const predecessorName = fresh(`${target}Smaller`);
    const renamedGeneralized = generalizing.map(name => fresh(name));
    const renaming = new Map<string, Term>([[target, v(currentName)], ...generalizing.map((name, index) => [name, v(renamedGeneralized[index]!)] as const)]);
    const rename = (formula: Formula): Formula => {
      let result = formula;
      for (const [name, value] of renaming) result = substituteFormula(result, name, value);
      return result;
    };
    const currentTerm = v(currentName);
    const membershipHypothesis = forall(predecessorName, imp(pred("in", v(predecessorName), currentTerm), motive(v(predecessorName))));
    // ih at the current set, from the ∈-hypothesis: m < current is m ∈ current.
    const member = impElim(impElim(impElim(at(theorem(ofLess), v(smaller), currentTerm), assume(naturalAt(v(smaller)))),
      assume(naturalAt(currentTerm))), assume(pred(less, v(smaller), currentTerm)));
    const atSmaller = impElim(impElim(forallElim(assume(membershipHypothesis), v(smaller)), member), assume(naturalAt(v(smaller))));
    const hypothesisProof = forallIntro(smaller, impIntro(naturalAt(v(smaller)), impIntro(pred(less, v(smaller), currentTerm), atSmaller)));
    let body = impElim(impIntro(hypothesisAt(currentTerm), renameProofVariables(userProof!, renaming)), hypothesisProof);
    for (const fact of [...others].reverse()) body = impIntro(rename(fact), body);
    for (const name of [...renamedGeneralized].reverse()) body = forallIntro(name, body);
    const motiveProof = impIntro(naturalAt(currentTerm), body);
    const step = forallIntro(currentName, impIntro(membershipHypothesis, motiveProof));
    let result = impElim(membershipInductionProof(kernel, scope, line, v(target), inductionName, predecessorName, motive(v(inductionName)), step),
      assume(natural));
    for (const name of generalizing) result = forallElim(result, v(name));
    for (const fact of others) result = impElim(result, assume(fact));
    return result;
  });
}
