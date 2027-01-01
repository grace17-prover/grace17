// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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

/** What exactTactic reads of the tactic engine's state for the step it runs. */
export interface ExactTacticContext {
  readonly citesSuccessorLaw: (text: string) => boolean;
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly exact: readonly (string | undefined)[] | null;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** exact e: the goal closed by a proof expression. */
export function exactTactic(context: ExactTacticContext): void {
  const { citesSuccessorLaw, close, current, exact, goal, kernel, line, scope, variables } = context;
  let given: Proof;
  try {
    given = parseProofExpression(kernel, exact[1]!, current, variables, line.number, scope, { expectedConclusion: current.goal });
  } catch (error) {
    // `exact add.right_one` on succ(k) = succ(k): the goal the normal
    // form made reflexive holds by rfl.
    const goal = current.goal;
    if (!(error instanceof SurfaceError) || goal.tag !== "eq" || !termEquals(goal.left, goal.right) ||
        !citesSuccessorLaw(exact[1]!)) throw error;
    given = refl(goal.left);
  }
  close(line, given);
}

/** What setTactic reads of the tactic engine's state for the step it runs. */
export interface SetTacticContext {
  readonly assumptions: readonly Formula[];
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly pending: TacticGoal[];
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly setCommand: readonly (string | undefined)[] | null;
  readonly variables: Set<string>;
}

/** set x := t with h: a name for a term and the equation that defines it. */
export function setTactic(context: SetTacticContext): void {
  const { assumptions, current, kernel, line, pending, replaceWith, scope, setCommand, variables } = context;
  const [, name, termText, equationName] = setCommand as unknown as [string, string, string, string];
  if (variables.has(name) || current.locals.has(name) || kernel.functions.has(name)) {
    throw new SurfaceError(line.number, `set cannot name ${name}: ${name} is already in scope`);
  }
  if (current.locals.has(equationName)) throw new SurfaceError(line.number, `local proof ${equationName} already exists`);
  const term = parseTerm(termText, kernel, variables, line.number, scope);
  const variable = v(name);
  const equation = eq(variable, term);
  const goal = replaceFormulaSubterm(current.goal, term, variable);
  const locals = new Map(current.locals);
  locals.set(equationName, { formula: equation, proof: assume(equation) });
  replaceWith(line, [{ goal, assumptions: [...current.assumptions, equation], locals }],
    ([body]) => impElim(forallElim(forallIntro(name, impIntro(equation, body!)), term), refl(term)));
  pending[0]!.variables.add(name);
}

/** What changeTactic reads of the tactic engine's state for the step it runs. */
export interface ChangeTacticContext {
  readonly change: readonly (string | undefined)[] | null;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** change P (at h): the goal or a fact restated as a form it is equal to by definition. */
export function changeTactic(context: ChangeTacticContext): void {
  const { change, current, goal, kernel, line, replaceWith, scope, variables } = context;
  const stated = parseFormula(change[1]!, kernel, variables, line.number, scope);
  const name = change[2];
  if (name) {
    const local = current.locals.get(name);
    if (!local) throw new SurfaceError(line.number, `unknown local proof ${name}`);
    const proof = formulaEquals(local.formula, stated) ? local.proof
      : bridgeDefinition(kernel, scope, line.number, local.proof, local.formula, stated, current.assumptions, current.locals);
    if (!proof) {
      throw new SurfaceError(line.number, `change cannot restate ${name} : ${formatFormula(local.formula)} as ${formatFormula(stated)}; ` +
        "the two must differ only through definitions and the fields of structures");
    }
    current.locals.set(name, { proof, formula: stated });
    return;
  }
  const hypothesis = [...current.assumptions, stated];
  const lifted = formulaEquals(stated, current.goal) ? assume(stated)
    : bridgeDefinition(kernel, scope, line.number, assume(stated), stated, current.goal, hypothesis, current.locals);
  if (!lifted) {
    throw new SurfaceError(line.number, `change cannot replace the goal ${formatFormula(current.goal)} by ${formatFormula(stated)}; ` +
      "the two must differ only through definitions and the fields of structures");
  }
  replaceWith(line, [{ goal: stated }], ([proof]) => impElim(impIntro(stated, lifted), proof!));
}

/** What applyTactic reads of the tactic engine's state for the step it runs. */
export interface ApplyTacticContext {
  readonly applyMatch: readonly (string | undefined)[] | null;
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** apply e: the goal reduced to the premises of e. */
export function applyTactic(context: ApplyTacticContext): void {
  const { applyMatch, close, current, goal, kernel, line, replaceWith, scope, variables } = context;
  let proof = parseProofExpression(kernel, applyMatch[1]!, current, variables, line.number, scope,
    { expectedConclusion: current.goal, applicationGoal: true });
  let formula = kernel.checkProof(proof, current.assumptions);
  const premises: Formula[] = [];
  while (formula.tag === "imp" && !formulaEquals(formula, current.goal)) {
    premises.push(formula.left);
    formula = formula.right;
  }
  // The residual conclusion may meet the goal through a definition, as
  // `(x, y) ∈ w` meets `relates(w, x, y)`: the bridge is applied once
  // the premises are supplied.
  const residual = formula;
  const bridge = formulaEquals(residual, current.goal) ? undefined
    : (established: Proof): Proof | undefined =>
      bridgeDefinition(kernel, scope, line.number, established, residual, current.goal, current.assumptions, current.locals);
  if (bridge && !bridge(assume(residual))) {
    throw new SurfaceError(line.number, `applied proof concludes ${formatFormula(formula)}, not ${formatFormula(current.goal)}`);
  }
  if (premises.length === 0) { close(line, proof); return; }
  replaceWith(line, premises.map(premise => ({ goal: premise })), arguments_ => {
    arguments_.forEach(argument => { proof = impElim(proof, argument); });
    return bridge ? bridge(proof) ?? proof : proof;
  });
}

/** What witnessTactic reads of the tactic engine's state for the step it runs. */
export interface WitnessTacticContext {
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly goalThroughDefinition: (wanted: readonly Formula["tag"][]) => TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
  readonly witness: readonly (string | undefined)[] | null;
}

/** use t and witness t: an existential goal at a witness. */
export function witnessTactic(context: WitnessTacticContext): void {
  const { current, goal, goalThroughDefinition, kernel, line, replaceWith, scope, variables, visibility, witness } = context;
  const target = goalThroughDefinition(["exists"]).goal;
  if (target.tag !== "exists") throw new SurfaceError(line.number, "witness requires an existential goal");
  const term = existentialWitness(kernel, scope, line.number, target, parseTerm(witness[1]!, kernel, variables, line.number, scope));
  const instance = substituteFormula(target.body, target.variable, term);
  // A carrier guard conjunct on the witness, such as the `Nat(k)` of
  // `∃ k, Nat(k) ∧ …`, is routine: it is discharged from the context or
  // by soft typing, and the proof continues with the mathematical part.
  let remaining = instance;
  let rebuild: (inner: Proof) => Proof = inner => inner;
  while (remaining.tag === "and" && remaining.left.tag === "pred" && remaining.left.args.length > 0 &&
      routineGuardPredicate(kernel, remaining.left.pred)) {
    const guard = remaining.left;
    const evidence = [...current.locals.values()].find(item => formulaEquals(item.formula, guard))?.proof
      ?? (current.assumptions.some(item => formulaEquals(item, guard)) ? assume(guard) : undefined)
      ?? proveRefinement(kernel, guard.args.at(-1)!, guard.pred, guard.args.slice(0, -1), current.assumptions,
        [...current.locals.values()].map(item => item.proof), visibility);
    if (!evidence) break;
    const previous = rebuild;
    rebuild = inner => previous(andIntro(evidence, inner));
    remaining = remaining.right;
  }
  replaceWith(line, [{ goal: remaining }], ([evidence]) =>
    existsIntro(target.variable, target.body, term, rebuild(evidence!)));
}

/** What introsTactic reads of the tactic engine's state for the step it runs. */
export interface IntrosTacticContext {
  readonly assumptions: readonly Formula[];
  readonly focused: (line: SourceLine) => TacticGoal;
  readonly goal: Formula;
  readonly introduceThroughDefinition: (goal: TacticGoal, at: SourceLine) => boolean;
  readonly intros: readonly (string | undefined)[] | null;
  readonly line: SourceLine;
  readonly name: string;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly variables: Set<string>;
}

/** intros a b h: universal and implication goals introduced, through definitions. */
export function introsTactic(context: IntrosTacticContext): void {
  const { assumptions, focused, goal, introduceThroughDefinition, intros, line, name, replaceWith, variables } = context;
  const names = intros[1]!.split(/[\s,]+/u).filter(Boolean);
  if (names.length === 0 || names.some(item => !SIMPLE_IDENTIFIER.test(item))) {
    throw new SurfaceError(line.number, "intros expects names separated by spaces or commas");
  }
  for (const name of names) {
    let goal = focused(line);
    if (goal.goal.tag === "pred" && introduceThroughDefinition(goal, line)) goal = focused(line);
    if (goal.goal.tag === "forall") {
      if (variables.has(name) && freeFormulaVariables(goal.goal).has(name)) {
        throw new SurfaceError(line.number,
          `intros cannot name the new variable ${name}: ${name} is already a variable the goal mentions; choose another name, such as ${name}'`);
      }
      variables.add(name);
      const body = substituteFormula(goal.goal.body, goal.goal.variable, v(name));
      replaceWith(line, [{ goal: body }], ([proof]) => forallIntro(name, proof!));
      continue;
    }
    if (goal.goal.tag !== "imp") {
      throw new SurfaceError(line.number,
        `intros reached ${formatFormula(goal.goal)} before it could introduce ${name}`);
    }
    if (goal.locals.has(name)) throw new SurfaceError(line.number, `local proof ${name} already exists`);
    const locals = new Map(goal.locals);
    locals.set(name, { formula: goal.goal.left, proof: assume(goal.goal.left) });
    replaceWith(line, [{
      goal: goal.goal.right,
      assumptions: [...goal.assumptions, goal.goal.left],
      locals,
    }], ([body]) => impIntro(goal.goal.left, body!));
  }
}

/** What introTactic reads of the tactic engine's state for the step it runs. */
export interface IntroTacticContext {
  readonly assumptions: readonly Formula[];
  readonly current: TacticGoal;
  readonly focused: (line: SourceLine) => TacticGoal;
  readonly goal: Formula;
  readonly intro: readonly (string | undefined)[] | null;
  readonly introduceThroughDefinition: (goal: TacticGoal, at: SourceLine) => boolean;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly variables: Set<string>;
}

/** intro x and intro h: one universal or one premise introduced. */
export function introTactic(context: IntroTacticContext): void {
  const { assumptions, focused, goal, intro, introduceThroughDefinition, line, replaceWith, variables } = context;
  let current = context.current;
  if (intro[2]) {
    const local = current.locals.get(intro[2]!);
    if (!local) throw new SurfaceError(line.number, `unknown local proof ${intro[2]}`);
    if (!intro[1]) throw new SurfaceError(line.number, `intro at ${intro[2]} needs an instantiating term`);
    if (!variables.has(intro[1]!)) throw new SurfaceError(line.number, `${intro[1]} is not an in-scope term`);
    if (local.formula.tag !== "forall") {
      throw new SurfaceError(line.number, `intro at ${intro[2]} requires a universally quantified hypothesis`);
    }
    const term = v(intro[1]!);
    current.locals.set(intro[2]!, {
      proof: forallElim(local.proof, term),
      formula: substituteFormula(local.formula.body, local.formula.variable, term),
    });
    return;
  }
  // A defined goal, Uncountable(X) or A ∈ 𝒫(B), is opened first; the
  // goal it leaves is read again.
  if (current.goal.tag === "pred" && introduceThroughDefinition(current, line)) current = focused(line);
  if (current.goal.tag === "forall") {
    const variable = intro[1] ?? current.goal.variable;
    variables.add(variable);
    const body = substituteFormula(current.goal.body, current.goal.variable, v(variable));
    replaceWith(line, [{ goal: body }], ([proof]) => forallIntro(variable, proof!));
    return;
  }
  if (current.goal.tag !== "imp") throw new SurfaceError(line.number, "intro requires a universal or implication goal");
  const localName = intro[1] ?? `assumption${current.assumptions.length + 1}`;
  if (current.locals.has(localName)) throw new SurfaceError(line.number, `local proof ${localName} already exists`);
  const locals = new Map(current.locals);
  locals.set(localName, { formula: current.goal.left, proof: assume(current.goal.left) });
  replaceWith(line, [{ goal: current.goal.right, assumptions: [...current.assumptions, current.goal.left], locals }],
    ([body]) => impIntro(current.goal.left, body!));
}

/** What binderHaveTactic reads of the tactic engine's state for the step it runs. */
export interface BinderHaveTacticContext {
  readonly assumptions: readonly Formula[];
  readonly binderHave: readonly (string | undefined)[] | null;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** have h (x : G) : P by t: a local lemma with binders. */
export function binderHaveTactic(context: BinderHaveTacticContext): void {
  const { assumptions, binderHave, current, kernel, line, scope, variables } = context;
  const localName = binderHave[1]!;
  if (current.locals.has(localName)) throw new SurfaceError(line.number, `local proof ${localName} already exists`);
  const parsed = parseBinderGroups(binderHave[2]!, line.number);
  const statement = /^:\s*(.+)$/su.exec(parsed.rest.trim());
  const byAt = statement ? findTopLevelWord(statement[1]!, "by") : -1;
  if (!parsed.binders.length || !statement || byAt < 0) {
    throw new SurfaceError(line.number, "a local lemma with binders is written have h (x : A) : P by tactic");
  }
  const binders = resolveBinderTypes(parsed.binders, kernel, scope, line.number, [], variables);
  for (const binder of binders) {
    if (variables.has(binder.name)) throw new SurfaceError(line.number, `${binder.name} is already in scope; name the binder of ${localName} afresh`);
  }
  const inner = new Set([...variables, ...binders.map(item => item.name)]);
  let proposition = parseFormula(statement[1]!.slice(0, byAt).trim(), kernel, inner, line.number, scope);
  const introductions: string[] = [];
  const taken = new Set([...inner, ...current.locals.keys()]);
  for (const binder of binders) {
    introductions.push(binder.name);
    for (const _guard of binderAssumptions([binder])) {
      let guardName = `${binder.name}Guard`;
      while (taken.has(guardName)) guardName += "'";
      taken.add(guardName);
      introductions.push(guardName);
    }
  }
  for (const binder of [...binders].reverse()) {
    for (const guard of [...binderAssumptions([binder])].reverse()) proposition = imp(guard, proposition);
    proposition = forall(binder.name, proposition);
  }
  const script = `intros ${introductions.join(" ")}; ${statement[1]!.slice(byAt + 2).trim()}`;
  const scriptLines = [{ number: line.number, text: script, indent: line.indent + 2 }].flatMap(splitTacticLine);
  const nested = elaborateTacticTheorem(kernel, "", [], [], [], proposition, scriptLines, scope,
    { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!;
  current.locals.set(localName, { proof: nested.proof, formula: proposition });
}

/** What localHaveTactic reads of the tactic engine's state for the step it runs. */
export interface LocalHaveTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly lineIndex: number;
  readonly lines: SourceLine[];
  readonly localHave: readonly (string | undefined)[] | null;
  readonly localProofFrames: { readonly indent: number; readonly name: string; readonly continuation: TacticGoal }[];
  readonly name: string;
  readonly pending: TacticGoal[];
  readonly propositionText: string;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** have h : P with its proof beneath or after by. */
export function localHaveTactic(context: LocalHaveTacticContext): void {
  const { assumptions, close, current, goal, kernel, line, lineIndex, lines, localHave, localProofFrames, name, pending, propositionText, scope, variables } = context;
  const localName = localHave[1]!;
  if (current.locals.has(localName)) throw new SurfaceError(line.number, `local proof ${localName} already exists`);
  const next = lines[lineIndex + 1];
  if (!next || next.indent <= line.indent) {
    throw new SurfaceError(line.number, `local proof ${localName} needs an indented tactic body`);
  }
  const proposition = parseFormula(propositionText, kernel, variables, line.number, scope);
  const continuationLocals = new Map(current.locals);
  let established: Proof | undefined;
  const continuation: TacticGoal = {
    variables: new Set(variables),
    goal: current.goal,
    assumptions: [...current.assumptions, proposition],
    locals: continuationLocals,
    close: proof => {
      if (!established) throw new SurfaceError(line.number, `local proof ${localName} is incomplete`);
      current.close(impElim(impIntro(proposition, proof), established));
    },
  };
  const subgoal: TacticGoal = {
    variables: new Set(variables),
    goal: proposition,
    assumptions: current.assumptions,
    locals: new Map(current.locals),
    close: proof => {
      established = proof;
      // A checked local lemma is a scoped cut. Its eigenvariables stay in
      // its original scope.
      continuationLocals.set(localName, { proof: assume(proposition), formula: proposition });
    },
  };
  pending.shift();
  pending.unshift(subgoal, continuation);
  localProofFrames.push({ indent: line.indent, name: localName, continuation });
}

/** What haveTactic reads of the tactic engine's state for the step it runs. */
export interface HaveTacticContext {
  readonly citesSuccessorLaw: (text: string) => boolean;
  readonly command: string;
  readonly current: TacticGoal;
  readonly have: readonly (string | undefined)[] | null;
  readonly haveAssignment: number;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** have h := e and have h : P := e: a fact from a proof expression. */
export function haveTactic(context: HaveTacticContext): void {
  const { citesSuccessorLaw, command, current, have, haveAssignment, kernel, line, scope, variables, visibility } = context;
  if (current.locals.has(have[1]!)) throw new SurfaceError(line.number, `local proof ${have[1]} already exists`);
  const stated = have[2] ? parseFormula(have[2], kernel, variables, line.number, scope) : undefined;
  const expression = command.slice(haveAssignment + 2).trim();
  // `have g := y = x by cc` wants the statement form: the text after
  // := reads as a proposition and ends in a tactic.
  const byAt = findTopLevelWord(expression, "by");
  if (byAt > 0 && formulaLike(expression.slice(0, byAt).trim())) {
    throw new SurfaceError(line.number,
      `\`have ${have[1]} := …\` takes a proof reference; a statement proved by a tactic is written ` +
      `\`have ${have[1]} : ${expression.slice(0, byAt).trim()} by ${expression.slice(byAt + 2).trim()}\``);
  }
  // A stated t = t citing a law the normal form made trivial, as
  // `have one : n + 1 = succ(n) := add.right_one` once n + 1 is succ(n),
  // holds by reflexivity.
  if (stated?.tag === "eq" && termEquals(stated.left, stated.right) && citesSuccessorLaw(expression)) {
    current.locals.set(have[1]!, { proof: refl(stated.left), formula: stated });
    return;
  }
  let proof = parseProofExpression(kernel, expression, current, variables, line.number, scope,
    { expectedConclusion: stated });
  let actual = kernel.checkProof(proof, current.assumptions);
  if (stated && !formulaEquals(stated, actual)) {
    // The stated form may be the proof's through a definition, as
    // `have h : (x, y) ∈ r := related` restates `relates(r, x, y)`.
    const bridged = bridgeDefinition(kernel, scope, line.number, proof, actual, stated, current.assumptions, current.locals);
    if (!bridged) {
      throw new SurfaceError(line.number,
        `local proof ${have[1]} states ${formatFormula(stated)}, but its proof establishes ${formatFormula(actual)}`);
    }
    proof = bridged;
    actual = stated;
  }
  // An instance at closed arguments, ContinuousWithin.const at realZero,
  // holds its lambdas in their canonical form, the form written anywhere.
  if (!stated && liftedInFormula(actual).length) {
    try {
      const normal = normalizeLambdas(kernel, actual, current.assumptions, [...current.locals.values()].map(item => item.proof), visibility);
      if (normal) { proof = normal.forward(proof); actual = normal.goal; }
    } catch { /* kept as proved */ }
  }
  current.locals.set(have[1]!, { proof, formula: actual });
}

/** What extTactic reads of the tactic engine's state for the step it runs. */
export interface ExtTacticContext {
  readonly assumptions: readonly Formula[];
  readonly current: TacticGoal;
  readonly ext: readonly (string | undefined)[] | null;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
}

/** ext x: set equality member by member, or function equality point by point. */
export function extTactic(context: ExtTacticContext): void {
  const { assumptions, current, ext, goal, kernel, line, replaceWith, scope, variables } = context;
  const variable = ext[1]!;
  if (current.goal.tag !== "eq") throw new SurfaceError(line.number, "ext requires a set equality goal");
  if (variables.has(variable) || current.locals.has(variable)) {
    throw new SurfaceError(line.number, `${variable} is already in scope; choose a fresh extensionality variable`);
  }
  if (current.assumptions.some(item => freeFormulaVariables(item).has(variable))) {
    throw new SurfaceError(line.number, `${variable} occurs in an outer assumption; choose a fresh extensionality variable`);
  }
  // Two lambdas on one domain are equal when their bodies agree at each
  // point of it: the goal becomes the equation of the bodies at a point
  // x, with x's membership as a local (named by the second word, or
  // xMember).
  // A side that is a function f : A → B, not a lambda, is first read as
  // its own lambda (x ∈ A ↦ f(x)), by FunctionBetween.eta.
  const etaOf = (term: Term, other: Term): { readonly lambda: Term; readonly proof: Proof } | undefined => {
    if (term.tag === "app" && lambdaContent(kernel, term.fn)) return undefined;
    if (other.tag !== "app") return undefined;
    const content = lambdaContent(kernel, other.fn);
    if (!content) return undefined;
    const domain = domainOf(content, other.args);
    const etaLaw = resolveOptional("FunctionBetween.eta", scope, candidate => kernel.theorems.has(candidate));
    if (!etaLaw) return undefined;
    const known = [...current.locals.values(),
      ...openedMembershipFacts(kernel, scope, line.number, current.locals, current.assumptions)];
    // A fact whose predicate is defined as a function type, RealSequence(u)
    // := FunctionBetween(u, ℕ, ℝ), states that function type.
    for (const fact of [...known]) {
      const formula = fact.formula;
      if (formula.tag !== "pred" || kernel.definitions.get(formula.pred)?.kind !== "predicate") continue;
      try {
        const unfolding = at(definition(formula.pred, "equation"), ...formula.args);
        const equivalence = kernel.checkProof(unfolding, current.assumptions);
        if (equivalence.tag === "iff" && equivalence.right.tag === "pred" && equivalence.right.pred.split(".").at(-1) === "FunctionBetween") {
          known.push({ formula: equivalence.right, proof: impElim(iffElimLeft(unfolding), fact.proof) });
        }
      } catch (error) { if (!(error instanceof KernelError)) throw error; }
    }
    for (const fact of known) {
      const formula = fact.formula;
      if (formula.tag !== "pred" || formula.pred.split(".").at(-1) !== "FunctionBetween" || formula.args.length !== 3 ||
          !termEquals(formula.args[0]!, term) || !termEquals(formula.args[1]!, domain)) continue;
      try {
        const proof = impElim(at(theorem(etaLaw), term, domain, formula.args[2]!), fact.proof);
        const statement = kernel.checkProof(proof, current.assumptions);
        if (statement.tag === "eq") return { lambda: statement.right, proof };
      } catch { /* not this fact */ }
    }
    return undefined;
  };
  const etaLeft = etaOf(current.goal.left, current.goal.right);
  const etaRight = etaLeft ? undefined : etaOf(current.goal.right, current.goal.left);
  const pointwise = lambdaPointwiseGoal(kernel, etaLeft?.lambda ?? current.goal.left, etaRight?.lambda ?? current.goal.right, variable);
  if (pointwise) {
    const memberName = ext[2] ?? `${variable}Member`;
    if (current.locals.has(memberName)) throw new SurfaceError(line.number, `local proof ${memberName} already exists`);
    variables.add(variable);
    const locals = new Map(current.locals);
    locals.set(memberName, { formula: pointwise.member, proof: assume(pointwise.member) });
    const outer = current.assumptions;
    replaceWith(line, [{ goal: pointwise.goal, assumptions: [...outer, pointwise.member], locals }], ([proof]) => {
      const equality = pointwise.close(proof!, outer);
      if (!equality) throw new SurfaceError(line.number, "ext could not rebuild the equation of the two lambdas");
      // f = (x ↦ f(x)) = g, or f = (x ↦ g(x)) = g.
      if (etaLeft) return trans(etaLeft.proof, equality);
      if (etaRight) return trans(equality, symm(etaRight.proof));
      return equality;
    });
    return;
  }
  if (ext[2]) throw new SurfaceError(line.number, "ext names a membership only for an equation of two lambdas on one domain");
  variables.add(variable);
  const membership = iff(
    pred("in", v(variable), current.goal.left),
    pred("in", v(variable), current.goal.right),
  );
  const extensionality = at(resolveProof(kernel, "set.extensionality", line.number, scope), current.goal.left, current.goal.right);
  replaceWith(line, [{ goal: membership }], ([proof]) =>
    impElim(extensionality, forallIntro(variable, proof!)));
}
