// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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
import { bind, ctor, isLiftedSeparation, isLiftedSymbol, Kernel, KernelError, type ConstructorSpec, type DatatypeRecord, type DefinitionRecord, type EvaluationStats, type KernelAdmissionEvent, type Pattern, type RecursiveEquation } from "../../kernel.ts";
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

/** What simpTactic reads of the tactic engine's state for the step it runs. */
export interface SimpTacticContext {
  readonly assumptions: readonly Formula[];
  readonly backchain: boolean;
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly compute: ReturnType<typeof parseSimpSettings>["compute"];
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly instanceSearch: () => RefinementProver | undefined;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly simp: string | undefined;
  readonly step: TacticStepSyntax;
  readonly steps: number | undefined;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** simp [rules]: the goal simplified by the default and listed rules. */
export function simpTactic(context: SimpTacticContext): void {
  const { assumptions, backchain, close, compute, current, goal, instanceSearch, kernel, line, replaceWith, scope, simp, step, steps, variables, visibility } = context;
  const names = simp.trim() ? splitTopLevel(simp, ",").map(item => item.trim()) : [];
  const selectedLocals = new Map(names.map(item => [item, resolveLocalProof(current.locals, item, line.number, { kernel, scope, assumptions: current.assumptions }) ?? applicationRule(kernel, item, current, variables, line.number, scope, current.goal)]));
  const localRules = [...selectedLocals.values()].flatMap(item => item ? [item.proof] : []);
  const external = names.filter(item => !selectedLocals.get(item));
  const rules = withNegationEquivalences(kernel,
    [...defaultSimpRules(kernel, scope, [current.goal]), ...resolveRules(kernel, external, line.number, scope), ...localRules],
    current.assumptions);
  if (current.goal.tag !== "eq") {
    const options = createSimpSession({
      backchain, visibility, compute, instances: instanceSearch,
      // A subset goal is unfolded by itself, as settle does, with or
      // without named rules.
      using: [...rules, ...defaultSettleRules(kernel, line.number, scope)],
      assumptions: current.assumptions, facts: [...current.locals.values()].map(item => item.proof),
      ground: defaultGroundRules(kernel, line.number, scope),
      // `simp` closes a logical goal with the full search when it can,
      // and otherwise falls back to a deterministic checked rewrite,
      // which crosses binders as it does in a fact.
      fuel: 1_000, underBinders: true,
    });
    try {
      close(line, settle(kernel, current.goal, options));
    } catch (closingError) {
      // A guard goal such as `F(f) : F(a) ⟶ F(b)` is rewritten to a
      // fixpoint and then closed by the search or the instance registry;
      // otherwise the rewritten guard is the remaining goal.
      if (current.goal.tag === "pred" && isTransparentPredicate(kernel, current.goal.pred, visibility)) {
        let target: Formula = current.goal;
        const lifts: Array<(proof: Proof) => Proof> = [];
        const seen = new Set<string>();
        for (let step = 0; step < 256; step += 1) {
          const key = canonical(target);
          if (seen.has(key)) break;
          seen.add(key);
          let rewritten: GoalRewrite;
          try { rewritten = simplifyFormulaGoal(kernel, target, options); } catch { break; }
          if (formulaEquals(rewritten.goal, target)) break;
          target = rewritten.goal;
          lifts.push(rewritten.lift);
        }
        const finish = (proof: Proof): Proof => {
          for (let index = lifts.length - 1; index >= 0; index -= 1) proof = lifts[index]!(proof);
          return proof;
        };
        let evidence: Proof | undefined;
        if (lifts.length) { try { evidence = settle(kernel, target, options); } catch {} }
        if (!evidence && target.tag === "pred" && target.args.length) {
          try {
            const instances = prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope),
              current.assumptions, [...current.locals.values()].map(item => item.proof), {}, visibility);
            evidence = instances.prove(target.args.at(-1)!, target.pred, target.args.slice(0, -1)) ?? undefined;
          } catch {}
        }
        if (evidence) { close(line, finish(evidence)); return; }
        if (lifts.length) { replaceWith(line, [{ goal: target }], ([proof]) => finish(proof!)); return; }
        throw closingError;
      }
      // The residue after the checked rewrites, taken to a bounded
      // fixed point with ⊥ absorbed, is closed when the search or the
      // propositional decision over its atoms settles it; otherwise it
      // is the next goal.
      let target: Formula = current.goal;
      const lifts: Array<(proof: Proof) => Proof> = [];
      const seen = new Set<string>();
      // The atoms the rules settle become ⊤ or ⊥ wherever they occur,
      // closed numerals are evaluated, and the truth values are absorbed.
      // An inline set-builder in the goal opens to its bound and its
      // condition; the bound's membership, k + 1 ∈ ℕ, is settled by the
      // certified typing rules, as typecheck would settle it. Goals
      // without a set-builder keep the residue they always had.
      const opensSetBuilder = formulaMentionsLiftedSeparation(current.goal);
      const typingFacts = (): Proof[] => {
        if (!opensSetBuilder) return [];
        const found: Proof[] = [];
        const facts = [...current.locals.values()].map(item => item.proof);
        const visit = (formula: Formula): void => {
          switch (formula.tag) {
            case "and": case "or": case "iff": case "imp": visit(formula.left); visit(formula.right); return;
            case "pred": {
              const typing = formula.pred === "in" && formula.args.length === 2;
              if (!typing) return;
              try {
                const proof = proveRefinement(kernel, formula.args.at(-1)!, formula.pred, formula.args.slice(0, -1), current.assumptions, facts, visibility);
                if (proof) found.push(proof);
              } catch {}
              return;
            }
            default: return;
          }
        };
        visit(target);
        return found;
      };
      const decide = (): void => {
        const decided = decideTruthValues(kernel, target, [...rules, ...typingFacts()], current.assumptions, variables, compute);
        if (decided) { target = decided.formula; lifts.push(decided.backward); }
      };
      decide();
      for (let step = 0; step < 64; step += 1) {
        const key = canonical(target);
        if (seen.has(key)) break;
        seen.add(key);
        let rewritten: GoalRewrite;
        try { rewritten = simplifyFormulaGoal(kernel, target, options); }
        catch {
          // An instance under a binder that mentions the bound
          // variable is reached as unfold reaches it.
          const deeper = formulaHasBinder(target)
            ? unfoldThroughout(kernel, target, rules, current.assumptions,
              [...current.locals.values()].map(item => item.proof), visibility, variables)
            : undefined;
          if (!deeper) break;
          rewritten = { goal: deeper.formula, lift: deeper.backward };
        }
        if (formulaEquals(rewritten.goal, target)) break;
        target = rewritten.goal;
        lifts.push(rewritten.lift);
        const absorbed = absorbBottom(target);
        if (absorbed) { target = absorbed.formula; lifts.push(absorbed.backward); }
        decide();
      }
      if (!lifts.length) throw closingError;
      const finish = (proof: Proof): Proof => {
        for (let index = lifts.length - 1; index >= 0; index -= 1) proof = lifts[index]!(proof);
        return proof;
      };
      if (isTruth(target)) { close(line, finish(truthProof())); return; }
      let evidence: Proof | undefined;
      try { evidence = settle(kernel, target, options); } catch {}
      if (!evidence) {
        try {
          evidence = proveTautology(kernel, target, current.assumptions,
            [...current.locals.values()].map(item => item.proof));
        } catch {}
      }
      if (evidence) close(line, finish(evidence));
      else replaceWith(line, [{ goal: target }], ([proof]) => finish(proof!));
    }
    return;
  }
  // A closed goal is evaluated when its unfolding is within the
  // budget; a polynomial over a structure whose unfolding is
  // exponential in its nesting is left to the rewriting instead.
  if (freeFormulaVariables(current.goal).size === 0) {
    const computed = boundedComputation(kernel, current.goal.left, current.goal.right, compute);
    if (computed) { close(line, computed); return; }
  }
  const simplified = simplifyEqualityGoal(kernel, current.goal, {
    backchain, visibility, compute, fuel: steps, instances: instanceSearch,
    using: rules, assumptions: current.assumptions, facts: [...current.locals.values()].map(item => item.proof),
  });
  if (simplified.goal.tag === "eq" && formulaEquals(simplified.goal, eq(simplified.goal.left, simplified.goal.left))) {
    close(line, simplified.lift(refl(simplified.goal.left)));
    return;
  }
  // A residue the rules closed, 2 = 1 + 1 after h : x = 2, is evaluated.
  if (simplified.goal.tag === "eq" && freeFormulaVariables(simplified.goal).size === 0) {
    const computed = boundedComputation(kernel, simplified.goal.left, simplified.goal.right, compute);
    if (computed) { close(line, simplified.lift(computed)); return; }
    // Nothing rewrote and the evaluation was refused: say why, so the
    // budget can be raised when the computation is meant.
    if (formulaEquals(simplified.goal, current.goal) &&
        !withinComputeBudget(kernel, simplified.goal.left, simplified.goal.right, compute)) {
      const estimate = unfoldedSize(kernel, simplified.goal.left) > unfoldedSize(kernel, simplified.goal.right)
        ? unfoldedSize(kernel, simplified.goal.left) : unfoldedSize(kernel, simplified.goal.right);
      throw new SurfaceError(line.number,
        `simp did not change the goal, and did not evaluate it: its unfolding is estimated at ${estimate} nodes, ` +
        `above the budget of ${compute ?? DEFAULT_COMPUTE_BUDGET}; raise it with simp (compute := ${estimate}) ` +
        `[rules] if the computation is meant, or rewrite with the definitions involved`);
    }
  }
  replaceWith(line, [{ goal: simplified.goal }], ([proof]) => simplified.lift(proof!));
}

/** What simpAtTactic reads of the tactic engine's state for the step it runs. */
export interface SimpAtTacticContext {
  readonly assumptions: readonly Formula[];
  readonly backchain: boolean;
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly compute: ReturnType<typeof parseSimpSettings>["compute"];
  readonly current: TacticGoal;
  readonly instanceSearch: () => RefinementProver | undefined;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly simpAt: readonly (string | undefined)[] | null;
  readonly steps: number | undefined;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** simp [rules] at h: a fact simplified. */
export function simpAtTactic(context: SimpAtTacticContext): void {
  const { assumptions, backchain, close, compute, current, instanceSearch, kernel, line, scope, simpAt, steps, variables, visibility } = context;
  const localName = simpAt[3]!;
  const local = current.locals.get(localName);
  if (!local) throw new SurfaceError(line.number, `unknown local proof ${localName}`);
  const ruleText = simpAt[1] ?? simpAt[2] ?? "";
  const names = ruleText.trim() ? splitTopLevel(ruleText, ",").map(item => item.trim()) : [];
  const selectedLocals = new Map(names.map(item => [item, resolveLocalProof(current.locals, item, line.number, { kernel, scope, assumptions: current.assumptions }) ?? applicationRule(kernel, item, current, variables, line.number, scope, local?.formula)]));
  const localRules = [...selectedLocals.values()].flatMap(item => item ? [item.proof] : []);
  const external = names.filter(item => !selectedLocals.get(item));
  const externalRules = withNegationEquivalences(kernel,
    resolveRules(kernel, external, line.number, scope), current.assumptions);
  const defaults = withNegationEquivalences(kernel, defaultSimpRules(kernel, scope, [local.formula]), current.assumptions);
  const otherFacts = [...current.locals.values()].filter(item => item !== local).map(item => item.proof);
  // A predicate definition or an equivalence named among the rules is
  // opened wherever the fact mentions it, under binders included, as
  // `unfold` opens it, before the rewriting that reaches only the
  // fact's outer proposition.
  const opened = unfoldNamedPredicates(kernel, local, [...defaults, ...externalRules],
    current.assumptions, otherFacts, visibility, variables);
  // An equation between distinct closed literals, or ordered pairs with
  // such a coordinate, refutes the context outright, before the context
  // equalities could rewrite it into a triviality.
  if (opened.formula.tag === "eq") {
    const distinct = proveClosedDisequality(kernel, opened.formula.left, opened.formula.right);
    if (distinct) { close(line, falseElim(current.goal, impElim(distinct, opened.proof))); return; }
  }
  // The rules rewrite: the ones named and the default membership laws.
  // An equation in the context is a rule only when it is named, so
  // the fact is never rewritten into a triviality by a hypothesis it
  // was meant to be compared with; the context still discharges the
  // guards of the rules. Binders are crossed as in the goal.
  const simplifyOptions = createSimpSession({
    backchain, visibility, compute, fuel: steps, instances: instanceSearch,
    using: [...defaults, ...externalRules, ...localRules],
    assumptions: current.assumptions,
    facts: otherFacts, useContextEqualities: false, underBinders: true,
  });
  // An equality the opening produced is normalized further when the
  // context allows; the opened fact stands otherwise.
  const outer = opened.formula.tag === "eq"
    ? ((): LocalProof => {
        try { return simplifyFactThroughLambdas(kernel, opened.proof, simplifyOptions); }
        catch (error) { if (opened === local) throw error; return opened; }
      })()
    : simplifyFormulaFact(kernel, opened.proof, simplifyOptions);
  // An instance under a binder that mentions the bound variable is
  // reached as unfold reaches it, with the binder opened.
  const deeper = outer.formula.tag !== "eq" && formulaHasBinder(outer.formula) && (externalRules.length || localRules.length)
    ? unfoldThroughout(kernel, outer.formula, [...externalRules, ...localRules], current.assumptions, otherFacts, visibility, variables)
    : undefined;
  const simplified: LocalProof = deeper ? { formula: deeper.formula, proof: deeper.forward(outer.proof) } : outer;
  const absorbed = absorbBottom(simplified.formula);
  let result: LocalProof = absorbed
    ? { formula: absorbed.formula, proof: absorbed.forward(simplified.proof) }
    : simplified;
  // The atoms the rules settle are decided in the fact as in a goal; a
  // fact that comes to ⊥ closes the goal.
  const decided = decideTruthValues(kernel, result.formula,
    [...defaults, ...externalRules, ...localRules], current.assumptions, variables, compute);
  if (decided) result = { formula: decided.formula, proof: decided.forward(result.proof) };
  // Two different constructors are never equal: false = true is ⊥.
  const clash = constructorClash(kernel, result.formula, result.proof);
  if (clash) result = { formula: bottom, proof: clash };
  if (result.formula.tag === "bottom") { close(line, falseElim(current.goal, result.proof)); return; }
  // A residue the other facts of the context refute, x ∉ A beside
  // hA : x ∈ A, closes the goal too; otherwise the residue stands as
  // the rules alone left it.
  if (otherFacts.length) {
    const refuted = decideTruthValues(kernel, result.formula,
      [...defaults, ...externalRules, ...localRules, ...otherFacts], current.assumptions, variables, compute);
    if (refuted?.formula.tag === "bottom") { close(line, falseElim(current.goal, refuted.forward(result.proof))); return; }
  }
  current.locals.set(localName, result);
}

/** What simpaTactic reads of the tactic engine's state for the step it runs. */
export interface SimpaTacticContext {
  readonly assumptions: readonly Formula[];
  readonly backchain: boolean;
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly compute: ReturnType<typeof parseSimpSettings>["compute"];
  readonly current: TacticGoal;
  readonly instanceSearch: () => RefinementProver | undefined;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly scope: SurfaceScope;
  readonly simpa: readonly (string | undefined)[] | null;
  readonly step: TacticStepSyntax;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** simpa [rules] using e: the goal and the fact simplified alike, then closed by it. */
export function simpaTactic(context: SimpaTacticContext): void {
  const { assumptions, backchain, close, compute, current, instanceSearch, kernel, line, scope, simpa, step, variables, visibility } = context;
  const ruleText = simpa[1] ?? simpa[2] ?? "";
  const names = ruleText.trim() ? splitTopLevel(ruleText, ",").map(item => item.trim()) : [];
  const selectedLocals = new Map(names.map(item => [item, resolveLocalProof(current.locals, item, line.number, { kernel, scope, assumptions: current.assumptions }) ?? applicationRule(kernel, item, current, variables, line.number, scope, current.goal)]));
  const localRules = [...selectedLocals.values()].flatMap(item => item ? [item.proof] : []);
  const external = names.filter(item => !selectedLocals.get(item));
  const sourceProof = parseProofExpression(kernel, simpa[3]!, current, variables, line.number, scope);
  const rules = [...defaultSimpRules(kernel, scope, [current.goal, kernel.checkProof(sourceProof, current.assumptions)]),
    ...resolveRules(kernel, external, line.number, scope), ...localRules];
  const options = createSimpSession({
    backchain, visibility, compute, instances: instanceSearch,
    underBinders: true,
    using: rules,
    assumptions: current.assumptions,
    facts: [...current.locals.values()].map(item => item.proof).filter(item => item !== sourceProof),
    ground: defaultGroundRules(kernel, line.number, scope),
  });
  const sourceFormula = kernel.checkProof(sourceProof, current.assumptions);
  const simplified = simplifyFactThroughLambdas(kernel, sourceProof, options);
  void sourceFormula;
  // Normalize the target before logical search. In particular a definition
  // beneath an existential must not trigger guesses for its witnesses.
  let target = current.goal;
  const lifts: Array<(proof: Proof) => Proof> = [];
  const seen = new Set<string>();
  for (let step = 0; step < 256 && !formulaEquals(simplified.formula, target); step += 1) {
    const key = canonical(target);
    if (seen.has(key)) break;
    seen.add(key);
    let rewritten;
    try {
      rewritten = target.tag === "eq"
        ? simplifyEqualityGoal(kernel, target, options)
        : simplifyFormulaGoal(kernel, target, options);
    } catch { rewritten = undefined; }
    // Inside the lambdas of an equation, as the fact's are.
    if ((!rewritten || formulaEquals(rewritten.goal, target)) && target.tag === "eq" && liftedInFormula(target).length) {
      try { rewritten = simplifyFormulaGoal(kernel, target, options); } catch { rewritten = undefined; }
    }
    if (!rewritten || formulaEquals(rewritten.goal, target)) break;
    target = rewritten.goal;
    lifts.push(rewritten.lift);
  }
  let proof = formulaEquals(simplified.formula, target) ? simplified.proof : settle(kernel, target, {
    ...options,
    facts: [...current.locals.values()].map(item => item.proof).concat(simplified.proof),
  });
  for (let index = lifts.length - 1; index >= 0; index -= 1) proof = lifts[index]!(proof);
  close(line, proof);
}

/** Whether a formula mentions an inline set-builder, a lifted separation. */
function formulaMentionsLiftedSeparation(formula: Formula): boolean {
  const term = (item: Term): boolean => item.tag === "app" && (isLiftedSeparation(item.fn) || item.args.some(term));
  switch (formula.tag) {
    case "bottom": return false;
    case "eq": return term(formula.left) || term(formula.right);
    case "pred": return formula.args.some(term);
    case "forall": case "exists": return formulaMentionsLiftedSeparation(formula.body);
    default: return formulaMentionsLiftedSeparation(formula.left) || formulaMentionsLiftedSeparation(formula.right);
  }
}
