// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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

/** What refineTactic reads of the tactic engine's state for the step it runs. */
export interface RefineTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly refine: readonly (string | undefined)[] | null;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** refine ⟨a, ?_, …⟩ and exact ⟨…⟩: an anonymous constructor with holes, its components in order. */
export function refineTactic(context: RefineTacticContext): void {
  const { assumptions, close, current, goal, kernel, line, refine, replaceWith, scope, variables, visibility } = context;
  let entries = splitTopLevel(refine[1]!, ",").map(item => item.trim());
  if (entries.length === 0 || entries.some(item => item.length === 0)) {
    throw new SurfaceError(line.number, "refine expects a comma-separated constructor pattern");
  }
  let refineGoal = current.goal;
  let foldRefinement = (proof: Proof): Proof => proof;
  // A predicate goal opens through its definition, its generated guards
  // discharged from the context, when the body is a constructor shape;
  // so does a predicate met inside the constructor, Wrapped(A) opening
  // to ∃ B, Guarded(A, B) and then Guarded(A, B) to its conjunction.
  const openConstructor = (target: Formula): { reduced: Formula; fold: (proof: Proof) => Proof } | undefined => {
    if (target.tag !== "pred") return undefined;
    try {
      const opening = atomOpeningRule(kernel, scope, line.number, target);
      if (!opening) throw new Error("not a transparent constructor");
      const unfolded = unfoldGoal(kernel, opening.rule, target, current.assumptions, line.number);
      let reduced = unfolded.formula;
      let rebuild = (proof: Proof): Proof => proof;
      const facts = [
        ...current.assumptions.map(formula => ({ formula, proof: assume(formula) })),
        ...current.locals.values(),
      ];
      for (let index = 0;
        index < opening.guards && reduced.tag === "and";
        index += 1) {
        const evidence = facts.find(item => formulaEquals(item.formula, reduced.left))?.proof ??
          (reduced.left.tag === "pred" && reduced.left.args.length > 0
            ? proveRefinement(kernel, reduced.left.args.at(-1)!, reduced.left.pred,
              reduced.left.args.slice(0, -1), current.assumptions,
              [...current.locals.values()].map(item => item.proof), visibility)
            : undefined);
        if (!evidence) break;
        const previous = rebuild;
        rebuild = proof => previous(andIntro(evidence, proof));
        reduced = reduced.right;
      }
      if (reduced.tag === "exists" || reduced.tag === "and" || reduced.tag === "iff") {
        return { reduced, fold: proof => impElim(unfolded.fold, rebuild(proof)) };
      }
    } catch {
      // Keep the authored goal when it is not a transparent constructor.
    }
    return undefined;
  };
  const opened = openConstructor(refineGoal);
  if (opened) ({ reduced: refineGoal, fold: foldRefinement } = opened);
  let cursor = 0;
  const holes: Formula[] = [];
  const witnessGuards = new Set<string>();
  // Whether an entry is evidence for a formula: a hole, a keyword, a
  // nested constructor, or a proof expression that proves it.
  const provesEntry = (entry: string, formula: Formula): boolean => {
    if (entry === "_" || entry === "?_" || entry === "assumption" || entry === "rfl" || entry.startsWith("⟨")) return true;
    // A script is evidence where it proves the formula; any other proof
    // expression is evidence wherever it stands, as it always was.
    const script = /^\(?\s*by\s/u.test(entry);
    try {
      const proof = parseProofExpression(kernel, entry, current, variables, line.number, scope, { expectedConclusion: formula });
      return !script || formulaEquals(kernel.checkProof(proof, current.assumptions), formula);
    } catch { return false; }
  };
  // A bound proved by a fact in context or by typing.
  const routineBound = (formula: Formula): Proof | undefined => {
    const local = [...current.locals.values()].find(item => formulaEquals(item.formula, formula));
    const assumed = current.assumptions.find(item => formulaEquals(item, formula));
    if (local) return local.proof;
    if (assumed) return assume(assumed);
    if (formula.tag !== "pred" || !formula.args.length) return undefined;
    try {
      return proveRefinement(kernel, formula.args.at(-1)!, formula.pred, formula.args.slice(0, -1), current.assumptions,
        [...current.locals.values()].map(item => item.proof), visibility);
    } catch { return undefined; }
  };
  const build = (formula: Formula, entryPosition = true): ((proofs: readonly Proof[]) => Proof) => {
    const next = entries[cursor];
    // A hole at a conjunction with entries still to come stands for the
    // first conjunct; the entries after it fill the rest, as ⟨a, ?_, c⟩
    // for A ∧ B ∧ C reads. A final hole stands for everything left.
    const descends = formula.tag === "and" && cursor < entries.length - 1;
    // A final `_` at a conjunction or an equivalence likewise leaves
    // the whole of it, as ⟨hp, _⟩ into a set-builder whose condition is
    // a conjunction reads.
    const wholeHole = next === "?_" || (next === "_" && (formula.tag === "and" || formula.tag === "iff"));
    if (entryPosition && wholeHole && !descends) {
      cursor += 1;
      const index = holes.length;
      holes.push(formula);
      return proofs => proofs[index]!;
    }
    // A nested constructor for a predicate definition is assembled as its
    // own exact ⟨…⟩, which unfolds the definition at its top level.
    if (entryPosition && next?.startsWith("⟨") && next.endsWith("⟩") && formula.tag === "pred") {
      const proof = parseProofExpression(kernel, next, current, variables, line.number, scope,
        { expectedConclusion: formula });
      cursor += 1;
      return () => proof;
    }
    // A nested constructor with entries after it fills the first
    // conjunct, as ⟨⟨x, hx, rfl⟩, b⟩ for (∃ x, …) ∧ B reads.
    if (next?.startsWith("⟨") && next.endsWith("⟩")) {
      // With entries after it, the nested constructor fills the first
      // conjunct and the entries after it fill the rest; a predicate
      // whose definition is a conjunction opens first.
      const after = cursor < entries.length - 1;
      let shape: Formula = formula;
      let foldShape = (proof: Proof): Proof => proof;
      if (after && formula.tag === "pred") {
        const layer = openConstructor(formula);
        if (layer && layer.reduced.tag === "and") { shape = layer.reduced; foldShape = layer.fold; }
      }
      const target = after && shape.tag === "and" ? shape.left : formula;
      const outerEntries = entries, outerCursor = cursor;
      entries = splitTopLevel(next.slice(1, -1), ",").map(item => item.trim());
      if (entries.length < 2 || entries.some(item => !item)) {
        throw new SurfaceError(line.number, "nested refine expects at least two constructor entries");
      }
      cursor = 0;
      const nested = build(target, false);
      if (cursor !== entries.length) {
        throw new SurfaceError(line.number, "nested refine has unused constructor entries");
      }
      entries = outerEntries;
      cursor = outerCursor + 1;
      if (target !== formula) {
        const right = build((shape as Extract<Formula, { readonly tag: "and" }>).right);
        return proofs => foldShape(andIntro(nested(proofs), right(proofs)));
      }
      return nested;
    }
    // An existential component may already have a complete proof: a
    // fact whose statement is the existential, in any position, or a
    // proof expression written as the last entry. A term is a witness
    // only when the entry is not such a fact.
    const existentialFact = (entry: string | undefined): boolean => {
      if (!entry || variables.has(entry)) return false;
      if (/^[\p{L}_][\p{L}\p{M}\p{N}_.']*$/u.test(entry)) {
        return resolveLocalProof(current.locals, entry, line.number, { kernel, scope, assumptions: current.assumptions }) !== undefined;
      }
      return findTopLevelWord(entry, "with") >= 0 || findTopLevelWord(entry, "at") >= 0;
    };
    if (entryPosition && formula.tag === "exists" && next !== "_" &&
        (cursor === entries.length - 1 || existentialFact(next))) {
      try {
        const proof = parseProofExpression(kernel, next!, current, variables, line.number, scope,
          { expectedConclusion: formula });
        if (formulaEquals(kernel.checkProof(proof, current.assumptions), formula)) {
          cursor += 1;
          return () => proof;
        }
      } catch {
        // A term witness is not necessarily a proof reference.
      }
    }
    if (formula.tag === "exists") {
      const entry = entries[cursor];
      if (entry === undefined) {
        throw new SurfaceError(line.number,
          `refine needs a witness for ${formatFormula(formula)}`);
      }
      // `_` as the witness: the next entry, a proof, states the body at
      // the witness (or its first conjunct when entries follow), and
      // matching the two fixes it, as Lean's ⟨_, h⟩ does.
      let inferred: Term | undefined;
      if (entry === "_") {
        const following = entries[cursor + 1];
        if (following && following !== "_" && following !== "?_") {
          try {
            const evidence = parseProofExpression(kernel, following, current, variables, line.number, scope, {});
            const stated = kernel.checkProof(evidence, current.assumptions);
            const pattern = cursor + 1 < entries.length - 1 && formula.body.tag === "and" ? formula.body.left : formula.body;
            const substitution = new Map<string, Term>();
            if (matchFormula(pattern, stated, new Set([formula.variable]), substitution)) inferred = substitution.get(formula.variable);
          } catch (error) {
            if (!(error instanceof SurfaceError) && !(error instanceof KernelError)) throw error;
          }
        }
        if (!inferred) {
          throw new SurfaceError(line.number,
            "refine cannot infer an existential witness; write the witness explicitly");
        }
      }
      cursor += 1;
      const witness = inferred ?? existentialWitness(kernel, scope, line.number, formula, parseTerm(entry, kernel, variables, line.number, scope));
      const instance = substituteFormula(formula.body, formula.variable, witness);
      // The bound of the witness, a ∈ ℕ in ∃ a ∈ ℕ, …, is routine.
      if (instance.tag === "and") witnessGuards.add(formulaCanonical(instance.left));
      // A bound need not be written: an entry where the bound stands
      // that does not prove it, or the conjunction it opens, stands for
      // what follows, and the bound is proved by a fact or by typing.
      // So ⟨1, 1, (by omega)⟩ proves ∃ a ∈ ℕ, ∃ b ∈ ℕ, n = 3 * a + 5 * b,
      // as Lean's ⟨1, 1, by omega⟩ proves its typed existentials.
      if (instance.tag === "and" && cursor < entries.length && !provesEntry(entries[cursor]!, instance.left) &&
          !provesEntry(entries[cursor]!, instance)) {
        const routine = routineBound(instance.left);
        if (routine) {
          const evidence = build(instance.right);
          return proofs => existsIntro(formula.variable, formula.body, witness, andIntro(routine, evidence(proofs)));
        }
      }
      const evidence = build(instance);
      return proofs => existsIntro(formula.variable, formula.body, witness, evidence(proofs));
    }
    // A (by …) entry proves the component it stands for, never the whole
    // conjunction its tactic might also prove.
    const scripted = /^\(?\s*by\s/u.test(entries[cursor] ?? "");
    if ((formula.tag === "and" || formula.tag === "iff") && entries[cursor] !== "_" && !scripted &&
      !(descends && entries[cursor]?.startsWith("⟨"))) {
      try {
        const proof = parseProofExpression(kernel, entries[cursor]!, current, variables, line.number, scope,
          { expectedConclusion: formula });
        if (formulaEquals(kernel.checkProof(proof, current.assumptions), formula)) {
          cursor += 1;
          return () => proof;
        }
      } catch {
        // If the next entry is not evidence for the whole connective,
        // interpret the pattern structurally below.
      }
    }
    if (formula.tag === "and") {
      const left = build(formula.left);
      const right = build(formula.right);
      return proofs => andIntro(left(proofs), right(proofs));
    }
    if (formula.tag === "iff") {
      const forward = build(imp(formula.left, formula.right));
      const backward = build(imp(formula.right, formula.left));
      return proofs => iffIntro(forward(proofs), backward(proofs));
    }
    // A predicate with more entries than one still to place opens
    // through its definition, as the constructor's shape demands.
    // A keyword entry, `assumption`, `rfl`, or a `by` block, is the
    // predicate's own evidence and opens nothing.
    const keywordEntry = next === "assumption" || next === "rfl" || next === "reflexivity" || /^by\b/.test(next ?? "");
    if (formula.tag === "pred" && cursor < entries.length - 1 && next !== "_" && next !== "?_" && !keywordEntry) {
      const layer = openConstructor(formula);
      if (layer) {
        // The entry is the predicate's own evidence when it proves it,
        // directly or through a definition; the layer opens otherwise.
        let direct: Proof | undefined;
        try {
          const proof = parseProofExpression(kernel, next!, current, variables, line.number, scope,
            { expectedConclusion: formula });
          const actual = kernel.checkProof(proof, current.assumptions);
          direct = formulaEquals(actual, formula) ? proof
            : bridgeDefinition(kernel, scope, line.number, proof, actual, formula, current.assumptions, current.locals);
        } catch {
          // Not a proof reference: the entries fill the opened layer.
        }
        if (direct) {
          cursor += 1;
          const evidence = direct;
          return () => evidence;
        }
        const inner = build(layer.reduced);
        return proofs => layer.fold(inner(proofs));
      }
    }
    const entry = entries[cursor];
    if (entry === undefined) {
      throw new SurfaceError(line.number,
        `refine needs evidence for ${formatFormula(formula)}`);
    }
    cursor += 1;
    // A `_` whose proposition is routine, a fact in context or a typing
    // or membership typecheck proves, x ∈ ℕ for a witness x, is filled
    // at once; otherwise it is a goal left to the next lines, as `?_`
    // always is.
    if (entry === "_" && witnessGuards.has(formulaCanonical(formula))) {
      const local = [...current.locals.values()].find(item => formulaEquals(item.formula, formula));
      const assumed = current.assumptions.find(item => formulaEquals(item, formula));
      let routine: Proof | undefined = local?.proof ?? (assumed ? assume(assumed) : undefined);
      if (!routine && formula.tag === "pred" && formula.args.length > 0) {
        try {
          routine = proveRefinement(kernel, formula.args.at(-1)!, formula.pred, formula.args.slice(0, -1), current.assumptions,
            [...current.locals.values()].map(item => item.proof), visibility);
        } catch { routine = undefined; }
      }
      if (routine) {
        const filled = routine;
        return () => filled;
      }
    }
    // A hole in any position, `_` or `?_`, is a goal left to the next lines.
    if (entry === "_" || entry === "?_") {
      const index = holes.length;
      holes.push(formula);
      return proofs => proofs[index]!;
    }
    const proof = entry === "rfl" || entry === "reflexivity"
      ? (() => {
          if (formula.tag !== "eq" || !termEquals(formula.left, formula.right)) {
            throw new SurfaceError(line.number,
              `${entry} cannot establish ${formatFormula(formula)}`);
          }
          return refl(formula.left);
        })()
      : entry === "assumption"
        ? (() => {
            const local = [...current.locals.values()].find(item => formulaEquals(item.formula, formula));
            const assumed = current.assumptions.find(item => formulaEquals(item, formula));
            if (!local && !assumed) {
              throw new SurfaceError(line.number,
                `no assumption proves ${formatFormula(formula)}`);
            }
            return local?.proof ?? assume(assumed!);
          })()
        : parseProofExpression(kernel, entry, current, variables, line.number, scope,
          { expectedConclusion: formula });
    const actual = kernel.checkProof(proof, current.assumptions);
    if (!formulaEquals(actual, formula)) {
      const bridged = bridgeDefinition(kernel, scope, line.number, proof, actual, formula, current.assumptions, current.locals);
      if (!bridged) {
        throw new SurfaceError(line.number,
          `${entry} proves ${formatFormula(actual)}, but refine needs ${formatFormula(formula)}`);
      }
      return () => bridged;
    }
    return () => proof;
  };
  const assemble = build(refineGoal, false);
  if (cursor !== entries.length) {
    throw new SurfaceError(line.number,
      `refine has ${entries.length - cursor} unused constructor ${entries.length - cursor === 1 ? "entry" : "entries"}`);
  }
  if (holes.length === 0) close(line, foldRefinement(assemble([])));
  else replaceWith(line, holes.map(goal => ({ goal })), proofs => foldRefinement(assemble(proofs)));
}
