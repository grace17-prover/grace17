// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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
import { elaborateTacticTheorem, formulaMentionsSymbol } from "../tactic-engine.ts";
import type { TacticStepSyntax } from "../tactic-syntax.ts";

/** What unfoldTactic reads of the tactic engine's state for the step it runs. */
export interface UnfoldTacticContext {
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly name: string;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly scope: SurfaceScope;
  readonly unfold: readonly (string | undefined)[] | null;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** unfold f (at h): a definition replaced by its body. */
export function unfoldTactic(context: UnfoldTacticContext): void {
  const { current, goal, kernel, line, name, replaceWith, scope, unfold, variables, visibility } = context;
  const targetFormula = unfold[2] ? current.locals.get(unfold[2]!)?.formula : current.goal;
  const notationCandidates = visibleInfixNotationGroups(kernel, scope, line.number).get(unfold[1]!);
  const matchingNotation = notationCandidates?.filter(item =>
    targetFormula && formulaMentionsSymbol(targetFormula, item.target)) ?? [];
  if (notationCandidates && notationCandidates.length > 1 && matchingNotation.length !== 1) {
    const alternatives = notationCandidates.map(item =>
      `${notationTypeLabel(item)}: ${item.target}`).join(", ");
    throw new SurfaceError(line.number,
      `unfold ${unfold[1]} is overloaded and the selected proposition does not determine one definition; use ${alternatives}`);
  }
  const definitionReference = matchingNotation[0]?.target ?? notationCandidates?.[0]?.target ?? unfold[1]!;
  // The formula being unfolded decides among declarations of one name.
  const rule = resolveProof(kernel, definitionReference, line.number,
    targetFormula ? { ...scope, goal: () => targetFormula } : scope, true);
  const generatedGuards = predicateSoftGuardCount(definitionReference, kernel, scope);
  // One rule for every shape of goal or fact: the named definition is
  // opened at every instance, under any connective or relation and
  // inside arguments, and nothing else changes. A head instance goes
  // first, through the definition's equivalence with its generated
  // guards peeled (for a fact) or supplied (for a goal); the pass over
  // the rest reaches every remaining instance. Local facts discharge a
  // rule's premises only; they never rewrite, so the result does not
  // depend on which equalities are in context.
  // A measured function's equations mention the function again, so they
  // open the calls the formula has, once each, and not the new ones.
  const recursiveName = (rule as { readonly name?: string }).name;
  const recursiveEntry = recursiveName ? [...registrationTables(kernel, scope).equations]
    .find(([, items]) => items.some(item => (item as { readonly name?: string }).name === recursiveName)) : undefined;
  const recursiveFunction = recursiveEntry?.[0];
  // A function defined by its graph, defgraph f, is applied as f(…)(k):
  // its value law opens those applications.
  const valueLaw = rule.rule === "definition" ? `${rule.name}.value` : undefined;
  const rules = recursiveEntry ? recursiveEntry[1] : [
    ...definitionEquations(kernel, rule),
    ...(valueLaw && kernel.theorems.has(valueLaw) ? [theorem(valueLaw)] : []),
  ];
  const callCount = (formula: Formula | undefined): number => {
    if (!recursiveFunction || !formula) return 256;
    const seen = new Set<string>();
    const visitTerm = (term: Term): void => {
      if (term.tag !== "app") return;
      if (term.fn === recursiveFunction) seen.add(termCanonical(term));
      term.args.forEach(visitTerm);
    };
    const visit = (item: Formula): void => {
      switch (item.tag) {
        case "eq": visitTerm(item.left); visitTerm(item.right); return;
        case "pred": item.args.forEach(visitTerm); return;
        case "bottom": return;
        case "forall": case "exists": visit(item.body); return;
        default: visit(item.left); visit(item.right);
      }
    };
    visit(formula);
    return seen.size;
  };
  const unfoldLimit = callCount(targetFormula);
  const otherFacts = (except?: LocalProof): Proof[] =>
    [...current.locals.values()].filter(item => item !== except).map(item => item.proof);
  if (unfold[2]) {
    const local = current.locals.get(unfold[2]!);
    if (!local) throw new SurfaceError(line.number, `unknown local proof ${unfold[2]}`);
    let head: LocalProof | undefined;
    try {
      let unfolded = unfoldFormula(kernel, rule, local, current.assumptions, line.number);
      // Generated domain guards are recoverable from the original
      // predicate fact, but old-style proofs expect `unfold P at h` to
      // expose P's authored body. Peel exactly those generated conjuncts.
      for (let index = 0; index < generatedGuards && unfolded.formula.tag === "and"; index += 1) {
        unfolded = { formula: unfolded.formula.right, proof: andElimRight(unfolded.proof) };
      }
      head = unfolded;
    } catch { head = undefined; }
    const start = head ?? local;
    const rest = unfoldThroughout(kernel, start.formula, rules, current.assumptions,
      otherFacts(local), visibility, variables, head && recursiveFunction ? unfoldLimit - 1 : unfoldLimit);
    if (!head && !rest) {
      throw new SurfaceError(line.number,
        `unfold ${unfold[1]} finds nothing to unfold in ${unfold[2]} : ${formatFormula(local.formula)}` +
        setBuilderUnfoldHint(kernel, rule, unfold[1]!, local.formula));
    }
    current.locals.set(unfold[2]!,
      rest ? { formula: rest.formula, proof: rest.forward(start.proof) } : start);
  } else {
    let head: { readonly formula: Formula; readonly fold: (proof: Proof) => Proof } | undefined;
    if (current.goal.tag === "pred") {
      try {
        const unfolded = unfoldGoal(kernel, rule, current.goal, current.assumptions, line.number);
        let reduced = unfolded.formula;
        let rebuild: (proof: Proof) => Proof = proof => proof;
        const facts = [
          ...current.assumptions.map(formula => ({ formula, proof: assume(formula) })),
          ...current.locals.values(),
        ];
        for (let index = 0; index < generatedGuards && reduced.tag === "and"; index += 1) {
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
        head = { formula: reduced, fold: proof => impElim(unfolded.fold, rebuild(proof)) };
      } catch { head = undefined; }
    }
    const start = head?.formula ?? current.goal;
    const rest = unfoldThroughout(kernel, start, rules, current.assumptions,
      otherFacts(), visibility, variables, head && recursiveFunction ? unfoldLimit - 1 : unfoldLimit);
    if (!head && !rest) {
      throw new SurfaceError(line.number,
        `unfold ${unfold[1]} finds nothing to unfold in the goal ${formatFormula(current.goal)}` +
        setBuilderUnfoldHint(kernel, rule, unfold[1]!, current.goal));
    }
    const fold = head?.fold;
    replaceWith(line, [{ goal: rest?.formula ?? start }], ([proof]) => {
      const inner = rest ? rest.backward(proof!) : proof!;
      return fold ? fold(inner) : inner;
    });
  }
}

/** What rewriteTactic reads of the tactic engine's state for the step it runs. */
export interface RewriteTacticContext {
  readonly assumptions: readonly Formula[];
  readonly before: TacticStateSnapshot;
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly current: TacticGoal;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly lineIndex: number;
  readonly lines: SourceLine[];
  readonly name: string;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly rewrite: readonly [string, string | undefined, string, string | undefined, boolean] | undefined;
  readonly scope: SurfaceScope;
  readonly step: TacticStepSyntax;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
}

/** rw h and rewrite h (at a, b): rewriting with an equation or equivalence, under binders when needed. */
export function rewriteTactic(context: RewriteTacticContext): void {
  const { assumptions, before, close, current, goal, kernel, line, lineIndex, lines, name, replaceWith, rewrite, scope, step, variables, visibility } = context;
  const reverse = Boolean(rewrite[1]);
  let reference = rewrite[2]!.trim();
  // `rw (thm with facts)` groups an application as a rule, as a with
  // list does; the parentheses carry no further meaning here.
  while (outerParenthesized(reference)) reference = reference.slice(1, -1).trim();
  const localRule = resolveLocalProof(current.locals, reference, line.number, { kernel, scope, assumptions: current.assumptions });
  // `rw moves with p, hp` rewrites with the instance the application
  // names, as `have inst := moves with p, hp` followed by `rw inst` does;
  // so do the explicit instantiations `rw (thm at terms)` and
  // `rw thm{x := t}`.
  const applied = !localRule && (findTopLevelWord(reference, "with") >= 0 ||
    findTopLevelWord(reference, "at") >= 0 || reference.endsWith("}"));
  // The facts named after `at` are rewritten in turn; the goal otherwise.
  const locations = rewrite[3] ? splitTopLevel(rewrite[3], ",").map(item => item.trim()) : [undefined];
  // A rule that says nothing once n + 1 is succ(n), add.right_one or a
  // fact n + 1 = succ(n), rewrites nothing: the step is a no-op.
  // An instance that has become t = t, add.right_one at n, rewrites
  // nothing wherever it is used.
  if (applied) {
    try {
      const instance = kernel.checkProof(parseProofExpression(kernel, reference, current, variables, line.number, scope), current.assumptions);
      if (instance.tag === "eq" && termEquals(instance.left, instance.right)) return;
      // Trivial up to the successor's spelling, with nothing of its
      // source side left to rewrite: the normal form already holds.
      if (instance.tag === "eq" && successorTrivial(instance)) {
        const source = reverse ? instance.right : instance.left;
        const targets = rewrite[3]
          ? splitTopLevel(rewrite[3], ",").map(item => current.locals.get(item.trim())?.formula)
          : [current.goal];
        const key = JSON.stringify(source);
        if (targets.every(item => item && !JSON.stringify(item).includes(key))) return;
      }
    } catch { /* reported below */ }
  }
  if (!applied) {
    try {
      const rules = localRule ? [localRule.proof] : resolveRules(kernel, [reference], line.number, scope);
      // Not where an add(t, 1) is written out: there the rule rewrites.
      const target = rewrite[3] ? undefined : current.goal;
      const spelled = target ? JSON.stringify(target).includes(`"fn":"${NATURAL_ADDITION}"`) : true;
      const statements = rules.map(rule => kernel.checkProof(rule, current.assumptions));
      const addFree = statements.every(item => !JSON.stringify(item).includes(`"fn":"${NATURAL_ADDITION}"`));
      if ((!spelled || addFree) && rules.length && statements.every(successorTrivial)) {
        // As a rewrite closes a goal it leaves reflexive, a goal equal
        // up to the spelling of the successor is closed.
        const goal = current.goal;
        if (!rewrite[3] && goal.tag === "eq" && successorTrivial(goal)) {
          try { close(line, refl(goal.left)); } catch { /* left open */ }
        }
        return;
      }
    } catch { /* reported below */ }
  }
  let rewritten: ReturnType<typeof rewriteGoal> | undefined;
  for (const location of locations) {
    // A projection as the location, `at h.right.right`, is bound under
    // that name first and the bound fact is rewritten.
    const local = location
      ? resolveLocalProof(current.locals, location, line.number, { kernel, scope, assumptions: current.assumptions })
      : undefined;
    if (location && !local) {
      throw new SurfaceError(line.number, `unknown local proof ${location}` + (variables.has(location)
        ? `; ${location} is a variable, not a local fact; in a rw list, an entry applied with its own at or with list is parenthesized, rw [(thm at a with h), thm2]`
        : ""));
    }
    if (location && local && !current.locals.has(location)) current.locals.set(location, local);
    let candidates: readonly Proof[];
    // A rule named by a definition is the first of its equations that
    // applies; the instances of a rule's side that a with list leaves
    // open are each rewritten in turn.
    let everyCandidate = false;
    // `rw (by ring : a * b - a * c = a * (b - c))` rewrites with the
    // equation the inline proof establishes, as Lean's `rw [show … by …]`.
    if (/^by\s/u.test(reference)) {
      candidates = [parseProofExpression(kernel, `(${reference})`, current, variables, line.number, scope)];
    } else if (applied) {
      const withIndex = findTopLevelWord(reference, "with");
      const head = (withIndex >= 0 ? reference.slice(0, withIndex) : reference).trim();
      const ruleName = /^(.*?)(?:\s+at\s.*|\{.*)?$/u.exec(head)?.[1]?.trim() ?? head;
      // The goal, or the fact being rewritten, fixes the parameters the
      // facts leave open: the rule's rewritten side must occur in it.
      const rewriteTarget = { formula: local ? local.formula : current.goal, reverse, ...(location ? { name: location } : {}) };
      try {
        try {
          candidates = [parseProofExpression(kernel, reference, current, variables, line.number, scope, { rewriteTarget })];
        } catch (error) {
          if (!(error instanceof RewriteInstancesError)) throw error;
          candidates = error.instances.map(instance => parseProofExpression(kernel, reference, current, variables,
            line.number, scope, { rewriteTarget, rewriteInstance: instance }));
          everyCandidate = true;
        }
      } catch (error) {
        if (!(error instanceof SurfaceError)) throw error;
        if (error.code === "nothing-left") throw error;
        throw new SurfaceError(line.number,
          `rw takes a fact or rule, optionally applied with \`at terms\` and \`with facts\`, ` +
          `and \`at hypothesis\` after it names the hypothesis to rewrite; ` +
          `\`rw ${reference}${rewrite[3] ? ` at ${rewrite[3]}` : ""}\` rewrites with ${ruleName} applied to ` +
          `${reference.slice(ruleName.length).trim().replace(/^with\s+/u, "")}, which failed: ${error.message}`);
      }
    } else if (localRule) candidates = [localRule.proof];
    else {
      try {
        candidates = resolveRules(kernel, [reference], line.number, scope);
      } catch (error) {
        // A variable or fact where a rule is expected is often an entry
        // of a list whose own at or with list the commas split.
        if (error instanceof SurfaceError && error.code === "unknown-rule" &&
            (variables.has(reference) || current.locals.has(reference))) {
          throw new SurfaceError(line.number, `${error.message.replace(/; did you mean .*$/u, "")}; ` +
            `${reference} is a ${variables.has(reference) ? "variable" : "local fact"}, not a rule; ` +
            `in a rw list, an entry applied with its own at or with list is parenthesized, rw [(thm at a with h), thm2]`);
        }
        throw error;
      }
    }
    rewritten = undefined;
    let lastError: unknown;
    // A rule that matches nothing outside the binders is tried under
    // them, as `rw under` does, when the written form is plain `rw`.
    const attempt = <T>(plainRun: (underBinders: boolean) => T): T => {
      const run = (underBinders: boolean): T => asUserRewrite(() => withCarrierMembership(
        (wanted, context, facts) => proveCarrierMembership(kernel, scope, line.number, wanted, context, facts),
        () => plainRun(underBinders)));
      try {
        return run(rewrite[4]);
      } catch (error) {
        if (!(error instanceof RewriteMismatch)) throw error;
        if (!rewrite[4]) { try { return run(true); } catch { /* below */ } }
        // Last, n + 1 meets succ(n): a rule stated with either rewrites
        // a target written with the other.
        try { return withSuccessorAlignment(() => run(rewrite[4])); } catch { throw error; }
      }
    };
    for (const candidate of candidates) {
      try {
        if (location) {
          const before = current.locals.get(location)!;
          const transformed = attempt(underBinders => rewriteFact(kernel, before.proof, candidate, current.assumptions,
            [...current.locals.values()].filter(item => item !== before).map(item => item.proof), reverse, underBinders, undefined, visibility));
          current.locals.set(location, transformed);
          rewritten = { goal: current.goal, lift: proof => proof };
        } else {
          const previous = rewritten;
          const step = attempt(underBinders => rewriteGoal(kernel, previous?.goal ?? current.goal, candidate, current.assumptions,
            [...current.locals.values()].map(item => item.proof), reverse, underBinders, undefined, visibility));
          rewritten = previous ? { goal: step.goal, lift: proof => previous.lift(step.lift(proof)) } : step;
        }
        if (!everyCandidate) break;
      } catch (error) {
        lastError = error;
        if (everyCandidate) { rewritten = undefined; break; }
      }
    }
    // A rule and a target that differ only in closed arithmetic on
    // literals, `headOne(1, …)` against `headOne(0 + 1, …)`, meet once
    // the literal terms of each are folded to their numerals.
    if (!rewritten && lastError instanceof RewriteMismatch && !everyCandidate && candidates.length === 1) {
      const foldedRule = foldLiteralArithmetic(kernel, candidates[0]!, current.assumptions);
      if (location) {
        const before = current.locals.get(location)!;
        const foldedFact = foldLiteralArithmetic(kernel, before.proof, current.assumptions);
        for (const [rule, fact] of [[foldedRule.proof, before], [candidates[0]!, foldedFact], [foldedRule.proof, foldedFact]] as const) {
          if (rule === candidates[0] && fact === before) continue;
          try {
            const transformed = attempt(underBinders => rewriteFact(kernel, fact.proof, rule, current.assumptions,
              [...current.locals.values()].filter(item => item !== before).map(item => item.proof), reverse, underBinders, undefined, visibility));
            current.locals.set(location, transformed);
            rewritten = { goal: current.goal, lift: proof => proof };
            break;
          } catch { /* the next form */ }
        }
      } else {
        const foldedGoal = foldGoalLiterals(kernel, current.goal, current.assumptions);
        for (const [rule, target] of [[foldedRule.proof, undefined], [candidates[0]!, foldedGoal], [foldedRule.proof, foldedGoal]] as const) {
          if (rule === candidates[0] && !target) continue;
          try {
            const step = attempt(underBinders => rewriteGoal(kernel, target?.goal ?? current.goal, rule, current.assumptions,
              [...current.locals.values()].map(item => item.proof), reverse, underBinders, undefined, visibility));
            rewritten = target ? { goal: step.goal, lift: proof => target.lift(step.lift(proof)) } : step;
            break;
          } catch { /* the next form */ }
        }
      }
    }
    // A rule and a target that differ only through the fields of
    // structures, `complexAdd(…)` against `Ring.add(complexRing)(…)`,
    // meet once both are read through those fields.
    if (!rewritten && lastError instanceof RewriteMismatch && !everyCandidate && candidates.length === 1) {
      const rulesFor = fieldReadingRules(kernel);
      const ruleFormula = rulesFor ? kernel.checkProof(candidates[0]!, current.assumptions) : undefined;
      const target = location ? current.locals.get(location)!.formula : current.goal;
      if (rulesFor && ruleFormula && rulesFor([ruleFormula, target]).length) {
        const readRule = readFieldsInRule(kernel, { formula: ruleFormula, proof: candidates[0]! }, current.assumptions, rulesFor);
        const others = (before?: LocalProof) =>
          [...current.locals.values()].filter(item => item !== before).map(item => item.proof);
        try {
          if (location) {
            const before = current.locals.get(location)!;
            const readFact = readFieldsInFact(kernel, before, current.assumptions, rulesFor);
            const transformed = attempt(underBinders => rewriteFact(kernel, readFact.proof, readRule.proof, current.assumptions,
              others(before), reverse, underBinders, undefined, visibility));
            current.locals.set(location, transformed);
            rewritten = { goal: current.goal, lift: proof => proof };
          } else {
            const readGoal = readFieldsInGoal(kernel, current.goal, current.assumptions, rulesFor);
            const step = attempt(underBinders => rewriteGoal(kernel, readGoal?.goal ?? current.goal, readRule.proof,
              current.assumptions, others(), reverse, underBinders, undefined, visibility));
            rewritten = readGoal ? { goal: step.goal, lift: proof => readGoal.lift(step.lift(proof)) } : step;
          }
        } catch { /* the error below reports the rule as written */ }
      }
    }
    // A closed numeral equation, `1 + 1 = 2`, that has nothing to
    // rewrite leaves its target as it is: an instantiated statement
    // already holds the numeral the equation computes.
    if (!rewritten && lastError instanceof RewriteMismatch && closedLiteralEquation(lastError.rule)) {
      rewritten = { goal: current.goal, lift: proof => proof };
    }
    if (!rewritten) {
      // The rule and its target are shown as the goal panel shows them,
      // with the notation the hypotheses in scope supply.
      if (lastError instanceof RewriteMismatch) {
        const facts = [...current.assumptions, ...[...current.locals.values()].map(item => item.formula)];
        const options = goalDisplayOptions(kernel, scope, facts, [current.goal, lastError.target]);
        const where = location
          ? `${location} : ${formatFormula(lastError.target, options)}`
          : `the goal ${formatFormula(lastError.target, options)}`;
        // A rule whose side occurs but whose premise is not established
        // names the premise; a rule whose other side occurs names the
        // orientation that would match.
        if (lastError.unrelieved) {
          throw new SurfaceError(line.number,
            `rewrite rule ${reference} (${formatFormula(lastError.rule, options)}) matches ${where}, ` +
            `but its premise ${formatFormula(lastError.unrelieved, options)} is not established; prove it first or supply it with \`with\``);
        }
        let orientation = "";
        if (candidates.length === 1) {
          try {
            const rule = candidates[0]!;
            if (location) {
              const before = current.locals.get(location)!;
              attempt(underBinders => rewriteFact(kernel, before.proof, rule, current.assumptions,
                [...current.locals.values()].filter(item => item !== before).map(item => item.proof), !reverse, underBinders, undefined, visibility));
            } else {
              attempt(underBinders => rewriteGoal(kernel, current.goal, rule, current.assumptions,
                [...current.locals.values()].map(item => item.proof), !reverse, underBinders, undefined, visibility));
            }
            orientation = `; the other orientation, rw ${reverse ? "" : "← "}${reference}${location ? ` at ${location}` : ""}, matches`;
          } catch { /* neither orientation matches */ }
        }
        throw new SurfaceError(line.number,
          `rewrite rule ${reference} (${formatFormula(lastError.rule, options)}) does not match ${where}${orientation}`);
      }
      throw new SurfaceError(line.number, lastError instanceof Error ? lastError.message : "rewrite rule did not match");
    }
  }
  if (rewrite[3] || !rewritten) return;
  // A goal the rewrite makes reflexive is closed when the rewrite ends
  // its branch: the script ends, the next step is dedented, or it begins
  // a sibling bullet. A step that follows in the same branch, `rfl` or
  // a further step of the proof, still finds the goal as written.
  const next = lines[lineIndex + 1];
  const endsBranch = !next || next.indent < line.indent || (next.bullet === true && next.indent <= line.indent);
  if (endsBranch && rewritten.goal.tag === "eq" && termEquals(rewritten.goal.left, rewritten.goal.right)) {
    close(line, rewritten.lift(refl(rewritten.goal.left)));
    return;
  }
  // An equivalence between identical sides is reflexive as an equality is.
  if (endsBranch && rewritten.goal.tag === "iff" && formulaEquals(rewritten.goal.left, rewritten.goal.right)) {
    const side = rewritten.goal.left;
    close(line, rewritten.lift(iffIntro(impIntro(side, assume(side)), impIntro(side, assume(side)))));
    return;
  }
  replaceWith(line, [{ goal: rewritten.goal }], ([proof]) => rewritten!.lift(proof!));
}
