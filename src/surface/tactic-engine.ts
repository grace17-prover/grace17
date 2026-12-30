// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { closingBracket, requiresClause } from "./declaration-syntax.ts";
import { afterHead, bracketed, isIdentifier, leadingIdentifier, simpRules, splitAtFirstWord, splitAtToken, splitAtWord, tacticStep } from "./tactic-syntax.ts";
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
import { RewriteInstancesError, SurfaceError } from "./errors.ts";
import type { SurfaceScope } from "./types.ts";
import { arithmeticCancellation, surfaceEnvironments, surfaceState } from "./state.ts";
import { SIMPLE_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import type { Binder, SourceLine } from "./syntax.ts";
import { proofWitnesses } from "./measured.ts";
import { expandUserTactic, formulaMentionsFunction, goalOperationGraphs } from "./structures.ts";
import { registeredArithmeticFacts, registrationTables } from "./registrations.ts";
import { lambdaPointwiseGoal } from "./definitions.ts";
import { admitSorry, finiteInductionCases, finiteInductionShape, parseDestructurePattern, shortName, splitPatternItems, splitTacticLine } from "./theorems.ts";
import type { DestructurePattern, DestructureSplit, DestructuredState, LocalProof, TacticGoal, TacticScriptResult, TacticScriptSeed } from "./theorems.ts";
import { absorbBottom, atomOpeningRule, bridgeDefinition, decideTruthValues, definitionEquations, fieldReadingRules, formulaHasBinder, goalDisplayOptions, isTruth, openedGuardFacts, parseSimpSettings, polynomialArgumentIndices, proveCarrierMembership, readFieldsInFact, readFieldsInGoal, readFieldsInRule, resolveLocalProof, routineGuardPredicate, setBuilderUnfoldHint, truth, truthProof, unfoldFormula, unfoldGoal, unfoldNamedPredicates, unfoldPredicateFact, unfoldPredicateGoal, unfoldThroughout, withNegationEquivalences } from "./tactic-support.ts";
import { applySuggestions, closedLiteralEquation, describeSuggestion, exactSuggestions, foldGoalLiterals, foldLiteralArithmetic, naturalTransport, parseProofExpression, quotientAtomNote, resolveProof, rewriteSuggestions } from "./proof-expressions.ts";
import { arithDisequalitySplit, arithmeticTypingFacts, openedMembershipFacts, orderTypingFacts, predicatesInPlay, replaceFormulaSubterm, replaceSubterm, setBuilderNames, tautologyOpening } from "./cases.ts";
import { closeByClearingDenominators, closeByRingCombination, defaultRingOptions, linearCombinationPieces, normalizeCommutativeRing, numeralInverseCombination, numeralNonzeroProver, prepareCommutativeRing, preparedRingRules, proveNumeralMembership, proveRingConstantMembership } from "./ring.ts";
import type { RingOptions, SemiringMonomial, SemiringNormalForm } from "./ring.ts";
import { cachedComputation, closedNaturalOrder, computationCertificates, naturalLinearArithmeticPresentation, normalizeNaturalSemiring, realComparisonSides, unplacedAtomsClause } from "./natural-arithmetic.ts";
import { defaultGroundRules, defaultSettleRules, defaultSimpRules, notationTypeLabel, qualifyDeclaration, resolveExisting, resolveOptional, resolveRules, scopeVisibility, visibleDeclaration, visibleInfixNotationGroups, visibleInstanceNames } from "./resolution.ts";
import { binderAssumptions, existentialWitness, freshSurfaceVariable, parseBinderGroups, predicateSoftGuardCount, resolveBinderTypes } from "./binders.ts";
import { applicationRule, findTopLevel, findTopLevelWord, formulaLike, lastTopLevelWord, outerParenthesized, parseFormula } from "./formula-parser.ts";
import { constructorClash, ringNumeral, selfMatchingEquation, typedNumeral } from "./sorts.ts";
import { provePositivity, splitConditional } from "./positivity.ts";
import { NATURAL_ADDITION, parseTerm, splitTopLevel, successorTrivial } from "./term-parser.ts";

export function elaborateTacticTheorem(
  kernel: Kernel,
  name: string,
  binders: readonly Binder[],
  requirements: readonly Formula[],
  requirementNames: readonly (string | undefined)[],
  goal: Formula,
  inputLines: readonly SourceLine[],
  outerScope: SurfaceScope,
  seed?: TacticScriptSeed,
  narrative: readonly ProofNarrativeEntry[] = [],
  scopeEntries: readonly TacticScopeEntry[] = [],
): TacticScriptResult | void {
  // The script is copied so that the combinators can splice the steps
  // they run: t <;> u, all_goals t, and try t.
  const lines: SourceLine[] = [...inputLines];
  const captureTrace = surfaceEnvironments.get(kernel)?.captureTacticTraces ?? true;
  const assumptions = seed ? [...seed.assumptions] : [...binderAssumptions(binders), ...requirements];
  const namedRequirements = requirementNames.filter((item): item is string => item !== undefined);
  if (new Set(namedRequirements).size !== namedRequirements.length) {
    throw new SurfaceError(lines[0]!.number, "requirement names must be distinct");
  }
  let variables = new Set(seed ? seed.variables : binders.map(item => item.name));
  let rootProof: Proof | undefined;
  const pending: TacticGoal[] = [{
    variables,
    goal,
    assumptions,
    locals: seed ? new Map(seed.locals) :
      new Map(requirements.map((formula, index) => [requirementNames[index] ?? `requirement${index + 1}`, { formula, proof: assume(formula) }])),
    close: proof => { rootProof = proof; },
  }];
  let resolutionLine = outerScope.line;
  const scope: SurfaceScope = {
    ...outerScope,
    get line() { return resolutionLine; },
    localFormulas: () => {
      const current = pending[0];
      return current
        ? [...current.assumptions, ...[...current.locals.values()].map(item => item.formula), ...(outerScope.notationFacts ?? [])]
        : [];
    },
    goal: () => pending[0]?.goal,
  };
  const visibility = scopeVisibility(kernel, scope);
  const snapshot = (): TacticStateSnapshot => !captureTrace ? { goals: [] } : ({
    goals: pending.map(item => ({
      goal: item.goal,
      assumptions: [...item.assumptions],
      locals: [...item.locals].map(([localName, local]) => ({ name: localName, formula: local.formula })),
    })),
  });
  const initial = snapshot();
  const traceSteps: TacticTraceStep[] = [];
  const localProofFrames: {
    readonly indent: number;
    readonly name: string;
    readonly continuation: TacticGoal;
  }[] = [];
  let calculation: { readonly indent: number } | undefined;
  // Bullet branches. A step written in a branch whose goal is already
  // closed, and that does not apply to the goal it reaches instead, is
  // reported with the line that closed the branch. A branch is closed once
  // the goals pending when its bullet was read, less its own, are all that
  // remain.
  const branchFrames: { readonly indent: number; readonly remaining: number; readonly opened: SourceLine; closedAt?: SourceLine }[] = [];
  // Local facts a step removed from the context (`rcases` takes its source
  // apart, `clear` drops it), so that a later use of the name is told why
  // it is missing rather than offered an import.
  const removedLocals = new Map<string, { readonly line: SourceLine; readonly how: string }>();
  // Strict focusing: a bullet's goal, with every subgoal it creates, must be
  // proved before the branch ends, and a closed branch takes no further steps.
  const unfinishedBranch = (frame: { readonly remaining: number; readonly opened: SourceLine }, at: number): SurfaceError =>
    new SurfaceError(at,
      `the branch opened at line ${frame.opened.number} (${frame.opened.text}) ends with ` +
      `${pending.length - frame.remaining} ${pending.length - frame.remaining === 1 ? "goal" : "goals"} unproved; ` +
      `next is ${formatFormula(pending[0]!.goal)}; prove it inside the branch, indented beneath the bullet`,
      captureTrace ? { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } : undefined);

  interface CalculationRelation {
    readonly key: string;
    readonly left: Term;
    readonly right: Term;
    readonly rebuild: (left: Term, right: Term) => Formula;
  }
  const calculationRelation = (formula: Formula): CalculationRelation | undefined => {
    if (formula.tag === "eq") return {
      key: "=", left: formula.left, right: formula.right, rebuild: eq,
    };
    if (formula.tag !== "pred") return undefined;
    if (formula.args.length === 2) return {
      key: `predicate:${formula.pred}`,
      left: formula.args[0]!, right: formula.args[1]!,
      rebuild: (left, right) => pred(formula.pred, left, right),
    };
    if (formula.args.length === 3 && formula.pred.endsWith("relates")) {
      const relation = formula.args[0]!;
      return {
        key: `relation:${termCanonical(relation)}`,
        left: formula.args[1]!, right: formula.args[2]!,
        rebuild: (left, right) => pred(formula.pred, relation, left, right),
      };
    }
    return undefined;
  };
  const parseCalculationFormula = (text: string, endpoint: Term, line: number): Formula => {
    const carried = /^_\s*(=|<|≤)\s*(.+)$/u.exec(text);
    if (!carried) return parseFormula(text, kernel, variables, line, scope);
    // The endpoint is written into the step as printed for reading back,
    // which lets the right side take its notation from it; an endpoint whose
    // text still reads as a different term is put in place of a hole.
    const printed = parseFormula(`${formatTerm(endpoint, { reparse: true })} ${carried[1]} ${carried[2]}`, kernel, variables, line, scope);
    const relation = calculationRelation(printed);
    if (relation && termEquals(relation.left, endpoint)) return printed;
    let hole = "_endpoint";
    while (variables.has(hole) || freeTermVariables(endpoint).has(hole)) hole += "_";
    const parsed = parseFormula(`${hole} ${carried[1]} ${carried[2]}`, kernel, new Set([...variables, hole]), line, scope);
    return substituteFormula(parsed, hole, endpoint);
  };
  const relationKind = (relation: CalculationRelation): "eq" | "less" | "lessEqual" | undefined => {
    if (relation.key === "=") return "eq";
    if (relation.key.endsWith("LessEqual") || relation.key.includes("realLe")) return "lessEqual";
    if (relation.key.endsWith("Less") || relation.key.includes("rationalLess") || relation.key.includes("realLess")) return "less";
    return undefined;
  };
  const calculationTransitivity = (
    line: number,
    first: CalculationRelation,
    second: CalculationRelation,
    result: CalculationRelation,
    firstProof: Proof,
    secondProof: Proof,
    assumptions: readonly Formula[],
    facts: readonly Proof[],
  ): Proof => {
    if (first.key === "=" && second.key === "=" && result.key === "=") return calc(firstProof, secondProof);
    // Equality steps transport either endpoint of any registered relation,
    // so calculations such as `x ≤ y < z = w` stay mathematical without
    // requiring a separate transitivity theorem for every equality placement.
    if (first.key === "=" && second.key === result.key) {
      let variable = "__calc";
      const forbidden = new Set([
        ...freeTermVariables(first.left), ...freeTermVariables(first.right),
        ...freeTermVariables(second.right),
      ]);
      while (forbidden.has(variable)) variable += "_";
      return eqElim(firstProof, variable, second.rebuild(v(variable), second.right), secondProof, true);
    }
    if (second.key === "=" && first.key === result.key) {
      let variable = "__calc";
      const forbidden = new Set([
        ...freeTermVariables(first.left), ...freeTermVariables(second.left),
        ...freeTermVariables(second.right),
      ]);
      while (forbidden.has(variable)) variable += "_";
      return eqElim(secondProof, variable, first.rebuild(first.left, v(variable)), firstProof);
    }
    const firstKind = relationKind(first);
    const secondKind = relationKind(second);
    const resultKind = relationKind(result);
    let theoremName: string | undefined;
    if (first.key === second.key && second.key === result.key && firstKind === "less") {
      if (first.key.includes("rationalLess")) theoremName = "Grace.Cumulus.Rat.OrderedOperations.rationalLess.transitive";
      else if (first.key.includes("realLess")) theoremName = "Grace.Cumulus.Real.Core.realLess.transitive";
      else if (first.key.endsWith("Less")) theoremName = "Grace.Cumulus.Nat.Order.Less.transitive";
    } else if (first.key === second.key && second.key === result.key && firstKind === "lessEqual") {
      theoremName = first.key.includes("realLe")
        ? "Grace.Cumulus.Real.Ring.realLe.transitive"
        : "Grace.Core.Nat.Order.LessEqual.transitive";
    } else if (first.key.includes("realLe") && second.key.includes("realLess") && result.key.includes("realLess")) {
      theoremName = "Grace.Cumulus.Real.Ring.realLe.transitive_less";
    } else if (first.key.includes("realLess") && second.key.includes("realLe") && result.key.includes("realLess")) {
      theoremName = "Grace.Cumulus.Real.Ring.realLess.transitive_le";
    } else if (first.key.endsWith("Less") && second.key.endsWith("LessEqual") && result.key.endsWith("Less")) {
      theoremName = "Grace.Cumulus.Nat.Order.Less.transitive_LessEqual";
    } else if (first.key.endsWith("LessEqual") && second.key.endsWith("Less") && result.key.endsWith("Less")) {
      theoremName = "Grace.Cumulus.Nat.Order.LessEqual.transitive_Less";
    }
    if (!theoremName || !firstKind || !secondKind || !resultKind) {
      throw new SurfaceError(line,
        `calc has no checked composition rule for ${firstKind ?? first.key}, ${secondKind ?? second.key} ⟹ ${resultKind ?? result.key}`);
    }
    let proof = at(resolveProof(kernel, theoremName, line, scope), first.left, first.right, second.right);
    const refinements = prepareRefinementProver(kernel, assumptions, facts, visibility);
    let usedFirst = false;
    let usedSecond = false;
    while (true) {
      const formula = kernel.checkProof(proof, assumptions);
      if (formula.tag !== "imp") break;
      if (!usedFirst && formulaEquals(formula.left, first.rebuild(first.left, first.right))) {
        proof = impElim(proof, firstProof); usedFirst = true; continue;
      }
      if (!usedSecond && formulaEquals(formula.left, second.rebuild(second.left, second.right))) {
        proof = impElim(proof, secondProof); usedSecond = true; continue;
      }
      if (formula.left.tag === "pred" && formula.left.args.length === 1) {
        const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
        if (evidence) { proof = impElim(proof, evidence); continue; }
      }
      throw new SurfaceError(line, `calc could not establish transitivity premise ${formatFormula(formula.left)}`);
    }
    return proof;
  };

  // A cited proof whose statement, read on its own, says nothing once
  // n + 1 is succ(n): add.right_one, or an instance of it.
  const citesSuccessorLaw = (text: string): boolean => {
    const current = pending[0];
    if (!current) return false;
    try {
      const proof = parseProofExpression(kernel, text.replace(/\s+with\s+\*\s*$/u, ""), current, variables, 0, scope);
      return successorTrivial(kernel.checkProof(proof, current.assumptions), true);
    } catch { return false; }
  };
  const focused = (line: SourceLine): TacticGoal => {
    const current = pending[0];
    if (!current) throw new SurfaceError(line.number, "no goals remain");
    return current;
  };
  const close = (line: SourceLine, given: Proof): void => {
    const current = focused(line);
    let proof = given;
    let actual: Formula;
    try { actual = kernel.checkProof(proof, current.assumptions); }
    catch (error) { throw new SurfaceError(line.number, error instanceof Error ? error.message : String(error)); }
    if (!formulaEquals(actual, current.goal)) {
      const bridged = bridgeDefinition(kernel, scope, line.number, proof, actual, current.goal, current.assumptions, current.locals);
      if (!bridged) {
        const difference = firstDifference(actual, current.goal);
        const shown = (item: Term | Formula): string => item.tag === "var" || item.tag === "app" || item.tag === "nat"
          ? formatTerm(item as Term) : formatFormula(item as Formula);
        const where = difference ? `; they first differ at ${shown(difference.left)}, where the goal has ${shown(difference.right)}` : "";
        throw new SurfaceError(line.number, `proof establishes ${formatFormula(actual)}, but the goal is ${formatFormula(current.goal)}${where}`);
      }
      proof = bridged;
    }
    pending.shift();
    current.close(proof);
  };
  const replaceWith = (
    line: SourceLine,
    specifications: readonly { goal: Formula; assumptions?: readonly Formula[]; locals?: Map<string, LocalProof> }[],
    combine: (proofs: readonly Proof[]) => Proof,
  ): void => {
    const current = focused(line);
    pending.shift();
    const proofs: (Proof | undefined)[] = specifications.map(() => undefined);
    let remaining = proofs.length;
    const children = specifications.map((specification, index): TacticGoal => ({
      variables: new Set(variables),
      goal: specification.goal,
      assumptions: specification.assumptions ?? current.assumptions,
      locals: specification.locals ?? new Map(current.locals),
      close: proof => {
        proofs[index] = proof;
        remaining -= 1;
        if (remaining === 0) current.close(combine(proofs as Proof[]));
      },
    }));
    pending.unshift(...children);
  };

  /**
   * The proof state a pattern leaves after taking a proved formula apart:
   * the goal and facts with every `rfl` equation substituted, and the
   * wrapper that rebuilds the proof of the original goal from a proof of
   * the new one. Shared by `obtain`, `rcases`, and the alternatives of a
   * disjunction pattern.
   */
  const destructureState = (
    line: SourceLine,
    current: Pick<TacticGoal, "goal" | "assumptions" | "locals">,
    pattern: DestructurePattern,
    sourceFormula: Formula,
    sourceProof: Proof,
    replaceableName?: string,
    shadowLocals = false,
  ): DestructuredState => {
    let assumptions = [...current.assumptions];
    const locals = new Map(current.locals);
    let goal = current.goal;
    if (replaceableName) locals.delete(replaceableName);
    let wrap = (proof: Proof): Proof => proof;
    const splits: DestructureSplit[] = [];

    const match = (activePattern: DestructurePattern, formula: Formula, proof: Proof): void => {
      if (activePattern.tag === "substitute") {
        if (formula.tag !== "eq") {
          throw new SurfaceError(line.number, `rfl pattern needs an equality, not ${formatFormula(formula)}`);
        }
        // A reflexive equation has nothing to substitute.
        if (termEquals(formula.left, formula.right)) return;
        const leftVariable = formula.left.tag === "var" && !freeTermVariables(formula.right).has(formula.left.name);
        const rightVariable = formula.right.tag === "var" && !freeTermVariables(formula.left).has(formula.right.name);
        if (!leftVariable && !rightVariable) {
          const options = goalDisplayOptions(kernel, scope, [...locals.values()].map(item => item.formula), [goal, formula]);
          throw new SurfaceError(line.number,
            `rfl needs a variable to substitute, and neither side of ${formatFormula(formula, options)} is one; ` +
            `name the equation instead and rewrite with it`);
        }
        const reverse = !leftVariable && rightVariable;
        const eliminated = (leftVariable ? formula.left : formula.right) as Extract<Term, { tag: "var" }>;
        // The substitution waits until the whole pattern is bound, so that
        // it reaches the facts bound after it as well as before it.
        substitutions.push({ proof, reverse, eliminated });
        return;
      }
      if (activePattern.tag === "alternatives") {
        // The disjunction is bound under a hidden name and split once the
        // rest of the pattern has been taken apart.
        const forbidden = new Set([...variables, ...locals.keys()]);
        const name = freshSurfaceVariable("alternatives", forbidden);
        locals.set(name, { formula, proof });
        splits.push({ name, patterns: activePattern.items });
        return;
      }
      if (activePattern.tag === "bind") {
        if (activePattern.name === "_") return;
        if (variables.has(activePattern.name) || (!shadowLocals && locals.has(activePattern.name))) {
          throw new SurfaceError(line.number, `${activePattern.name} is already in scope`);
        }
        locals.set(activePattern.name, { formula, proof });
        return;
      }
      if (formula.tag === "pred") {
        try {
          const opening = atomOpeningRule(kernel, scope, line.number, formula);
          if (!opening) throw new Error("no opening rule");
          let unfolded = unfoldFormula(kernel, opening.rule, { formula, proof }, assumptions, line.number);
          const generatedGuards = opening.guards;
          for (let index = 0; index < generatedGuards && unfolded.formula.tag === "and"; index += 1) {
            unfolded = { formula: unfolded.formula.right, proof: andElimRight(unfolded.proof) };
          }
          if (unfolded.formula.tag === "exists" || unfolded.formula.tag === "and" || unfolded.formula.tag === "pred") {
            match(activePattern, unfolded.formula, unfolded.proof);
            return;
          }
        } catch {
          // The structural diagnostic below is clearer when the
          // predicate is primitive or does not expose a matching shape.
        }
      }
      const [first, ...tail] = activePattern.items;
      if (!first || tail.length === 0) throw new SurfaceError(line.number, "incomplete destructuring pattern");
      const remainder: DestructurePattern = tail.length === 1 ? tail[0]! : { tag: "tuple", items: tail };
      if (formula.tag === "exists") {
        if (first.tag !== "bind") {
          throw new SurfaceError(line.number, "an existential witness needs a name or _");
        }
        const forbidden = new Set([...variables, ...locals.keys()]);
        assumptions.forEach(item => freeFormulaVariables(item).forEach(name => forbidden.add(name)));
        const witness = first.name === "_" ? freshSurfaceVariable("witness", forbidden) : first.name;
        if (forbidden.has(witness)) throw new SurfaceError(line.number, `witness ${witness} is already in scope`);
        variables.add(witness);
        const instance = substituteFormula(formula.body, formula.variable, v(witness));
        const previousWrap = wrap;
        wrap = body => previousWrap(existsElim(proof, witness, body));
        assumptions = [...assumptions, instance];
        match(remainder, instance, assume(instance));
        return;
      }
      if (formula.tag === "and") {
        match(first, formula.left, andElimLeft(proof));
        match(remainder, formula.right, andElimRight(proof));
        return;
      }
      throw new SurfaceError(line.number,
        `pattern has more entries than ${formatFormula(formula)} can provide`);
    };

    const substitutions: { proof: Proof; reverse: boolean; eliminated: Extract<Term, { tag: "var" }> }[] = [];
    match(pattern, sourceFormula, sourceProof);
    for (const { proof, reverse, eliminated } of substitutions) {
      const facts = [...locals.values()].map(item => item.proof);
      if (freeFormulaVariables(goal).has(eliminated.name)) {
        const rewrittenGoal = rewriteGoal(kernel, goal, proof, assumptions, facts, reverse, true, undefined, visibility);
        goal = rewrittenGoal.goal;
        const previousWrap = wrap;
        wrap = body => previousWrap(rewrittenGoal.lift(body));
      }
      for (const [name, local] of [...locals]) {
        if (local.proof === proof) { locals.delete(name); continue; }
        if (!freeFormulaVariables(local.formula).has(eliminated.name)) continue;
        try {
          locals.set(name, rewriteFact(kernel, local.proof, proof, assumptions,
            [...locals.values()].filter(item => item !== local).map(item => item.proof), reverse, true, undefined, visibility));
        } catch {
          // A fact not mentioning the eliminated variable remains valid.
        }
      }
    }
    return { goal, assumptions, locals, wrap, splits };
  };

  const destructureProof = (
    line: SourceLine,
    current: TacticGoal,
    pattern: DestructurePattern,
    sourceFormula: Formula,
    sourceProof: Proof,
    replaceableName?: string,
    shadowLocals = false,
  ): void => {
    const expanded = expandSplits(line,
      destructureState(line, current, pattern, sourceFormula, sourceProof, replaceableName, shadowLocals));
    replaceWith(line, expanded.branches.map(branch => ({ goal: branch.goal, assumptions: branch.assumptions, locals: branch.locals })),
      proofs => expanded.combine(proofs));
  };

  /**
   * The branches a destructured state opens: an alternatives component
   * `same | path` inside a pattern splits its disjunction, each
   * alternative taken apart by its own pattern, which may split again.
   * `combine` rebuilds the proof of the original goal from the branch
   * proofs, in order, by disjunction elimination.
   */
  function expandSplits(
    line: SourceLine,
    state: DestructuredState,
  ): { branches: DestructuredState[]; combine: (proofs: readonly Proof[]) => Proof } {
    const [split, ...rest] = state.splits;
    if (!split) return { branches: [state], combine: ([proof]) => state.wrap(proof!) };
    let local = state.locals.get(split.name)!;
    const locals = new Map(state.locals);
    locals.delete(split.name);
    // A defined predicate splits through its definition.
    if (local.formula.tag === "pred") {
      const unfolded = unfoldPredicateFact(kernel, scope, line.number, local, state.assumptions, ["or"]);
      if (unfolded) local = unfolded;
    }
    const alternatives: Formula[] = [];
    const collectAlternatives = (formula: Formula): void => {
      if (formula.tag === "or") {
        collectAlternatives(formula.left);
        collectAlternatives(formula.right);
      } else alternatives.push(formula);
    };
    if (split.patterns.length === 2 && local.formula.tag === "or") {
      alternatives.push(local.formula.left, local.formula.right);
    } else collectAlternatives(local.formula);
    if (alternatives.length !== split.patterns.length) {
      throw new SurfaceError(line.number,
        `pattern has ${split.patterns.length} alternatives but ${formatFormula(local.formula)} has ${alternatives.length}`);
    }
    const branches: DestructuredState[] = [];
    const combines: ((proofs: readonly Proof[]) => Proof)[] = [];
    const counts: number[] = [];
    alternatives.forEach((alternative, index) => {
      const assumptions = [...state.assumptions, alternative];
      const inner = destructureState(line, { goal: state.goal, assumptions, locals },
        split.patterns[index]!, alternative, assume(alternative), undefined, true);
      const expanded = expandSplits(line, { ...inner, splits: [...rest, ...inner.splits] });
      branches.push(...expanded.branches);
      combines.push(expanded.combine);
      counts.push(expanded.branches.length);
    });
    const combine = (proofs: readonly Proof[]): Proof => {
      let cursor = 0;
      const branchProofs = combines.map((item, index) => {
        const slice = proofs.slice(cursor, cursor + counts[index]!);
        cursor += counts[index]!;
        return item(slice);
      });
      if (split.patterns.length === 2) return state.wrap(orElim(local.proof, branchProofs[0]!, branchProofs[1]!));
      let position = 0;
      const assemble = (formula: Formula, disjunction: Proof): Proof => {
        if (formula.tag !== "or") return branchProofs[position++]!;
        return orElim(disjunction,
          assemble(formula.left, assume(formula.left)),
          assemble(formula.right, assume(formula.right)));
      };
      return state.wrap(assemble(local.formula, local.proof));
    };
    return { branches, combine };
  }

  // Combinator bookkeeping: the goals each spliced step applies to, and the
  // steps that may fail without failing the proof.
  const combinatorTargets = new Map<number, { tactic: string; before?: Set<TacticGoal>; goals?: TacticGoal[] }>();
  const tolerantLines = new Set<SourceLine>();
  let combinatorCount = 0;
  for (let lineIndex = 0; lineIndex < lines.length; lineIndex += 1) {
    {
      const raw = lines[lineIndex]!;
      const inner = (text: string): SourceLine => ({ ...raw, text, bullet: undefined, indent: raw.bullet ? raw.indent + 2 : raw.indent });
      const directive = /^__(each|all|focus) (\d+)(?: (\d+))?$/u.exec(raw.text);
      if (directive) {
        const record = combinatorTargets.get(Number(directive[2]))!;
        if (directive[1] === "focus") {
          const target = record.goals![Number(directive[3])]!;
          const index = pending.indexOf(target);
          // A goal an earlier step closed has nothing left to apply to.
          if (index < 0) { lines.splice(lineIndex + 1, 1); continue; }
          pending.splice(index, 1);
          pending.unshift(target);
          continue;
        }
        record.goals = directive[1] === "all" ? [...pending] : pending.filter(goal => !record.before!.has(goal));
        lines.splice(lineIndex + 1, 0, ...record.goals.flatMap((_, index) =>
          [inner(`__focus ${directive[2]} ${index}`), inner(record.tactic)]));
        continue;
      }
      // simp [f] for f defined by well-founded recursion: its equation
      // f(x, y) = … f(…) … matches its own right side, so simp would unfold
      // it without end. Each call present unfolds once, as unfold f does,
      // and simp then works with the other rules.
      const simpCallRest = afterHead(raw.text, "simp");
      const simpCallEnd = simpCallRest?.startsWith("[") ? closingBracket(simpCallRest, 0) : -1;
      const simpCallTail = simpCallEnd > 0 ? simpCallRest!.slice(simpCallEnd + 1).trim() : undefined;
      const simpCallTarget = simpCallTail && /^at\s+\S+$/u.test(simpCallTail) ? simpCallTail.slice(2).trim() : undefined;
      const simpCall = simpCallTail !== undefined && (!simpCallTail || simpCallTarget)
        ? [raw.text, simpCallRest!.slice(1, simpCallEnd), simpCallTarget ? ` at ${simpCallTarget}` : undefined, simpCallTarget] : null;
      if (simpCall && pending[0]) {
        const names = splitTopLevel(simpCall[1]!, ",").map(item => item.trim()).filter(Boolean);
        const target = simpCall[3] ? pending[0].locals.get(simpCall[3])?.formula : pending[0].goal;
        const unfolding = target ? names.filter(name => {
          const resolved = resolveOptional(surfaceSymbol(name), scope, candidate => kernel.definitions.has(candidate));
          return resolved !== undefined && selfMatchingEquation(kernel, scope, resolved) &&
            formulaMentionsFunction(target, resolved);
        }) : [];
        if (unfolding.length) {
          const at = simpCall[2] ?? "";
          const rest = names.filter(name => !unfolding.includes(name));
          lines[lineIndex] = { ...raw, text: `unfold ${unfolding[0]}${at}` };
          lines.splice(lineIndex + 1, 0, ...unfolding.slice(1).map(name => inner(`unfold ${name}${at}`)),
            inner(rest.length ? `simp [${rest.join(", ")}]${at}` : `simp${at}`));
        }
      }
      // t <;> u: run t, then u on each goal t leaves.
      const chained = findTopLevel(raw.text, "<;>");
      if (chained > 0) {
        const id = combinatorCount++;
        combinatorTargets.set(id, { tactic: raw.text.slice(chained + 3).trim(), before: new Set(pending.slice(1)) });
        lines[lineIndex] = { ...raw, text: raw.text.slice(0, chained).trim() };
        lines.splice(lineIndex + 1, 0, inner(`__each ${id}`));
      }
      // all_goals t: t on every goal pending.
      const everyStep = tacticStep(lines[lineIndex]!.text);
      const every = everyStep.head === "all_goals" && everyStep.rest ? [lines[lineIndex]!.text, everyStep.rest] : null;
      if (every) {
        const id = combinatorCount++;
        combinatorTargets.set(id, { tactic: every[1]! });
        lines[lineIndex] = { ...lines[lineIndex]!, text: `__all ${id}` };
        lineIndex -= 1;
        continue;
      }
      // try t: t, or nothing when t fails.
      const attemptStep = tacticStep(lines[lineIndex]!.text);
      const attempt = attemptStep.head === "try" && attemptStep.rest ? [lines[lineIndex]!.text, attemptStep.rest] : null;
      if (attempt) {
        lines[lineIndex] = { ...lines[lineIndex]!, text: attempt[1]! };
        tolerantLines.add(lines[lineIndex]!);
      }
    }
    const line = lines[lineIndex]!;
    resolutionLine = line.number;
    const tacticProfileStart = globalThis.performance?.now();
    if (calculation && line.indent <= calculation.indent) {
      throw new SurfaceError(line.number,
        `calc chain is incomplete; next is ${formatFormula(pending[0]!.goal)}`,
        captureTrace ? { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } : undefined);
    }
    while (localProofFrames.length && line.indent <= localProofFrames.at(-1)!.indent) {
      const frame = localProofFrames.at(-1)!;
      if (pending[0] !== frame.continuation) {
        throw new SurfaceError(line.number,
          `local proof ${frame.name} is incomplete; next is ${formatFormula(pending[0]!.goal)}`,
          captureTrace ? { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } : undefined);
      }
      localProofFrames.pop();
    }
    const completedFrame = localProofFrames.at(-1);
    if (completedFrame && pending[0] === completedFrame.continuation) {
      throw new SurfaceError(line.number, `dedent after completing local proof ${completedFrame.name}`,
        captureTrace ? { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } : undefined);
    }
    while (branchFrames.length && (line.indent < branchFrames.at(-1)!.indent ||
      (line.bullet === true && line.indent <= branchFrames.at(-1)!.indent))) {
      const frame = branchFrames.pop()!;
      if (pending.length > frame.remaining) throw unfinishedBranch(frame, line.number);
    }
    const closedBranch = line.bullet !== true && branchFrames.at(-1)?.indent === line.indent
      ? branchFrames.at(-1)!.closedAt : undefined;
    if (closedBranch) {
      const nextGoal = pending.length ? `; the next goal, ${formatFormula(pending[0]!.goal)}, belongs to a sibling bullet: ` +
        `start this step with \". \" one level out` : "";
      throw new SurfaceError(line.number,
        `no goals remain in this case; line ${closedBranch.number} (${closedBranch.text}) closed it${nextGoal}`,
        captureTrace ? { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } : undefined);
    }
    if (line.bullet === true) branchFrames.push({ indent: line.indent, remaining: pending.length - 1, opened: line });
    const before = snapshot();
    let stepInfo: TacticTraceStep["info"];
    // try t with no goal left does nothing.
    if (tolerantLines.has(line) && !pending.length) continue;
    let stepFailed = false;
    const tolerated = tolerantLines.has(line) && pending.length ? {
      pending: [...pending], top: pending[0]!, locals: new Map(pending[0]!.locals), variables: new Set(pending[0]!.variables),
    } : undefined;
    try {
    let command = expandUserTactic(kernel, line.text, scope, line.number);
    // Explicit bounds are required; omission never enables recursive relief.
    const configured = ["simpa", "simp"].find(name => afterHead(command, name)?.startsWith("(") && /\s/u.test(command[name.length] ?? ""));
    const configRest = configured ? afterHead(command, configured)! : "";
    const configEnd = configured ? closingBracket(configRest, 0) : -1;
    const simpConfig = configured && configEnd > 0 && !configRest.slice(1, configEnd).includes("(")
      ? [command, configured, configRest.slice(1, configEnd), configRest.slice(configEnd + 1)] : null;
    const simpSettings = simpConfig ? parseSimpSettings(simpConfig[2]!, line.number) : {};
    const backchain = simpSettings.backchain ?? false;
    const compute = simpSettings.compute;
    const steps = simpSettings.steps;
    if (simpConfig) command = simpConfig[1]! + simpConfig[3]!;
    const current = focused(line);
    // linarith [h, thm at x] and the like: the listed proofs join the
    // context for this call, as in Lean.
    const factTactic = ["nlinarith", "linarith", "positivity"].find(name => afterHead(command, name)?.startsWith("["));
    const factList = factTactic ? afterHead(command, factTactic)! : "";
    const arithmeticFacts = factTactic && factList.endsWith("]") ? [command, factTactic, factList.slice(1, -1)] : null;
    if (arithmeticFacts) {
      for (const [index, item] of splitTopLevel(arithmeticFacts[2]!, ",").map(part => part.trim()).filter(Boolean).entries()) {
        const proof = parseProofExpression(kernel, item, current, variables, line.number, scope);
        let name = `__listed${index}`;
        while (current.locals.has(name)) name += "'";
        current.locals.set(name, { proof, formula: kernel.checkProof(proof, current.assumptions) });
      }
      command = arithmeticFacts[1]!;
    }
    // nlinarith is linarith with the products of its hypotheses.
    const nonlinear = command === "nlinarith";
    if (nonlinear) command = "linarith";
    // simp [rules, *] uses every local fact that rewrites: each local
    // equation, equivalence, or universally quantified one, as Lean's
    // simp [*] does.
    {
      const listedHead = ["simpa", "simp"].find(name => afterHead(command, name)?.startsWith("["));
      const listedStart = listedHead ? command.indexOf("[", listedHead.length) : -1;
      const listedEnd = listedStart >= 0 ? closingBracket(command, listedStart) : -1;
      const listed = listedEnd > 0
        ? [command, command.slice(0, listedStart + 1), command.slice(listedStart + 1, listedEnd), command.slice(listedEnd)] : null;
      if (listed && splitTopLevel(listed[2]!, ",").some(item => item.trim() === "*")) {
        const rewrites = [...current.locals.entries()].filter(([, fact]) => {
          let formula = fact.formula;
          while (formula.tag === "forall") formula = formula.body;
          while (formula.tag === "imp") formula = formula.right;
          return formula.tag === "eq" || formula.tag === "iff";
        }).map(([name]) => name);
        const entries = splitTopLevel(listed[2]!, ",").map(item => item.trim()).flatMap(item => item === "*" ? rewrites : [item]);
        command = `${listed[1]}${entries.join(", ")}${listed[3]}`;
      }
    }
    // The step's head word and the rest, read once the command is settled.
    const step = tacticStep(command);
    // The instance search of the scope, prepared the first time a guard
    // of a rewrite rule needs it in this step.
    let scopeInstances: RefinementProver | undefined | null = null;
    const instanceSearch = (): RefinementProver | undefined => {
      if (scopeInstances === null) {
        try {
          scopeInstances = prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope),
            current.assumptions, [...current.locals.values()].map(item => item.proof), {}, visibility);
        } catch { scopeInstances = undefined; }
      }
      return scopeInstances;
    };
    // Local lemmas and split goals restore their own term namespace.
    variables = current.variables;
    if (calculation) {
      const target = calculationRelation(current.goal);
      if (!target) throw new SurfaceError(line.number, "calc needs an equality or registered binary relation goal");
      const assignment = findTopLevel(command, ":=");
      if (assignment < 0) {
        throw new SurfaceError(line.number, "calc step needs `left = right := proof` or `_ = right := proof`");
      }
      const relationText = command.slice(0, assignment).trim();
      const proofText = command.slice(assignment + 2).trim();
      if (!relationText || !proofText) throw new SurfaceError(line.number, "incomplete calc step");
      const step = parseCalculationFormula(relationText, target.left, line.number);
      const stepRelation = calculationRelation(step);
      if (!stepRelation) throw new SurfaceError(line.number, "calc steps need an equality or registered binary relation");
      if (!termEquals(stepRelation.left, target.left)) {
        throw new SurfaceError(line.number,
          `calc step starts at ${formatTerm(stepRelation.left)}, but the current endpoint is ${formatTerm(target.left)}`);
      }
      let stepProof: Proof;
      if (/^by\s+/u.test(proofText)) {
        const tacticText = proofText.replace(/^by\s+/u, "");
        const script = splitTacticLine({
          number: line.number, text: tacticText, indent: line.indent,
          columnStart: (line.columnStart ?? 1) + assignment + 2 + proofText.indexOf(tacticText),
          columnEnd: line.columnEnd,
        });
        const run = (tactics: typeof script) => elaborateTacticTheorem(kernel, name, [], [], [], step, tactics, scope, {
          assumptions: current.assumptions,
          locals: current.locals,
          variables,
        });
        let nested: ReturnType<typeof run>;
        try {
          nested = run(script);
        } catch (error) {
          // A step justified by one rewrite is complete once the rewrite
          // makes its two sides the same term: `_ = (g ∘ f) ∘ k := by rw assoc`.
          if (!(error instanceof SurfaceError) || !/^(rw|rewrite)\s/u.test(tacticText)) throw error;
          try {
            nested = run([...script, { ...script[0]!, text: "rfl" }]);
          } catch {
            throw error;
          }
        }
        if (!nested) throw new SurfaceError(line.number, "calc step tactic did not produce a proof");
        stepProof = nested.proof;
      } else {
        stepProof = parseProofExpression(kernel, proofText, current, variables, line.number, scope,
          { expectedConclusion: step });
      }
      const actual = kernel.checkProof(stepProof, current.assumptions);
      if (!formulaEquals(actual, step)) {
        throw new SurfaceError(line.number,
          `calc justification proves ${formatFormula(actual)}, not ${formatFormula(step)}`);
      }
      const next = lines[lineIndex + 1];
      const finalStep = !next || next.indent <= calculation.indent;
      if (finalStep) {
        if (stepRelation.key !== target.key || !termEquals(stepRelation.right, target.right)) {
          if (stepRelation.key === "=" && target.key === "=") {
            throw new SurfaceError(line.number,
              `calc chain ends at ${formatTerm(stepRelation.right)}, but the goal ends at ${formatTerm(target.right)}`);
          }
          throw new SurfaceError(line.number, `calc chain ends at ${formatFormula(step)}, but the goal is ${formatFormula(current.goal)}`);
        }
        calculation = undefined;
        close(line, stepProof);
      } else {
        const expandedNext = expandUserTactic(kernel, next.text, scope, next.number);
        const nextAssignment = findTopLevel(expandedNext, ":=");
        if (nextAssignment < 0) throw new SurfaceError(next.number, "calc step needs `left relation right := proof`");
        const nextFormula = parseCalculationFormula(expandedNext.slice(0, nextAssignment).trim(), stepRelation.right, next.number);
        const nextRelation = calculationRelation(nextFormula);
        if (!nextRelation) throw new SurfaceError(next.number, "calc steps need an equality or registered binary relation");
        const residual = nextRelation.rebuild(stepRelation.right, target.right);
        const residualRelation = calculationRelation(residual)!;
        replaceWith(line, [{ goal: residual }], ([rest]) => calculationTransitivity(
          line.number, stepRelation, residualRelation, target, stepProof, rest!, current.assumptions,
          [...current.locals.values()].map(item => item.proof),
        ));
      }
      continue;
    }
    if (command === "calc") {
      if (!calculationRelation(current.goal)) throw new SurfaceError(line.number, "calc needs an equality or registered binary relation goal");
      const next = lines[lineIndex + 1];
      if (!next || next.indent <= line.indent) {
        throw new SurfaceError(line.number, "calc needs an indented relation chain");
      }
      calculation = { indent: line.indent };
      continue;
    }
    if (command === "exact?") {
      const suggestions = exactSuggestions(kernel, current, scope);
      if (suggestions.length === 0) throw new SurfaceError(line.number, "exact? found no proof that closes this goal");
      stepInfo = { title: "exact?", items: suggestions.map(item => item.command), suggestions: suggestions.map(item => describeSuggestion(kernel, item, "exact")) };
      close(line, suggestions[0]!.proof);
      continue;
    }
    if (command === "apply?") {
      const suggestions = applySuggestions(kernel, current, scope);
      if (suggestions.length === 0) throw new SurfaceError(line.number, "apply? found no lemma whose conclusion matches this goal");
      stepInfo = { title: "apply?", items: suggestions.map(item => item.command), suggestions: suggestions.map(item => describeSuggestion(kernel, item, "apply")) };
      let proof = suggestions[0]!.proof;
      const premises = suggestions[0]!.premises;
      if (premises.length === 0) {
        close(line, proof);
        continue;
      }
      replaceWith(line, premises.map(goal => ({ goal })), arguments_ => {
        arguments_.forEach(argument => { proof = impElim(proof, argument); });
        return proof;
      });
      continue;
    }
    if (command === "sorry") {
      close(line, admitSorry(kernel, name, line.number, current));
      continue;
    }
    if (command === "rw?") {
      const suggestions = rewriteSuggestions(kernel, current, scope);
      if (suggestions.length === 0) throw new SurfaceError(line.number, "rw? found no rewrite rule that changes this goal");
      stepInfo = { title: "rw?", items: suggestions.map(item => item.command), suggestions: suggestions.map(item => item.suggestion) };
      const rewritten = suggestions[0]!.rewrite;
      replaceWith(line, [{ goal: rewritten.goal }], ([proof]) => rewritten.lift(proof!));
      continue;
    }
    if (command === "decide") {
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
      continue;
    }
    if (command === "typecheck") {
      // `m ≠ n` between distinct literals is a core refinement fact.
      const distinctLiterals = proveLiteralDistinctnessGoal(kernel, current.goal);
      if (distinctLiterals) { close(line, distinctLiterals); continue; }
      if (current.goal.tag === "forall") {
        const bounded = proveBoundedTyping(kernel, current.goal, current.assumptions,
          [...current.locals.values()].map(item => item.proof), visibility);
        if (bounded) { close(line, bounded); continue; }
      }
      if (current.goal.tag !== "pred" || current.goal.args.length === 0) {
        // t ∈ A for the carrier of a ring or semiring in scope.
        const member = proveCarrierMembership(kernel, scope, line.number, current.goal, current.assumptions,
          [...current.locals.values()].map(item => item.proof));
        if (member) { close(line, member); continue; }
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
        if (member) { close(line, member); continue; }
        throw new SurfaceError(line.number, `typecheck could not infer ${formatFormula(current.goal)}`);
      }
      close(line, evidence);
      continue;
    }
    if (command === "synthesize") {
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
      continue;
    }
    const extWords = step.head === "ext" ? step.rest.split(/\s+/u) : [];
    const ext = extWords.length >= 1 && extWords.length <= 2 && extWords.every(isIdentifier) ? [command, extWords[0], extWords[1]] : null;
    if (ext) {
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
        continue;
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
      continue;
    }
    const simpaRules = afterHead(command, "simpa") !== undefined ? simpRules(afterHead(command, "simpa")!) : undefined;
    const simpaUsing = simpaRules && /^using\s/u.test(simpaRules.rest) ? simpaRules.rest.slice(5).trim() : undefined;
    const simpa = simpaUsing ? [command, simpaRules!.with, simpaRules!.list, simpaUsing] : null;
    if (simpa) {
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
      continue;
    }
    const simpAtRules = afterHead(command, "simp") !== undefined ? simpRules(afterHead(command, "simp")!) : undefined;
    const simpAtTarget = simpAtRules && /^at\s/u.test(simpAtRules.rest) ? simpAtRules.rest.slice(2).trim() : undefined;
    const simpAt = isIdentifier(simpAtTarget) ? [command, simpAtRules!.with, simpAtRules!.list, simpAtTarget] : null;
    if (simpAt) {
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
        if (distinct) { close(line, falseElim(current.goal, impElim(distinct, opened.proof))); continue; }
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
      if (result.formula.tag === "bottom") { close(line, falseElim(current.goal, result.proof)); continue; }
      // A residue the other facts of the context refute, x ∉ A beside
      // hA : x ∈ A, closes the goal too; otherwise the residue stands as
      // the rules alone left it.
      if (otherFacts.length) {
        const refuted = decideTruthValues(kernel, result.formula,
          [...defaults, ...externalRules, ...localRules, ...otherFacts], current.assumptions, variables, compute);
        if (refuted?.formula.tag === "bottom") { close(line, falseElim(current.goal, refuted.forward(result.proof))); continue; }
      }
      current.locals.set(localName, result);
      continue;
    }
    const simp = command === "simp" ? "" :
      (() => {
        const rules = afterHead(command, "simp") !== undefined ? simpRules(afterHead(command, "simp")!) : undefined;
        return rules && !rules.rest ? rules.with ?? rules.list : undefined;
      })();
    if (simp !== undefined) {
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
            if (evidence) { close(line, finish(evidence)); continue; }
            if (lifts.length) { replaceWith(line, [{ goal: target }], ([proof]) => finish(proof!)); continue; }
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
          const decide = (): void => {
            const decided = decideTruthValues(kernel, target, rules, current.assumptions, variables, compute);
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
          if (isTruth(target)) { close(line, finish(truthProof())); continue; }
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
        continue;
      }
      // A closed goal is evaluated when its unfolding is within the
      // budget; a polynomial over a structure whose unfolding is
      // exponential in its nesting is left to the rewriting instead.
      if (freeFormulaVariables(current.goal).size === 0) {
        const computed = boundedComputation(kernel, current.goal.left, current.goal.right, compute);
        if (computed) { close(line, computed); continue; }
      }
      const simplified = simplifyEqualityGoal(kernel, current.goal, {
        backchain, visibility, compute, fuel: steps, instances: instanceSearch,
        using: rules, assumptions: current.assumptions, facts: [...current.locals.values()].map(item => item.proof),
      });
      if (simplified.goal.tag === "eq" && formulaEquals(simplified.goal, eq(simplified.goal.left, simplified.goal.left))) {
        close(line, simplified.lift(refl(simplified.goal.left)));
        continue;
      }
      // A residue the rules closed, 2 = 1 + 1 after h : x = 2, is evaluated.
      if (simplified.goal.tag === "eq" && freeFormulaVariables(simplified.goal).size === 0) {
        const computed = boundedComputation(kernel, simplified.goal.left, simplified.goal.right, compute);
        if (computed) { close(line, simplified.lift(computed)); continue; }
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
      continue;
    }
    // rwa h is rw h followed by closing the rewritten goal from the context;
    // rwa h at fact rewrites the fact and then uses it.
    const rewriteAndClose = step.head === "rwa" && step.rest ? [command, step.rest] : null;
    if (rewriteAndClose) {
      // Several facts after `at` are each rewritten, and the goal closes
      // from whichever of them matches.
      const target = /\s+at\s+([\p{L}_][\p{L}\p{M}\p{N}_']*(?:\s*,\s*[\p{L}_][\p{L}\p{M}\p{N}_']*)*)$/u.exec(rewriteAndClose[1]!)?.[1];
      const scriptLines = [
        { number: line.number, text: `rw ${rewriteAndClose[1]}`, indent: line.indent + 2 },
        { number: line.number, text: target && !target.includes(",") ? `exact ${target}` : "assumption", indent: line.indent + 2 },
      ].flatMap(splitTacticLine);
      const nested = elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
        { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!;
      close(line, nested.proof);
      continue;
    }
    const rewriteHead = (step.head === "rw" || step.head === "rewrite") && step.rest ? [command, step.rest] : null;
    let rewrite: readonly [string, string | undefined, string, string | undefined, boolean] | undefined;
    if (rewriteHead) {
      let payload = rewriteHead[1]!.trim();
      const underBinders = payload.startsWith("under ");
      if (underBinders) payload = payload.slice(6).trim();
      let target: string | undefined;
      // A location is a local fact, or a projection of one, `h.right.left`.
      const targetMatch = /^(.*?)\s+at\s+([\p{L}_][\p{L}\p{M}\p{N}_']*(?:\.(?:left|right))*(?:\s*,\s*[\p{L}_][\p{L}\p{M}\p{N}_']*(?:\.(?:left|right))*)*)$/u.exec(payload);
      if (targetMatch) { payload = targetMatch[1]!.trim(); target = targetMatch[2]!; }
      if (payload.startsWith("[") && payload.endsWith("]")) payload = payload.slice(1, -1).trim();
      const direction = /^(←|<-)\s*(.+)$/u.exec(payload);
      rewrite = [rewriteHead[0], direction?.[1], (direction?.[2] ?? payload).trim(), target, underBinders];
    }
    if (rewrite) {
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
          if (instance.tag === "eq" && termEquals(instance.left, instance.right)) continue;
          // Trivial up to the successor's spelling, with nothing of its
          // source side left to rewrite: the normal form already holds.
          if (instance.tag === "eq" && successorTrivial(instance)) {
            const source = reverse ? instance.right : instance.left;
            const targets = rewrite[3]
              ? splitTopLevel(rewrite[3], ",").map(item => current.locals.get(item.trim())?.formula)
              : [current.goal];
            const key = JSON.stringify(source);
            if (targets.every(item => item && !JSON.stringify(item).includes(key))) continue;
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
            continue;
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
            if (error.message.includes("nothing left to rewrite")) throw error;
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
            if (error instanceof SurfaceError && error.message.startsWith("unknown rule") &&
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
      if (rewrite[3] || !rewritten) continue;
      // A goal the rewrite makes reflexive is closed when the rewrite ends
      // its branch: the script ends, the next step is dedented, or it begins
      // a sibling bullet. A step that follows in the same branch, `rfl` or
      // a further step of the proof, still finds the goal as written.
      const next = lines[lineIndex + 1];
      const endsBranch = !next || next.indent < line.indent || (next.bullet === true && next.indent <= line.indent);
      if (endsBranch && rewritten.goal.tag === "eq" && termEquals(rewritten.goal.left, rewritten.goal.right)) {
        close(line, rewritten.lift(refl(rewritten.goal.left)));
        continue;
      }
      // An equivalence between identical sides is reflexive as an equality is.
      if (endsBranch && rewritten.goal.tag === "iff" && formulaEquals(rewritten.goal.left, rewritten.goal.right)) {
        const side = rewritten.goal.left;
        close(line, rewritten.lift(iffIntro(impIntro(side, assume(side)), impIntro(side, assume(side)))));
        continue;
      }
      replaceWith(line, [{ goal: rewritten.goal }], ([proof]) => rewritten!.lift(proof!));
      continue;
    }
    const unfoldAt = step.head === "unfold" ? splitAtWord(step.rest, "at") : undefined;
    const unfold = step.head !== "unfold" ? null
      : unfoldAt ? (/^\S+$/u.test(unfoldAt.before) && isIdentifier(unfoldAt.after) ? [command, unfoldAt.before, unfoldAt.after] : null)
      : /^\S+$/u.test(step.rest) ? [command, step.rest, undefined] : null;
    if (unfold) {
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
      const rules = recursiveEntry ? recursiveEntry[1] : definitionEquations(kernel, rule);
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
      continue;
    }
    const inducted = step.head === "induction" ? splitAtFirstWord(step.rest, "over") : undefined;
    const ordered = inducted ? splitAtFirstWord(inducted.after, "ordered") : undefined;
    const orderedBy = ordered && /^by\s/u.test(ordered.after) ? splitAtFirstWord(ordered.after.slice(2).trim(), "certified") : undefined;
    const relationInduction = inducted && isIdentifier(inducted.before) && ordered?.before && orderedBy?.before && /^by\s/u.test(orderedBy.after)
      ? [command, inducted.before, ordered.before, orderedBy.before, orderedBy.after.slice(2).trim()] : null;
    if (relationInduction) {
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
      continue;
    }
    const inductionUsing = step.head === "induction" ? splitAtFirstWord(step.rest, "using") : undefined;
    const membershipInduction = inductionUsing && isIdentifier(inductionUsing.before) && inductionUsing.after === "membership"
      ? [command, inductionUsing.before] : null;
    if (membershipInduction) {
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

      // The expansion names the Foundation library's declarations in full:
      // a module whose closure also declares a `closure`, as the topology
      // library does, must not make the short names ambiguous.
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

      replaceWith(line, [{ goal: stepGoal }], ([userStep]) => {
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
        const branch = impElim(forallElim(userStep!, currentTerm), plainProof);
        const restrictedStep = forallIntro(currentName, impIntro(inDomainCurrent,
          impIntro(restrictedHypothesis, branch)));
        const certificate = at(wellFounded, domain);
        const induction = wellFoundedInduction(
          relation, domain, currentName, predecessorName, motive, certificate, restrictedStep,
        );
        const atTarget = forallElim(induction, target);
        return impElim(atTarget, at(contains, target));
      });
      continue;
    }
    const obtained = step.head === "obtain" ? splitAtToken(step.rest, ":=") : undefined;
    const obtain = obtained?.before && obtained.after ? [command, obtained.before, obtained.after] : null;
    if (obtain) {
      const sourceProof = parseProofExpression(kernel, obtain[2]!, current, variables, line.number, scope);
      const sourceFormula = kernel.checkProof(sourceProof, current.assumptions);
      destructureProof(line, current, parseDestructurePattern(obtain[1]!, line.number), sourceFormula, sourceProof);
      continue;
    }
    // Named implicit arguments may contain := inside the proposition. Only
    // an assignment outside all delimiters starts the local proof expression.
    const haveAssignment = step.head === "have" ? findTopLevel(command, ":=") : -1;
    const have = haveAssignment < 0 ? null
      : (() => {
        const stated = tacticStep(command.slice(0, haveAssignment).trim()).rest;
        if (isIdentifier(stated)) return [command, stated, undefined];
        const clause = requiresClause(`requires ${stated}`);
        return clause?.name && clause.formula ? [command, clause.name, clause.formula] : null;
      })();
    if (have) {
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
        continue;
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
      continue;
    }
    // `have h (x : G) (n : Nat) : P by tactic`: a local lemma with binders, as
    // Lean's `have h (x : G) : P := …`. The binders are read as a theorem's
    // are, each with its guard, P is closed over them, and the script runs
    // after they are introduced.
    const binderName = step.head === "have" ? leadingIdentifier(step.rest) : undefined;
    const binderHave = binderName?.rest.startsWith("(") ? [command, binderName.name, binderName.rest] : null;
    if (binderHave) {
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
      continue;
    }
    const localClause = step.head === "have" ? requiresClause(`requires ${step.rest}`) : undefined;
    const localHave = localClause?.name && localClause.formula ? [command, localClause.name, localClause.formula] : null;
    // `have h : P by tactic` runs the one tactic on P in a nested script and
    // keeps the result as a local proof, like a one-line indented body.
    const byClause = localHave ? findTopLevelWord(localHave[2]!, "by") : -1;
    const propositionText = localHave ? (byClause >= 0 ? localHave[2]!.slice(0, byClause) : localHave[2]!).trim() : "";
    const byTactic = localHave && byClause >= 0 ? localHave[2]!.slice(byClause + 2).trim() : "";
    if (localHave && byTactic) {
      const localName = localHave[1]!;
      if (current.locals.has(localName)) throw new SurfaceError(line.number, `local proof ${localName} already exists`);
      const proposition = parseFormula(propositionText, kernel, variables, line.number, scope);
      const tactic = byTactic;
      const scriptLines = [{ number: line.number, text: tactic, indent: line.indent + 2 }].flatMap(splitTacticLine);
      const nested = elaborateTacticTheorem(kernel, "", [], [], [], proposition, scriptLines, scope,
        { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!;
      current.locals.set(localName, { proof: nested.proof, formula: proposition });
      continue;
    }
    if (localHave) {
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
      continue;
    }
    const specialized = step.head === "specialize" ? splitAtFirstWord(step.rest, "with") : undefined;
    const specialize = specialized && isIdentifier(specialized.before) && specialized.after ? [command, specialized.before, specialized.after] : null;
    if (specialize) {
      const name = specialize[1]!;
      const local = current.locals.get(name);
      if (!local) throw new SurfaceError(line.number, `unknown local proof ${name}`);
      const proof = parseProofExpression(kernel, `${name} with ${specialize[2]!}`,
        current, variables, line.number, scope);
      const formula = kernel.checkProof(proof, current.assumptions);
      current.locals.set(name, { proof, formula });
      continue;
    }
    const applyMatch = step.head === "apply" && step.rest ? [command, step.rest] : null;
    if (applyMatch) {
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
      if (premises.length === 0) { close(line, proof); continue; }
      replaceWith(line, premises.map(premise => ({ goal: premise })), arguments_ => {
        arguments_.forEach(argument => { proof = impElim(proof, argument); });
        return bridge ? bridge(proof) ?? proof : proof;
      });
      continue;
    }
    const shown = step.head === "show" ? splitAtToken(step.rest, ":=") : undefined;
    const show = shown?.before && shown.after ? [command, shown.before, shown.after] : null;
    if (show) {
      const stated = parseFormula(show[1]!, kernel, variables, line.number, scope);
      if (!formulaEquals(stated, current.goal)) {
        throw new SurfaceError(line.number,
          `show states ${formatFormula(stated)}, but the goal is ${formatFormula(current.goal)}`);
      }
      close(line, parseProofExpression(kernel, show[2]!, current, variables, line.number, scope, { expectedConclusion: current.goal }));
      continue;
    }
    const exact = step.head === "exact" && step.rest && !step.rest.startsWith("⟨") ? [command, step.rest] : null;
    if (exact) {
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
      continue;
    }
    // `intro` and `intros` on a defined predicate goal such as `A ⊆ B` work
    // through its definition when that is a universal or an implication, as
    // an `intro` on a reducible head does.
    const introduceThroughDefinition = (goal: TacticGoal, at: SourceLine): boolean => {
      const unfolded = unfoldPredicateGoal(kernel, scope, at.number, goal.goal, goal.assumptions, goal.locals, ["forall", "imp", "and"]);
      if (!unfolded) return false;
      if (unfolded.formula.tag !== "and") {
        replaceWith(at, [{ goal: unfolded.formula }], ([proof]) => unfolded.fold(proof!));
        return true;
      }
      // A definition that is a routine typing fact and a statement, as
      // f : A ↪ B is f : A → B and its injectivity: the typing conjunct is
      // proved as typecheck proves it, and intros continues into the rest.
      const { left: routine, right: rest } = unfolded.formula;
      if (rest.tag !== "forall" && rest.tag !== "imp") return false;
      if (routine.tag !== "pred" || routine.args.length === 0) return false;
      const facts = [...goal.locals.values()].map(item => item.proof);
      let evidence: Proof | undefined;
      try {
        evidence = proveRefinement(kernel, routine.args.at(-1)!, routine.pred, routine.args.slice(0, -1),
          goal.assumptions, facts, visibility);
      } catch { evidence = undefined; }
      if (!evidence) return false;
      replaceWith(at, [{ goal: rest }], ([proof]) => unfolded.fold(andIntro(evidence!, proof!)));
      return true;
    };
    // `induction finite with G a`: the goal P(F), F the finite set of the
    // hypothesis, by `Finite.induction` applied to the family
    // `{ G ∈ 𝒫(E) | P(G) }`, E the ambient set of a fact `F ⊆ E` in context
    // or F itself. The family is a separation helper `name.family` defined
    // per use; its membership law unpacks `G ∈ family` to `P(G)`, so the
    // two goals are `P(∅)` and the step over `G ∪ {a}`.
    const inductionWith = step.head === "induction" ? splitAtFirstWord(step.rest, "with") : undefined;
    const inductionNames = inductionWith ? inductionWith.after.split(/\s+/u) : [];
    const finiteInduction = inductionWith && isIdentifier(inductionWith.before) && inductionNames.length === 2 && inductionNames.every(isIdentifier)
      ? [command, inductionWith.before, inductionNames[0], inductionNames[1]] : null;
    if (finiteInduction) {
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
      continue;
    }
    // The case headers of an induction over a finite set: `| empty =>` names
    // nothing; `| insert using ih =>` introduces G, a, the hypothesis ih,
    // and the facts GSubset, GFinite, aMember, aFresh, or all five by name.
    const caseBody = step.head === "|" && step.rest.endsWith("=>") ? step.rest.slice(0, -2).trim() : undefined;
    const caseLabel = caseBody !== undefined ? leadingIdentifier(caseBody) : undefined;
    const caseUsing = caseLabel?.rest && /^using\s/u.test(caseLabel.rest) ? caseLabel.rest.slice(5).trim() : undefined;
    const finiteCase = caseLabel && (caseLabel.name === "empty" || caseLabel.name === "insert") && (!caseLabel.rest || caseUsing)
      ? [command, caseLabel.name, caseUsing] : null;
    if (finiteCase) {
      const opened = finiteInductionCases.get(current);
      if (!opened) throw new SurfaceError(line.number, "a case header `| empty =>` or `| insert using ih =>` follows `induction finite with G a`");
      if (opened.label !== finiteCase[1]) {
        throw new SurfaceError(line.number, `expected the \`| ${opened.label}${opened.label === "insert" ? " using ih" : ""} =>\` case here`);
      }
      if (opened.label === "empty") {
        if (finiteCase[2]) throw new SurfaceError(line.number, "the empty case of an induction over a finite set has no hypothesis to name");
        continue;
      }
      const given = (finiteCase[2] ?? "").split(/[\s,]+/u).filter(Boolean);
      const names = given.length === 5 ? given
        : given.length === 1 ? [`${opened.member}Subset`, `${opened.member}Finite`, `${opened.point}Member`, `${opened.point}Fresh`, given[0]!]
        : undefined;
      if (!names) {
        throw new SurfaceError(line.number,
          "`| insert using ih =>` names the induction hypothesis, or all five facts: `| insert using subset, finite, member, fresh, ih =>`");
      }
      command = `intros ${opened.member} ${names[0]} ${names[1]} ${opened.point} ${names[2]} ${names[3]} ${names[4]}`;
    }
    // A bare `intros` introduces every leading ∀ and premise of the goal:
    // each variable keeps its bound name, made fresh, and each premise is
    // named h, h', h'', … as a mathematician names them.
    if (command === "intros") {
      const taken = new Set([...variables, ...current.locals.keys()]);
      const names: string[] = [];
      let goal: Formula = current.goal;
      for (;;) {
        // A defined predicate whose body begins with ∀ or →, `A ⊆ B`, is
        // looked through, as the named form `intros x hx` does.
        if (goal.tag === "pred") {
          const opened = unfoldPredicateGoal(kernel, scope, line.number, goal, current.assumptions, current.locals, ["forall", "imp"]);
          if (!opened) break;
          goal = opened.formula;
        }
        if (goal.tag !== "forall" && goal.tag !== "imp") break;
        let name: string;
        if (goal.tag === "forall") {
          name = goal.variable;
          while (taken.has(name)) name += "'";
        } else {
          name = "h";
          while (taken.has(name)) name += "'";
        }
        taken.add(name);
        names.push(name);
        goal = goal.tag === "forall" ? substituteFormula(goal.body, goal.variable, v(name)) : goal.right;
      }
      // Nothing to introduce is no error, as in Lean, so `t <;> intros <;> u`
      // runs on goals with binders and goals without alike.
      if (!names.length) continue;
      command = `intros ${names.join(" ")}`;
    }
    const introduced = tacticStep(command);
    const intros = introduced.head === "intros" && introduced.rest ? [command, introduced.rest] : null;
    if (intros) {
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
      continue;
    }
    const introAt = step.head === "intro" ? splitAtWord(step.rest, "at") : undefined;
    const introName = introAt ? introAt.before : step.rest;
    const intro = step.head === "intro" && (!introName || isIdentifier(introName)) && (!introAt || isIdentifier(introAt.after))
      ? [command, introName || undefined, introAt?.after] : null;
    if (intro) {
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
        continue;
      }
      if (current.goal.tag === "pred") introduceThroughDefinition(current, line);
      if (current.goal.tag === "forall") {
        const variable = intro[1] ?? current.goal.variable;
        variables.add(variable);
        const body = substituteFormula(current.goal.body, current.goal.variable, v(variable));
        replaceWith(line, [{ goal: body }], ([proof]) => forallIntro(variable, proof!));
        continue;
      }
      if (current.goal.tag !== "imp") throw new SurfaceError(line.number, "intro requires a universal or implication goal");
      const localName = intro[1] ?? `assumption${current.assumptions.length + 1}`;
      if (current.locals.has(localName)) throw new SurfaceError(line.number, `local proof ${localName} already exists`);
      const locals = new Map(current.locals);
      locals.set(localName, { formula: current.goal.left, proof: assume(current.goal.left) });
      replaceWith(line, [{ goal: current.goal.right, assumptions: [...current.assumptions, current.goal.left], locals }],
        ([body]) => impIntro(current.goal.left, body!));
      continue;
    }
    // A defined predicate goal whose body has the shape a tactic needs is
    // opened through its definition first, the way a constructor or a left
    // step unfolds a reducible head.
    const goalThroughDefinition = (wanted: readonly Formula["tag"][]): TacticGoal => {
      if (current.goal.tag !== "pred") return current;
      const unfolded = unfoldPredicateGoal(kernel, scope, line.number, current.goal, current.assumptions, current.locals, wanted);
      if (!unfolded) return current;
      replaceWith(line, [{ goal: unfolded.formula }], ([proof]) => unfolded.fold(proof!));
      return focused(line);
    };
    if (command === "left" || command === "right") {
      const target = goalThroughDefinition(["or"]).goal;
      if (target.tag !== "or") throw new SurfaceError(line.number, `${command} requires a disjunction goal`);
      const chooseLeft = command === "left";
      replaceWith(line, [{ goal: chooseLeft ? target.left : target.right }], ([proof]) =>
        chooseLeft ? orIntroLeft(proof!, target.right) : orIntroRight(target.left, proof!));
      continue;
    }
    // split on a goal with if c then a else b: by cases on c, the first case
    // with h : c and the term read as a, the second with h : ¬c and b.
    if (command === "split" || command === "split_ifs") {
      const conditional = splitConditional(kernel, scope, line.number, current, visibility);
      if (conditional) {
        const name = ["h", "h'", "h''", "h'''"].find(item => !current.locals.has(item)) ?? "h_split";
        const branch = (formula: Formula, goal: Formula) => {
          const locals = new Map(current.locals);
          locals.set(name, { formula, proof: assume(formula) });
          return { goal, assumptions: [...current.assumptions, formula], locals };
        };
        replaceWith(line, [branch(conditional.condition, conditional.yes.goal), branch(not(conditional.condition), conditional.no.goal)],
          ([positive, negative]) => orElim(excludedMiddle(conditional.condition),
            conditional.yes.lift(positive!), conditional.no.lift(negative!)));
        continue;
      }
      if (command === "split_ifs") throw new SurfaceError(line.number, "split_ifs found no if … then … else … in the goal");
    }
    if (command === "constructor" || command === "split") {
      const target = goalThroughDefinition(["and", "iff"]).goal;
      if (target.tag === "and") {
        replaceWith(line, [{ goal: target.left }, { goal: target.right }], ([left, right]) => andIntro(left!, right!));
      } else if (target.tag === "iff") {
        replaceWith(line,
          [{ goal: imp(target.left, target.right) }, { goal: imp(target.right, target.left) }],
          ([forward, backward]) => iffIntro(forward!, backward!));
      } else throw new SurfaceError(line.number, `${command} requires a conjunction or equivalence goal`);
      continue;
    }
    // `exact ⟨a, b⟩` is `refine` with every component supplied.
    const refine = (step.head === "refine" || step.head === "exact") && step.rest.startsWith("⟨") && step.rest.endsWith("⟩")
      ? [command, step.rest.slice(1, -1)] : null;
    if (refine) {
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
      continue;
    }
    // The subject of `cases` and `rcases` is a local fact, a projection of
    // one, or a proof expression: `(thm with h)` parenthesised, or
    // `thm with h` bare, the pattern following the last top-level `with`.
    const casesCommand = (step.head === "cases" || step.head === "rcases") && step.rest ? [command, step.head, step.rest] : null;
    const casesWith = casesCommand ? lastTopLevelWord(casesCommand[2]!, "with") : -1;
    const casesSubject = casesWith > 0 ? casesCommand![2]!.slice(0, casesWith).trim() : undefined;
    const casesPattern = casesWith > 0 ? casesCommand![2]!.slice(casesWith + 4).trim() : undefined;
    const subjectProof = (text: string): LocalProof => {
      const named = resolveLocalProof(current.locals, text, line.number, { kernel, scope, assumptions: current.assumptions });
      if (named) return named;
      if (/^[\p{L}_][\p{L}\p{M}\p{N}_.']*$/u.test(text) && !current.locals.has(text.split(".")[0]!)) {
        try { resolveProof(kernel, text, line.number, scope); } catch {
          throw new SurfaceError(line.number, `unknown local proof ${text}`);
        }
      }
      const proof = parseProofExpression(kernel, text, current, variables, line.number, scope);
      return { proof, formula: kernel.checkProof(proof, current.assumptions) };
    };
    const disjunctionCases = casesSubject && casesPattern && /\|/u.test(casesPattern)
      ? [command, casesSubject, casesPattern] : undefined;
    // Each alternative takes a name, or a pattern: `rfl` substitutes its
    // equation and `⟨x, hx, rfl⟩` opens the alternative's data.
    const alternativePatterns = disjunctionCases
      ? splitPatternItems(disjunctionCases[2]!, "|") : [];
    if (disjunctionCases && alternativePatterns.length >= 2) {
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
      continue;
    }
    const recursiveCases = casesCommand?.[1] === "rcases" && casesSubject && casesPattern
      ? [command, casesSubject, casesPattern] : undefined;
    if (recursiveCases) {
      const source = recursiveCases[1]!;
      const local = subjectProof(source);
      destructureProof(line, current, parseDestructurePattern(recursiveCases[2]!, line.number), local.formula, local.proof,
        current.locals.has(source) ? source : undefined, true);
      if (current.locals.has(source)) {
        const parts = [...recursiveCases[2]!.matchAll(/[\p{L}_][\p{L}\p{N}_'.]*/gu)].map(match => match[0])
          .filter(part => part !== "_" && part !== "rfl" && part !== "with" && part !== source);
        removedLocals.set(source, { line, how: `took it apart${parts.length ? ` into ${parts.join(", ")}` : ""}, and rcases removes the fact it takes apart; use the parts, or write obtain ⟨…⟩ := ${source}, which keeps it` });
      }
      continue;
    }
    const casesConjunction = casesCommand?.[1] === "cases" && casesSubject && casesPattern
      ? /^(\S+)\s+(?:and|∧)\s+(\S+)$/u.exec(casesPattern) && [command, casesSubject, ...casesPattern.split(/\s+/u).filter((_, index) => index !== 1)]
      : undefined;
    if (casesConjunction) {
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
      continue;
    }
    const clear = step.head === "clear" && /^\S+$/u.test(step.rest) ? [command, step.rest] : null;
    if (clear) {
      const local = current.locals.get(clear[1]!);
      if (!local) throw new SurfaceError(line.number, `unknown local proof ${clear[1]}`);
      const locals = new Map(current.locals);
      locals.delete(clear[1]!);
      removedLocals.set(clear[1]!, { line, how: "removed it from the context" });
      const index = current.assumptions.findIndex(item => formulaEquals(item, local.formula));
      const assumptions = index < 0 ? current.assumptions : current.assumptions.filter((_, itemIndex) => itemIndex !== index);
      replaceWith(line, [{ goal: current.goal, assumptions, locals }], ([proof]) => proof!);
      continue;
    }
    const renamed = step.head === "rename" ? splitAtToken(step.rest, "=>") ?? splitAtToken(step.rest, "⇒") : undefined;
    const rename = renamed && /^\S+$/u.test(renamed.before) && /^\S+$/u.test(renamed.after) ? [command, renamed.before, renamed.after] : null;
    if (rename) {
      const local = current.locals.get(rename[1]!);
      if (!local) throw new SurfaceError(line.number, `unknown local proof ${rename[1]}`);
      if (!SIMPLE_IDENTIFIER.test(rename[2]!)) throw new SurfaceError(line.number, "malformed local proof name");
      if (current.locals.has(rename[2]!)) throw new SurfaceError(line.number, `local proof ${rename[2]} already exists`);
      current.locals.delete(rename[1]!);
      current.locals.set(rename[2]!, local);
      continue;
    }
    // `set x := t with h` names the term t by a fresh variable x with the
    // equation h : x = t, and writes x for t in the goal. The proof of the
    // renamed goal under h is generalized over x and instantiated at t.
    const setDefinition = step.head === "set" ? splitAtToken(step.rest, ":=") : undefined;
    const setNamed = setDefinition ? splitAtWord(setDefinition.after, "with") : undefined;
    const setCommand = setDefinition && isIdentifier(setDefinition.before) && setNamed?.before && isIdentifier(setNamed.after)
      ? [command, setDefinition.before, setNamed.before, setNamed.after] : null;
    if (setCommand) {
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
      continue;
    }
    const revert = step.head === "revert" && /^\S+$/u.test(step.rest) ? [command, step.rest] : null;
    if (revert) {
      const local = current.locals.get(revert[1]!);
      if (!local) throw new SurfaceError(line.number, `unknown local proof ${revert[1]}`);
      const index = current.assumptions.findIndex(item => formulaEquals(item, local.formula));
      if (index < 0) throw new SurfaceError(line.number, `cannot revert derived fact ${revert[1]}; only assumptions can be reverted`);
      const locals = new Map(current.locals);
      locals.delete(revert[1]!);
      const assumptions = current.assumptions.filter((_, itemIndex) => itemIndex !== index);
      replaceWith(line, [{ goal: imp(local.formula, current.goal), assumptions, locals }],
        ([proof]) => impElim(proof!, assume(local.formula)));
      continue;
    }
    if (command === "exfalso") {
      replaceWith(line, [{ goal: bottom }], ([absurdity]) => falseElim(current.goal, absurdity!));
      continue;
    }
    // The steps written before an `induction` clause end in this internal
    // step, which hands their facts to the induction cases and closes the
    // goal with the induction theorem's instance. That theorem is admitted
    // once the cases are elaborated, so the proof is checked with the
    // theorem's, not here.
    if (command === "__keep_facts" && surfaceState.keptFactsHandoff) {
      const handoff = surfaceState.keptFactsHandoff;
      surfaceState.keptFactsHandoff = undefined;
      const proof = handoff(current.goal, current.locals);
      focused(line);
      pending.shift();
      current.close(proof);
      continue;
    }
    // `by_contra` or `by_contra h` assumes the negation of the goal under
    // the given name, `this` by default, and asks for ⊥.
    const byContra = step.head === "by_contra" && (!step.rest || isIdentifier(step.rest)) ? [command, step.rest || undefined] : null;
    if (byContra) {
      const name = byContra[1] ?? "this";
      if (current.locals.has(name)) throw new SurfaceError(line.number, `local proof ${name} already exists`);
      const negated = not(current.goal);
      const locals = new Map(current.locals);
      locals.set(name, { formula: negated, proof: assume(negated) });
      const goal = current.goal;
      replaceWith(line, [{ goal: bottom, assumptions: [...current.assumptions, negated], locals }],
        ([body]) => dne(goal, impIntro(negated, body!)));
      continue;
    }
    // `by_cases h : P` splits on P by excluded middle: the first goal has
    // h : P, the second h : ¬P, with a bullet for each as after `cases`.
    const caseClause = step.head === "by_cases" ? requiresClause(`requires ${step.rest}`) : undefined;
    const byCases = caseClause?.formula ? [command, caseClause.name, caseClause.formula] : null;
    if (byCases) {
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
      continue;
    }
    if (command === "positivity") {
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
        throw new SurfaceError(line.number, `positivity could not prove ${formatFormula(current.goal)}; it proves 0 < e, 0 ≤ e, and e ≠ 0 ` +
          "for a real e built from sums, products, quotients, powers, absolute values, square roots, exp, and terms whose sign is a fact in context");
      }
      close(line, proof);
      continue;
    }
    if (command === "contradiction") {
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
      continue;
    }
    if (command === "tauto") {
      const factProofs = [...current.locals.values()].map(item => item.proof);
      try {
        close(line, proveTautology(kernel, current.goal, current.assumptions, factProofs));
        continue;
      } catch (error) {
        // A set-builder membership atom, `c ∈ fiber(A, C, r)`, and the
        // membership in a compound set are opened one layer in the goal
        // and the facts, so the opened atom and `(r, c) ∈ A` are decided
        // together; a bounded existential the opening leaves is settled by
        // the logical search with those laws.
        // Quantifiers: the first-order search opens existential facts at
        // fresh witnesses and instantiates universal ones at the terms in
        // play, the propositional search closing each branch. It runs after
        // the set-builder opening, so what that settles is settled as before.
        // The membership laws of the set-builders in play join the facts:
        // the search instantiates one where its `x ∈ f(ā)` occurs.
        // So do the definitions of the predicates in play, Subset for each
        // `⊆`, and the default simp equivalences, `A ∈ 𝒫(B) ↔ A ⊆ B`: each
        // fires where its left side occurs, so the facts need no unfolding.
        const predicateLaws = [...predicatesInPlay(current)].flatMap(name =>
          kernel.definitions.get(name)?.kind === "predicate" && kernel.definitions.get(name)!.properties.has("equation") &&
            visibleDeclaration(name, scope) ? [definition(name, "equation")] : []);
        const equivalenceLaws = registrationTables(kernel, scope).simp.filter(rule => {
          try {
            let schema = kernel.checkProof(rule, current.assumptions);
            while (schema.tag === "forall") schema = schema.body;
            return schema.tag === "iff" && schema.left.tag === "pred";
          } catch { return false; }
        });
        const laws = [...[...setBuilderNames(kernel, current)].map(name => definition(name, "membership")), ...predicateLaws, ...equivalenceLaws];
        const quantified = (): Proof | undefined => {
          try { return proveFirstOrder(kernel, current.goal, current.assumptions, factProofs, undefined, laws); } catch { return undefined; }
        };
        const unproved = (): SurfaceError => {
          const message = error instanceof Error ? error.message : String(error);
          return new SurfaceError(line.number, /[∀∃]/u.test(message)
            ? `${message.replace(/^tauto found a counterexample: /u, "tauto found no proof: with the quantified formulas as atoms, ")
            } is consistent, and the first-order search, opening and instantiating the quantifiers, found no proof within its limits`
            : message);
        };
        const opened = tautologyOpening(kernel, current, line, scope, visibility);
        if (!opened) {
          const proof = quantified();
          if (!proof) throw unproved();
          close(line, proof);
          continue;
        }
        let proof: Proof | undefined;
        try { proof = proveTautology(kernel, opened.goal, current.assumptions, opened.facts); } catch {}
        if (!proof) {
          try {
            proof = settle(kernel, opened.goal, {
              using: opened.rules, assumptions: current.assumptions, facts: opened.facts, visibility, fuel: 1_000,
              ground: defaultGroundRules(kernel, line.number, scope),
            });
          } catch {}
        }
        if (proof) { close(line, opened.lift(proof)); continue; }
        const direct = quantified();
        if (direct) { close(line, direct); continue; }
        try { proof = proveFirstOrder(kernel, opened.goal, current.assumptions, opened.facts); } catch {}
        if (!proof) throw unproved();
        close(line, opened.lift(proof));
        continue;
      }
    }
    const congruenceName = ["congruence", "cc"].find(name => command.startsWith(name) && !/\w/u.test(command[name.length] ?? ""));
    const congruenceRest = congruenceName ? command.slice(congruenceName.length).trim() : undefined;
    const congruence = congruenceRest === undefined ? null : !congruenceRest ? [command, undefined]
      : bracketed(congruenceRest, "[") !== undefined ? [command, bracketed(congruenceRest, "[")] : null;
    if (congruence) {
      const guards = openedGuardFacts(kernel, current.assumptions, current.locals.values(), visibility);
      if (congruence[1] === undefined) {
        close(line, proveCongruence(kernel, current.goal, current.assumptions,
          [...[...current.locals.values()].map(item => item.proof), ...guards.map(item => item.proof)]));
        continue;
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
      continue;
    }
    const witness = (step.head === "witness" || step.head === "use") && step.rest ? [command, step.rest] : null;
    if (witness) {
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
      continue;
    }
    if (command === "assumption") {
      const local = [...current.locals.values()].find(item => formulaEquals(item.formula, current.goal));
      const formula = current.assumptions.find(item => formulaEquals(item, current.goal));
      const opened = local || formula ? undefined
        : openedGuardFacts(kernel, current.assumptions, current.locals.values(), visibility).find(item => formulaEquals(item.formula, current.goal));
      if (!local && !formula && !opened) throw new SurfaceError(line.number, `no assumption proves ${formatFormula(current.goal)}`);
      close(line, local?.proof ?? opened?.proof ?? assume(formula!));
      continue;
    }
    // `change P` replaces the goal by P, and `change P at h` restates the
    // fact h as P, when the two differ only through definitions and the
    // fields of structures: the bridges `exact` uses, checked once here.
    const changedAt = step.head === "change" ? splitAtWord(step.rest, "at") : undefined;
    const change = step.head !== "change" || !step.rest ? null
      : changedAt?.before && isIdentifier(changedAt.after) ? [command, changedAt.before, changedAt.after] : [command, step.rest, undefined];
    if (change) {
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
        continue;
      }
      const hypothesis = [...current.assumptions, stated];
      const lifted = formulaEquals(stated, current.goal) ? assume(stated)
        : bridgeDefinition(kernel, scope, line.number, assume(stated), stated, current.goal, hypothesis, current.locals);
      if (!lifted) {
        throw new SurfaceError(line.number, `change cannot replace the goal ${formatFormula(current.goal)} by ${formatFormula(stated)}; ` +
          "the two must differ only through definitions and the fields of structures");
      }
      replaceWith(line, [{ goal: stated }], ([proof]) => impElim(impIntro(stated, lifted), proof!));
      continue;
    }
    const symmTarget = step.head === "symm" ? splitAtFirstWord(step.rest, "at") : undefined;
    const symmAt = symmTarget && !symmTarget.before && isIdentifier(symmTarget.after) ? [command, symmTarget.after] : null;
    if (symmAt) {
      const name = symmAt[1]!;
      const local = current.locals.get(name);
      if (!local) throw new SurfaceError(line.number, `unknown local proof ${name}`);
      if (local.formula.tag !== "eq") throw new SurfaceError(line.number, `symm at ${name} requires an equality`);
      const proof = symm(local.proof);
      current.locals.set(name, { proof, formula: eq(local.formula.right, local.formula.left) });
      continue;
    }
    if (command === "symm") {
      if (current.goal.tag !== "eq") throw new SurfaceError(line.number, "symm requires an equality goal");
      replaceWith(line, [{ goal: eq(current.goal.right, current.goal.left) }], ([proof]) => symm(proof!));
      continue;
    }
    if (command === "reflexivity" || command === "rfl") {
      if (current.goal.tag !== "eq") throw new SurfaceError(line.number, "reflexivity requires an equality goal");
      close(line, refl(current.goal.left));
      continue;
    }
    if (command === "compute") {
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
          continue;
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
        continue;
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
      continue;
    }
    const linearCombination = step.head === "linear_combination" && step.rest ? [command, step.rest] : null;
    if (linearCombination) {
      if (current.goal.tag !== "eq") throw new SurfaceError(line.number, "linear_combination requires an equality goal");
      const expression = linearCombination[1]!.trim();
      const pieces = linearCombinationPieces(expression, line.number);
      if (pieces.length === 0) throw new SurfaceError(line.number, "linear_combination requires at least one equality");
      const facts = [...current.locals.values()].map(item => item.proof);
      // Resolve the carrier from the goal and the named equations.
      // All algebra below produces congruence and ring-law proofs.
      const equationTerms = pieces.flatMap(piece => {
        const match = /^(?:(.+?)\s*\*\s*)?([\p{L}_][\p{L}\p{M}\p{N}_']*)$/u.exec(piece.text);
        const local = match && current.locals.get(match[2]!);
        return local?.formula.tag === "eq" ? [local.formula.left, local.formula.right] : [];
      });
      const ringSession = prepareCommutativeRing(kernel, [current.goal.left, current.goal.right, ...equationTerms],
        current.assumptions, facts, scope, line.number, { ...defaultRingOptions, nonzero: numeralNonzeroProver(kernel, current, line, scope) });
      if (ringSession) {
        const ops = ringSession.operations;
        const plus = (a: Term, b: Term) => app(ops.call2, ops.add, a, b);
        const minus = (a: Term) => app(ops.call1, ops.neg, a);
        const scaled = pieces.map(piece => {
          const match = /^(?:(.+?)\s*\*\s*)?([\p{L}_][\p{L}\p{M}\p{N}_']*)$/u.exec(piece.text);
          if (!match) throw new SurfaceError(line.number, `malformed linear combination term ${piece.text}`);
          const local = current.locals.get(match[2]!);
          if (!local) throw new SurfaceError(line.number, `unknown local proof ${match[2]}`);
          if (local.formula.tag !== "eq") throw new SurfaceError(line.number, `linear combination term ${match[2]} is not an equality`);
          let proof = piece.negative ? symm(local.proof) : local.proof;
          if (match[1]) {
            // A coefficient is read as the goal is; a bare numeral is the
            // carrier's, as `(2:R)` is, and a coefficient the notation in
            // scope cannot type is read in the selected ring.
            let parsed: Term;
            try { parsed = parseTerm(match[1].trim(), kernel, variables, line.number, scope); }
            catch (error) {
              if (!(error instanceof SurfaceError)) throw error;
              parsed = parseTerm(match[1].trim(), kernel, variables, line.number,
                { ...scope, rings: [ringSession.ring], ringAliases: scope.ringAliases ?? scope.rings ?? [] });
            }
            // A numeral under the ring's own operations is the ring's too:
            // (-1) is the opposite of the ring's one, and R[2] stays as
            // written.
            const ringCoefficient = (term: Term): Term => {
              if (term.tag === "app" && naturalValue(term) === undefined && (
                  (term.fn === ops.call2 && term.args.length === 3 &&
                    [ops.add, ops.mul].some(operation => termEquals(operation, term.args[0]!))) ||
                  (term.fn === ops.call1 && term.args.length === 2 && termEquals(ops.neg, term.args[0]!))))
                return app(term.fn, term.args[0]!, ...term.args.slice(1).map(ringCoefficient));
              return ringNumeral(kernel, scope, term, ringSession.ring, line.number);
            };
            const coefficient = ringCoefficient(parsed);
            proof = congr(ops.call2, refl(ops.mul), refl(coefficient), proof);
          }
          return proof;
        });
        const combined = scaled.reduce((a, b) => congr(ops.call2, refl(ops.add), a, b));
        const equation = kernel.checkProof(combined, current.assumptions);
        if (equation.tag !== "eq") throw new SurfaceError(line.number, "internal linear combination is not an equality");
        let closed = closeByRingCombination(kernel, ringSession, current.goal.left, current.goal.right, combined, current.assumptions);
        if (!closed) {
          // The sides may differ by the inverses of numeral literals that
          // division introduced; the cancellation laws join the combination.
          const corrected = plus(current.goal.right, plus(equation.left, minus(equation.right)));
          const inverse = numeralInverseCombination(kernel, ringSession, current.assumptions, current.goal.left, corrected);
          if (inverse) {
            closed = closeByRingCombination(kernel, ringSession, current.goal.left, current.goal.right,
              congr(ops.call2, refl(ops.add), combined, inverse), current.assumptions);
          }
        }
        if (!closed) throw new SurfaceError(line.number, "linear_combination does not normalize to the current goal");
        close(line, closed);
        continue;
      }
      const scaled: Proof[] = pieces.map(piece => {
        const match = /^(?:(.+?)\s*\*\s*)?([\p{L}_][\p{L}\p{M}\p{N}_']*)$/u.exec(piece.text);
        if (!match) throw new SurfaceError(line.number, `malformed linear combination term ${piece.text}`);
        const local = current.locals.get(match[2]!);
        if (!local) throw new SurfaceError(line.number, `unknown local proof ${match[2]}`);
        if (local.formula.tag !== "eq") throw new SurfaceError(line.number, `linear combination term ${match[2]} is not an equality`);
        const equality = piece.negative ? symm(local.proof) : local.proof;
        if (!match[1]) return equality;
        const coefficient = parseTerm(match[1].trim(), kernel, variables, line.number, scope);
        const presentation = naturalLinearArithmeticPresentation(kernel, line.number, scope);
        return congr(presentation.mul, refl(coefficient), equality);
      });
      const presentation = naturalLinearArithmeticPresentation(kernel, line.number, scope);
      const combined = scaled.reduce((left, right) => congr(presentation.add, left, right));
      const combinedFormula = kernel.checkProof(combined, current.assumptions);
      if (combinedFormula.tag !== "eq") throw new SurfaceError(line.number, "internal linear combination did not produce an equality");
      const polynomialRefinements = prepareRefinementProver(kernel, current.assumptions,
        arithmeticTypingFacts(current.locals), visibility);
      const combinedLeft = normalizeNaturalSemiring(kernel, combinedFormula.left, line.number, scope, current.assumptions, polynomialRefinements);
      const combinedRight = normalizeNaturalSemiring(kernel, combinedFormula.right, line.number, scope, current.assumptions, polynomialRefinements);
      const goalLeft = normalizeNaturalSemiring(kernel, current.goal.left, line.number, scope, current.assumptions, polynomialRefinements);
      const goalRight = normalizeNaturalSemiring(kernel, current.goal.right, line.number, scope, current.assumptions, polynomialRefinements);
      const normalizedCombination = calc(symm(combinedLeft.proof), combined, combinedRight.proof);
      if (termEquals(combinedLeft.term, goalLeft.term) && termEquals(combinedRight.term, goalRight.term)) {
        close(line, calc(goalLeft.proof, normalizedCombination, symm(goalRight.proof)));
        continue;
      }
      if (termEquals(combinedLeft.term, goalRight.term) && termEquals(combinedRight.term, goalLeft.term)) {
        close(line, calc(goalLeft.proof, symm(normalizedCombination), symm(goalRight.proof)));
        continue;
      }
      const monomialKey = (item: SemiringMonomial): string => item.factors.map(termCanonical).join("\u0000");
      const subtract = (whole: readonly SemiringMonomial[], part: readonly SemiringMonomial[]): SemiringMonomial[] | undefined => {
        const remainder = [...whole];
        for (const item of part) {
          const index = remainder.findIndex(candidate => monomialKey(candidate) === monomialKey(item));
          if (index < 0) return undefined;
          remainder.splice(index, 1);
        }
        return remainder;
      };
      const leftCommon = subtract(combinedLeft.monomials, goalLeft.monomials);
      const rightCommon = subtract(combinedRight.monomials, goalRight.monomials);
      if (leftCommon && rightCommon && leftCommon.length > 0 && leftCommon.length === rightCommon.length &&
          leftCommon.every((item, index) => monomialKey(item) === monomialKey(rightCommon[index]!))) {
        const productTerm = (factors: readonly Term[]): Term => factors.slice(0, -1).reduceRight<Term>(
          (tail, head) => app(presentation.mul, head, tail), factors.at(-1)!,
        );
        const commonTerms = leftCommon.map(item => productTerm(item.factors));
        const commonTerm = commonTerms.slice(0, -1).reduceRight<Term>(
          (tail, head) => app(presentation.add, head, tail), commonTerms.at(-1)!,
        );
        const augmentedLeft = app(presentation.add, commonTerm, goalLeft.term);
        const augmentedRight = app(presentation.add, commonTerm, goalRight.term);
        const augmentedLeftNormal = normalizeNaturalSemiring(kernel, augmentedLeft, line.number, scope, current.assumptions, polynomialRefinements);
        const augmentedRightNormal = normalizeNaturalSemiring(kernel, augmentedRight, line.number, scope, current.assumptions, polynomialRefinements);
        if (termEquals(augmentedLeftNormal.term, combinedLeft.term) &&
            termEquals(augmentedRightNormal.term, combinedRight.term)) {
          const augmentedEquality = calc(
            augmentedLeftNormal.proof, normalizedCombination, symm(augmentedRightNormal.proof),
          );
          const facts = [...current.locals.values()].map(item => item.proof);
          const refinements = prepareRefinementProver(kernel, current.assumptions, facts, visibility);
          let cancellation = at(
            resolveProof(kernel, "Grace.Cumulus.Nat.Core.add.left_cancel", line.number, scope),
            goalLeft.term, goalRight.term, commonTerm,
          );
          while (true) {
            const formula = kernel.checkProof(cancellation, current.assumptions);
            if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length !== 1) break;
            const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
            if (!evidence) throw new SurfaceError(line.number, `linear_combination could not establish ${formatFormula(formula.left)}`);
            cancellation = impElim(cancellation, evidence);
          }
          close(line, calc(goalLeft.proof, impElim(cancellation, augmentedEquality), symm(goalRight.proof)));
          continue;
        }
      }
      throw new SurfaceError(line.number, "linear_combination does not normalize to the current goal");
    }
    // `ring [h₁, …]` closes a natural-number equation using the named
    // equations as rewrite rules modulo the semiring axioms: a side is
    // normalized, a quotient monomial times a rule's normalized left side
    // that fits inside the normal form is exposed by ring and replaced by
    // the rule's right side, and this repeats until the sides agree by ring.
    // The ring tactics read the conjuncts of memberships in set-builders as
    // the arithmetic ones do: f ∈ functionSpace(X, B) gives f : X → B, so
    // that ring places f(x) in B.
    if (["ring", "field", "field_simp", "linear_combination"].some(name => command.startsWith(name) && !/\w/u.test(command[name.length] ?? ""))) {
      const known = new Set([...current.locals.values()].map(item => formulaCanonical(item.formula)));
      openedMembershipFacts(kernel, scope, line.number, current.locals, current.assumptions)
        .forEach((fact, index) => {
          if (known.has(formulaCanonical(fact.formula))) return;
          known.add(formulaCanonical(fact.formula));
          let name = `__memberFact${index}`;
          while (current.locals.has(name)) name += "'";
          current.locals.set(name, fact);
        });
    }
    const ringRules = afterHead(command, "ring");
    const ringWith = ringRules?.startsWith("[") && ringRules.endsWith("]") ? [command, ringRules.slice(1, -1)] : null;
    if (ringWith) {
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
      continue;
    }
    const ringNormalTarget = step.head === "ring_nf" && step.rest ? splitAtFirstWord(step.rest, "at") : undefined;
    const ringNormalForm = step.head !== "ring_nf" ? null : !step.rest ? [command, undefined]
      : ringNormalTarget && !ringNormalTarget.before && isIdentifier(ringNormalTarget.after) ? [command, ringNormalTarget.after] : null;
    if (ringNormalForm) {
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
          continue;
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
        continue;
      }
      if (current.goal.tag === "eq") {
        const generic = normalizeTerms([current.goal.left, current.goal.right]);
        const left = generic?.[0] ?? normalizeNaturalSemiring(kernel, current.goal.left, line.number, scope, current.assumptions, polynomialRefinements);
        const right = generic?.[1] ?? normalizeNaturalSemiring(kernel, current.goal.right, line.number, scope, current.assumptions, polynomialRefinements);
        // Sides with the same normal form close the goal outright.
        if (termEquals(left.term, right.term)) { close(line, calc(left.proof, symm(right.proof))); continue; }
        replaceWith(line, [{ goal: eq(left.term, right.term) }], ([proof]) =>
          calc(left.proof, proof!, symm(right.proof)));
        continue;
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
      continue;
    }
    // `ring (monomials := N)` raises the normalizer's expansion budget for
    // one call; the default keeps routine identities cheap.
    // `field` is `ring`, which clears denominators proved nonzero.
    if (command === "field" || command === "field_simp") command = "ring";
    const ringOptionText = afterHead(command, "ring");
    const ringOptionEnd = ringOptionText?.startsWith("(") && /\s/u.test(command[4] ?? "") ? closingBracket(ringOptionText, 0) : -1;
    const ringOption = ringOptionEnd > 0 ? splitAtToken(ringOptionText!.slice(1, ringOptionEnd), ":=") : undefined;
    const ringConfig = ringOption?.before === "monomials" && /^\d+$/u.test(ringOption.after)
      ? [command, ringOption.after, ringOptionText!.slice(ringOptionEnd + 1)] : null;
    const ringOptions: RingOptions = ringConfig ? { monomials: Number(ringConfig[1]) } : defaultRingOptions;
    if (ringConfig) command = "ring" + ringConfig[2]!;
    const ringStep = tacticStep(command);
    const ringTarget = ringStep.head === "ring" && ringStep.rest ? splitAtFirstWord(ringStep.rest, "at") : undefined;
    const ring = ringStep.head !== "ring" ? null : !ringStep.rest ? [command, undefined]
      : ringTarget && !ringTarget.before && isIdentifier(ringTarget.after) ? [command, ringTarget.after] : null;
    if (ring) {
      if (!ring[1] && current.goal.tag === "eq") {
        const session = prepareCommutativeRing(kernel, [current.goal.left, current.goal.right],
          current.assumptions, [...current.locals.values()].map(item => item.proof), scope, line.number,
          { ...ringOptions, nonzero: numeralNonzeroProver(kernel, current, line, scope) });
        const generic = session?.normalize([current.goal.left, current.goal.right]);
        if (generic) {
          if (termEquals(generic[0]!.term, generic[1]!.term)) {
            close(line, calc(generic[0]!.proof, symm(generic[1]!.proof)));
            continue;
          }
          // Sides that differ by the inverses of numeral literals, x / 2 +
          // x / 2 against x, meet through the cancellation laws k * k⁻¹ = 1.
          const inverse = numeralInverseCombination(kernel, session!, current.assumptions, current.goal.left, current.goal.right);
          const cancelled = inverse && closeByRingCombination(kernel, session!, current.goal.left, current.goal.right, inverse, current.assumptions);
          if (cancelled) { close(line, cancelled); continue; }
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
            if (cleared.proof) { close(line, cleared.proof); continue; }
            throw new SurfaceError(line.number, `the two ring polynomials have different normal forms${
              cleared.note ?? quotientAtomNote(kernel, current.goal, scope)}`);
          }
          close(line, calc(generic[0]!.proof, matched, symm(generic[1]!.proof)));
          continue;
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
        continue;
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
        continue;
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
      if (closedFromEquality) continue;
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
      continue;
    }
    // The facts the `arith` registrations give for the terms in play, 0 < n!
    // or 1 < p from Prime(p), join the context of the arithmetic tactics.
    if (["arith", "linarith", "nlinarith", "omega"].includes(command)) {
      // So do the conjuncts of memberships in set-builders: ε ∈ ℝ⁺ gives
      // ε ∈ ℝ and 0 < ε.
      const known = new Set([...current.locals.values()].map(item => formulaCanonical(item.formula)));
      openedMembershipFacts(kernel, scope, line.number, current.locals, current.assumptions)
        .forEach((fact, index) => {
          if (known.has(formulaCanonical(fact.formula))) return;
          known.add(formulaCanonical(fact.formula));
          let name = `__memberFact${index}`;
          while (current.locals.has(name)) name += "'";
          current.locals.set(name, fact);
        });
      registeredArithmeticFacts(kernel, scope, current.goal, current.locals, current.assumptions, visibility)
        .forEach((fact, index) => {
          let name = `__arithFact${index}`;
          while (current.locals.has(name)) name += "'";
          current.locals.set(name, fact);
        });
    }
    // arith on ⊥ refutes the local comparisons: it proves 0 < 0 from them
    // and closes with irreflexivity.
    // `arith` on a disequality introduces it and refutes; on a conjunction it
    // splits and settles each conjunct, so a list of index inequalities is
    // one line. `linarith` treats a disequality the same way; its real and
    // rational procedures already refute a ⊥ goal from an equation.
    const disequality = current.goal.tag === "imp" && current.goal.right.tag === "bottom" &&
      current.goal.left.tag === "eq";
    if ((command === "arith" && (current.goal.tag === "and" || (current.goal.tag === "imp" && current.goal.right.tag === "bottom"))) ||
        (command === "linarith" && disequality)) {
      const script = current.goal.tag === "and"
        ? ["constructor", ". arith", ". arith"]
        : ["intro __arithNegated", command];
      const scriptLines = script.map(text => ({ number: line.number, text, indent: line.indent + 2 })).flatMap(splitTacticLine);
      const nested = elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
        { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!;
      close(line, nested.proof);
      continue;
    }
    // `linarith` on ⊥ is arith's refutation when no hypothesis compares in
    // an ordered structure, where its own real, rational and ordered-ring
    // procedures apply; those facts are `relates` atoms.
    const naturalContext = (): boolean => ![...current.locals.values()].some(item =>
      item.formula.tag === "pred" && item.formula.pred === "relates") &&
      !current.assumptions.some(item => item.tag === "pred" && item.pred === "relates");
    // On any other goal, arith first tries the goal itself and then, when
    // that fails, refutes the hypotheses: contradictory bounds close any goal.
    // `linarith` on a natural bound in a natural context does the same.
    const naturalBoundGoal = (): boolean => {
      if (current.goal.tag !== "pred" || current.goal.args.length !== 2) return false;
      const presentation = naturalLinearArithmeticPresentation(kernel, line.number, scope);
      return current.goal.pred === presentation.less || current.goal.pred === presentation.lessEqual;
    };
    if ((command === "arith" || (command === "linarith" && naturalContext() && naturalBoundGoal())) && current.goal.tag !== "bottom") {
      const attempt = (script: readonly string[]): Proof => elaborateTacticTheorem(kernel, "", [], [], [], current.goal,
        script.map(text => ({ number: line.number, text, indent: line.indent + 2 })).flatMap(splitTacticLine), scope,
        { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!.proof;
      let direct: unknown;
      try { close(line, attempt(["__arith_direct"])); continue; }
      catch (error) { if (!(error instanceof SurfaceError)) throw error; direct = error; }
      // The denied goal stays in the context, so its atoms select the
      // disequalities the refutation may split on.
      try { close(line, attempt(["by_contra __arithDenied", "arith"])); continue; }
      catch (error) { if (!(error instanceof SurfaceError)) throw error; throw direct; }
    }
    // `__arith_refuteN` is the refutation beneath N further disequality
    // splits; `arith` and `linarith` on ⊥ start with three.
    const refuting = /^__arith_refute(\d)$/.exec(command);
    const splitBudget = refuting ? Number(refuting[1]) : 3;
    if ((command === "arith" || refuting || (command === "linarith" && naturalContext())) && current.goal.tag === "bottom") {
      // An equation between distinct literals, `1 = 0`, refutes by itself,
      // without the order theory.
      const refuted = refuteLiteralEquation(kernel, [
        ...current.locals.values(),
        ...current.assumptions.map(formula => ({ formula, proof: assume(formula) })),
      ]);
      if (refuted) { close(line, refuted); continue; }
      const irreflexive = resolveOptional("Less.irreflexive", scope, candidate => kernel.theorems.has(candidate));
      if (!irreflexive && command !== "linarith") {
        throw new SurfaceError(line.number, "arith on a ⊥ goal needs Less.irreflexive; import Grace.Cumulus.Nat.Order");
      }
      if (irreflexive) {
        // The bound 0 < 0 is sought by the linear procedure alone: the
        // general `arith` on it would refute the hypotheses again through
        // this very path.
        const scriptLines = [
          { number: line.number, text: "have __arithRefuted : 0 < 0 by __arith_direct", indent: line.indent + 2 },
          { number: line.number, text: "exact Less.irreflexive at 0 with *, __arithRefuted", indent: line.indent + 2 },
        ].flatMap(splitTacticLine);
        const refute = (): Proof => elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
          { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!.proof;
        // When the bounds alone are consistent, a disequality `a ≠ b`
        // between atoms of the comparison facts is a case split
        // `a < b ∨ a = b ∨ b < a` by trichotomy, the middle case closed by
        // the disequality and the others refuted beneath it; at most three
        // such splits nest, and only disequalities whose sides are literals
        // or atoms of the bounds take part.
        const refuteOrSplit = (): Proof => {
          try { return refute(); }
          catch (error) {
            if (!(error instanceof SurfaceError) || splitBudget === 0) throw error;
            const split = arithDisequalitySplit(kernel, current, line, scope, visibility, splitBudget - 1);
            if (!split) throw error;
            return split;
          }
        };
        // linarith keeps its own procedures: an equation of real literals,
        // 2 = 0, is refuted below when the natural refutation finds nothing;
        // arith reaches the same procedures through linarith, so a real
        // disequality `(4:R) ≠ 0` closes by arith as it does by linarith.
        let naturalFailure: SurfaceError | undefined;
        try { close(line, refuteOrSplit()); continue; }
        catch (error) { if (!(error instanceof SurfaceError)) throw error; naturalFailure = error; }
        if (command !== "linarith") {
          const scriptLines = [{ number: line.number, text: "linarith", indent: line.indent + 2 }].flatMap(splitTacticLine);
          let nested: Proof | undefined;
          try {
            nested = elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
              { assumptions: current.assumptions, locals: current.locals, variables: current.variables })?.proof;
          } catch (error) { if (!(error instanceof SurfaceError)) throw error; }
          if (!nested) throw naturalFailure;
          close(line, nested);
          continue;
        }
      }
    }
    if (command === "arith" || command === "__arith_direct" || command === "linarith" || command === "omega") {
      const refinementFacts = [
        ...arithmeticTypingFacts(current.locals),
        ...orderTypingFacts(kernel, current.locals, current.assumptions, visibility, scope),
      ];
      const refinements = prepareRefinementProver(kernel, current.assumptions, refinementFacts, visibility);
      const outerRefinements = refinements;
      // The atoms a failed real call could not place in ℝ, which its error names.
      let unplacedReal: (() => Term[]) | undefined;
      // Real linear arithmetic: Fourier-Motzkin elimination over the local
      // comparisons, emitted as a certificate of checked order laws and one
      // ring identity. Falls through to the other presentations when the
      // goal is not a real comparison or the facts do not entail it linearly.
      if (command === "linarith") {
        const realPredicate = resolveOptional("Real", scope, candidate => kernel.predicates.has(candidate));
        const lessName = resolveOptional("realLess", scope, candidate => kernel.functions.has(candidate));
        const leName = resolveOptional("realLe", scope, candidate => kernel.functions.has(candidate));
        if (realPredicate && lessName && leName) {
          const symbol = (name: string): string | undefined =>
            resolveOptional(name, scope, candidate => kernel.functions.has(candidate));
          const extraAssumptions: Formula[] = [];
          const activeAssumptions = (): Formula[] => [...current.assumptions, ...extraAssumptions];
          const dischargeReal = (proof: Proof): Proof | undefined => {
            let result = proof;
            while (true) {
              const formula = kernel.checkProof(result, activeAssumptions());
              if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length !== 1 ||
                  !formula.left.pred.endsWith(".Real")) return result;
              const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
              if (!evidence) return undefined;
              result = impElim(result, evidence);
            }
          };
          const rule = (name: string, terms: readonly Term[], premises: readonly Proof[]): Proof | undefined => {
            const resolved = resolveOptional(name, scope, candidate => kernel.theorems.has(candidate));
            if (!resolved) return undefined;
            try {
              let proof: Proof | undefined = at(theorem(resolved), ...terms);
              for (const premise of premises) {
                proof = dischargeReal(proof);
                if (!proof) return undefined;
                proof = impElim(proof, premise);
              }
              return dischargeReal(proof);
            } catch { return undefined; }
          };
          const localProofs = [...current.locals.values()].map(item => item.proof);
          const session = (terms: readonly Term[]): ReturnType<typeof prepareCommutativeRing> => {
            try { return prepareCommutativeRing(kernel, terms, current.assumptions, localProofs, scope, line.number); }
            catch { return undefined; }
          };
          const realAddName = symbol("realAdd");
          const realNegName = symbol("realNeg");
          const realZeroName = symbol("realZero");
          const realOneName = symbol("realOne");
          const realMulName = symbol("realMul");
          const realDivName = symbol("realDiv");
          const realInvName = symbol("realInvValue");
          const call2Name = symbol("call2") ?? [...kernel.functions.keys()].find(candidate => candidate.endsWith(".Algebra.call2"));
          const realNumeral = (term: Term): bigint | undefined => {
            const template = (visibleInfixNotationGroups(kernel, scope, line.number, "function", "numeral").get("_") ?? [])
              .find(item => item.operandType === realPredicate);
            if (template && term.tag === "app" && term.fn === template.target) {
              const leading = template.leadingArguments ?? [];
              if (term.args.length === leading.length + 1 && leading.every((arg, i) => termEquals(arg, term.args[i]!))) {
                const value = naturalValue(term.args.at(-1)!);
                if (value !== undefined) return value;
              }
            }
            return realAddName && realZeroName && realOneName
              ? ringNumeralValue(term, { add: app(realAddName), zero: app(realZeroName), one: app(realOneName) })
              : undefined;
          };
          const ringEquality = (left: Term, right: Term): Proof | undefined => {
            const ring = session([left, right]);
            if (!ring) return undefined;
            try {
              const normalized = ring.normalize([left, right]);
              if (!normalized || !termEquals(normalized[0]!.term, normalized[1]!.term)) return undefined;
              return calc(normalized[0]!.proof, symm(normalized[1]!.proof));
            } catch { return undefined; }
          };
          // t / k for a numeral k ≠ 0: t = k * (t / k), from t / k = t * inv(k)
          // (realDiv.eq_mul_inv) and k * inv(k) = 1 (realInvValue.mul_right
          // under k ≠ 0, which 0 < k gives through irreflexivity), with the
          // ring normalizer rearranging the products.
          const quotient = realDivName && realInvName && realMulName && realZeroName && realOneName && call2Name ? {
            parse: (term: Term) => {
              if (term.tag !== "app" || term.fn !== call2Name || term.args.length !== 3 ||
                  !termEquals(term.args[0]!, app(realDivName))) return undefined;
              const value = realNumeral(term.args[2]!);
              return value !== undefined && value !== 0n ? { numerator: term.args[1]!, divisor: term.args[2]! } : undefined;
            },
            identity: (numerator: Term, divisor: Term, quotientTerm: Term, positive: Proof): Proof | undefined => {
              const zero = app(realZeroName);
              const times = (a: Term, b: Term): Term => app(call2Name, app(realMulName), a, b);
              const trace = (message: string): undefined => {
                if (typeof process !== "undefined" && process.env?.G17_LINARITH_DEBUG) console.error(`[linarith] quotient: ${message}`);
                return undefined;
              };
              const unfolded = rule("realDiv.eq_mul_inv", [numerator, divisor], []);
              if (!unfolded) return trace("realDiv.eq_mul_inv");
              const equalZero = eq(divisor, zero);
              let variable = "__linarithDivisor";
              while (freeTermVariables(divisor).has(variable)) variable += "_";
              const atZero = eqElim(assume(equalZero), variable, pred("relates", app(lessName), zero, v(variable)), positive);
              // k = 0 is assumed while 0 < 0 is derived from it, and discharged.
              extraAssumptions.push(equalZero);
              const absurd = rule("realLess.not_self", [zero], [atZero]);
              const inverse = absurd && rule("realInvValue.mul_right", [divisor], [impIntro(equalZero, absurd)]);
              extraAssumptions.splice(extraAssumptions.lastIndexOf(equalZero), 1);
              if (!absurd) return trace("realLess.not_self");
              if (!inverse) return trace("realInvValue.mul_right");
              const inverseTerm = app(realInvName, divisor);
              const scaled = congr(call2Name, refl(app(realMulName)), refl(divisor), unfolded);
              const rearranged = ringEquality(times(divisor, times(numerator, inverseTerm)), times(numerator, times(divisor, inverseTerm)));
              const cancelled = congr(call2Name, refl(app(realMulName)), refl(numerator), inverse);
              const unit = ringEquality(times(numerator, app(realOneName)), numerator);
              if (!rearranged) return trace("rearrangement");
              if (!unit) return trace("unit");
              try {
                const proof = symm(calc(scaled, rearranged, cancelled, unit));
                const actual = kernel.checkProof(proof, activeAssumptions());
                return formulaEquals(actual, eq(numerator, times(divisor, quotientTerm))) ? proof
                  : trace(`proves ${formatFormula(actual)}`);
              } catch (error) { return trace(error instanceof Error ? error.message : String(error)); }
            },
          } : undefined;
          const realContext: RealLinearArithmeticContext = {
            goal: current.goal,
            facts: [...current.locals.values()].map(item => ({ formula: item.formula, proof: item.proof })),
            symbols: { add: symbol("realAddValue"), sub: symbol("realSubValue"), neg: symbol("realNegValue"),
              zero: symbol("realZero"), one: symbol("realOne"),
              call2: symbol("call2") ?? [...kernel.functions.keys()].find(candidate => candidate.endsWith(".Algebra.call2")),
              addGraph: realAddName ? app(realAddName) : undefined,
              negGraph: realNegName ? app(realNegName) : undefined,
              mul: symbol("realMulValue"), mulGraph: realMulName ? app(realMulName) : undefined,
              pow: resolveOptional("realPow", scope, candidate => kernel.functions.get(candidate) === 2) },
            // A numeral k of ℝ is k ones: the real numeral function declared by
            // a numeral template, or the ring embedding ringNat itself.
            numeral: term => {
              const template = (visibleInfixNotationGroups(kernel, scope, line.number, "function", "numeral").get("_") ?? [])
                .find(item => item.operandType === realPredicate);
              if (template && term.tag === "app" && term.fn === template.target) {
                const leading = template.leadingArguments ?? [];
                if (term.args.length === leading.length + 1 && leading.every((arg, i) => termEquals(arg, term.args[i]!))) {
                  const value = naturalValue(term.args.at(-1)!);
                  if (value !== undefined) return value;
                }
              }
              return realAddName && realZeroName && realOneName
                ? ringNumeralValue(term, { add: app(realAddName), zero: app(realZeroName), one: app(realOneName) })
                : undefined;
            },
            graphs: { less: app(lessName), le: app(leName) },
            rule,
            theoremFact: name => {
              const resolved = resolveOptional(name, scope, candidate => kernel.theorems.has(candidate));
              return resolved ? theorem(resolved) : undefined;
            },
            isReal: term => refinements.prove(term, realPredicate) !== undefined,
            ringEquality,
            quotient,
            check: proof => kernel.checkProof(proof, activeAssumptions()),
            extraAssumptions,
          };
          // |t| is read through its bounds t ≤ |t|, -t ≤ |t|, 0 ≤ |t|, and,
          // when they do not suffice, by cases on the sign of t, |t| = t or
          // |t| = -t: each step a checked instance of the absolute value's laws.
          // min(a, b) and max(a, b) are read the same way: their bounds
          // min(a, b) ≤ a, min(a, b) ≤ b, and the cases a ≤ b or not.
          const absName = resolveOptional("abs", scope, candidate => kernel.functions.get(candidate) === 1 &&
            candidate.endsWith(".AbsoluteValue.abs"));
          const minName = resolveOptional("min", scope, candidate => kernel.functions.get(candidate) === 2 &&
            candidate.endsWith(".Real.MinMax.min"));
          const maxName = resolveOptional("max", scope, candidate => kernel.functions.get(candidate) === 2 &&
            candidate.endsWith(".Real.MinMax.max"));
          const zeroTerm = symbol("realZero") ? app(symbol("realZero")!) : undefined;
          interface Piecewise { readonly kind: "abs" | "min" | "max"; readonly args: readonly Term[] }
          const piecewiseAtoms = (): Piecewise[] => {
            const atoms: Piecewise[] = [];
            const visit = (term: Term): void => {
              if (term.tag !== "app") return;
              term.args.forEach(visit);
              const kind = term.fn === absName && term.args.length === 1 ? "abs"
                : term.fn === minName && term.args.length === 2 ? "min"
                : term.fn === maxName && term.args.length === 2 ? "max" : undefined;
              if (kind && !atoms.some(item => item.kind === kind && item.args.every((arg, i) => termEquals(arg, term.args[i]!))))
                atoms.push({ kind, args: term.args });
            };
            const visitFormula = (formula: Formula): void => {
              if (formula.tag === "eq") { visit(formula.left); visit(formula.right); }
              else if (formula.tag === "pred") formula.args.forEach(visit);
              else if (formula.tag === "imp" || formula.tag === "and" || formula.tag === "or" || formula.tag === "iff") { visitFormula(formula.left); visitFormula(formula.right); }
            };
            visitFormula(current.goal);
            realContext.facts.forEach(fact => visitFormula(fact.formula));
            return atoms;
          };
          const boundNames = { abs: ["abs.upper", "abs.upper_neg", "abs.nonnegative"],
            min: ["min.le_left", "min.le_right"], max: ["max.le_left", "max.le_right"] } as const;
          const piecewiseBounds = (atoms: readonly Piecewise[]): { formula: Formula; proof: Proof }[] =>
            atoms.flatMap(atom => boundNames[atom.kind].flatMap(name => {
              const proof = rule(name, [...atom.args], []);
              if (!proof) return [];
              try { return [{ formula: kernel.checkProof(proof, activeAssumptions()), proof }]; } catch { return []; }
            }));
          const absoluteCases = (): Proof | undefined => {
            if (!zeroTerm) return undefined;
            let atoms = piecewiseAtoms();
            // Too many to split on: keep the atoms of the goal and of the
            // facts that share an operand with it, so that abs(x - a) < δ
            // beside |f(x) + g(x) - …| < ε does not count against the bound.
            if (atoms.length > 4) {
              const arithmetic = new Set([absName, minName, maxName].filter(Boolean));
              const leaves = (term: Term, into: Set<string>): Set<string> => {
                if (term.tag === "app" && (arithmetic.has(term.fn) || shortName(term.fn) === "call2" || shortName(term.fn) === "call1" ||
                    /^(real|rational)(Add|Sub|Mul|Div|Neg|Inv)(Value)?$/u.test(shortName(term.fn)))) {
                  term.args.forEach(argument => leaves(argument, into));
                } else if (term.tag !== "nat" && freeTermVariables(term).size) into.add(termCanonical(term));
                return into;
              };
              const formulaLeaves = (formula: Formula, into: Set<string>): Set<string> => {
                if (formula.tag === "eq") { leaves(formula.left, into); leaves(formula.right, into); }
                else if (formula.tag === "pred") formula.args.forEach(argument => leaves(argument, into));
                else if (formula.tag === "imp" || formula.tag === "and" || formula.tag === "or" || formula.tag === "iff") {
                  formulaLeaves(formula.left, into); formulaLeaves(formula.right, into);
                }
                return into;
              };
              const goalLeaves = formulaLeaves(current.goal, new Set());
              const relevant = realContext.facts.filter(fact => [...formulaLeaves(fact.formula, new Set())].some(leaf => goalLeaves.has(leaf)));
              const inTerms = (formulas: readonly Formula[]): Piecewise[] => atoms.filter(atom => formulas.some(formula =>
                formulaLeaves(formula, new Set()).size && JSON.stringify(formula).includes(JSON.stringify(atom.args))));
              atoms = inTerms([current.goal, ...relevant.map(fact => fact.formula)]);
            }
            if (!atoms.length || atoms.length > 4) return undefined;
            const bounds = piecewiseBounds(atoms);
            const le = (a: Term, b: Term): Formula => pred("relates", app(leName), a, b);
            const attempt = (facts: readonly { formula: Formula; proof: Proof }[], remaining: readonly Piecewise[]): Proof | undefined => {
              const direct = proveRealLinearArithmetic({ ...realContext, facts });
              if (direct || !remaining.length) return direct;
              const [atom, ...rest] = remaining as [Piecewise, ...Piecewise[]];
              const branch = (assumption: Formula, equation: () => Proof | undefined): Proof | undefined => {
                extraAssumptions.push(assumption);
                try {
                  const law = equation();
                  if (!law) return undefined;
                  return attempt([...facts, { formula: kernel.checkProof(law, activeAssumptions()), proof: law }], rest);
                } catch { return undefined; } finally { extraAssumptions.splice(extraAssumptions.lastIndexOf(assumption), 1); }
              };
              if (atom.kind !== "abs") {
                const [a, b] = atom.args as [Term, Term];
                const ordered = le(a, b);
                const [whenLe, whenNot] = atom.kind === "min" ? ["min.of_le", "min.of_not_le"] : ["max.of_le", "max.of_not_le"];
                const first = branch(ordered, () => rule(whenLe, [a, b], [assume(ordered)]));
                if (!first) return undefined;
                const second = branch(not(ordered), () => rule(whenNot, [a, b], [assume(not(ordered))]));
                return second ? orElim(excludedMiddle(ordered), first, second) : undefined;
              }
              const term = atom.args[0]!;
              const nonpositive = le(term, zeroTerm);
              const negative = branch(nonpositive, () => rule("abs.of_nonpositive", [term], [assume(nonpositive)]));
              if (!negative) return undefined;
              const positive = branch(not(nonpositive), () => {
                const strict = rule("realLess.of_not_le", [term, zeroTerm], [assume(not(nonpositive))]);
                if (!strict) return undefined;
                const weak = proveRealLinearArithmetic({ ...realContext, goal: le(zeroTerm, term),
                  facts: [{ formula: kernel.checkProof(strict, activeAssumptions()), proof: strict }] });
                return weak ? rule("abs.of_nonnegative", [term], [weak]) : undefined;
              });
              return positive ? orElim(excludedMiddle(nonpositive), negative, positive) : undefined;
            };
            try {
              const proof = attempt([...realContext.facts, ...bounds], atoms);
              return proof && formulaEquals(kernel.checkProof(proof, current.assumptions), current.goal) ? proof : undefined;
            } catch { return undefined; }
          };
          // nlinarith: the products of the hypotheses, as Lean's: each
          // comparison a ≤ b or a < b, the negated goal among them, gives
          // 0 ≤ b - a, and every pair gives 0 ≤ (b - a) * (d - c).
          const withProducts = (): Proof | undefined => {
            const subName = symbol("realSubValue");
            if (!nonlinear || !subName || !zeroTerm) return undefined;
            const le = (a: Term, b: Term): Formula => pred("relates", app(leName), a, b);
            const parse = (formula: Formula): { left: Term; right: Term } | undefined =>
              formula.tag === "pred" && formula.pred === "relates" && formula.args.length === 3 &&
              (termEquals(formula.args[0]!, app(leName)) || termEquals(formula.args[0]!, app(lessName)))
                ? { left: formula.args[1]!, right: formula.args[2]! } : undefined;
            const goal = current.goal;
            const target = parse(goal);
            let negated: { formula: Formula; proof: Proof } | undefined;
            if (target) {
              const strict = goal.tag === "pred" && termEquals(goal.args[0]!, app(lessName));
              extraAssumptions.push(not(goal));
              const flipped = strict ? rule("realLe.of_not_less", [target.right, target.left], [assume(not(goal))])
                : rule("realLess.of_not_le", [target.left, target.right], [assume(not(goal))]);
              if (!flipped) { extraAssumptions.pop(); return undefined; }
              negated = { formula: kernel.checkProof(flipped, activeAssumptions()), proof: flipped };
            } else if (goal.tag !== "bottom") return undefined;
            try {
              // The bounds of |t|, min and max are comparisons too, after
              // the hypotheses; a strict pair gives a strict product.
              const bounds = piecewiseBounds(piecewiseAtoms());
              // Of an absolute value's bounds only 0 ≤ |t| is multiplied.
              const absUpper = (formula: Formula): boolean => formula.tag === "pred" && formula.args.length === 3 &&
                formula.args[2]!.tag === "app" && formula.args[2]!.fn === absName && !(zeroTerm && termEquals(formula.args[1]!, zeroTerm));
              const less = (a: Term, b: Term): Formula => pred("relates", app(lessName), a, b);
              const comparisons = [...realContext.facts, ...(negated ? [negated] : []),
                ...bounds.filter(bound => !absUpper(bound.formula))].flatMap(fact => {
                const parsed = parse(fact.formula);
                if (!parsed) return [];
                const difference = app(subName, parsed.right, parsed.left);
                const strict = termEquals((fact.formula as Extract<Formula, { tag: "pred" }>).args[0]!, app(lessName));
                const positive = strict ? proveRealLinearArithmetic({ ...realContext, goal: less(zeroTerm, difference), facts: [fact] }) : undefined;
                const nonnegative = proveRealLinearArithmetic({ ...realContext, goal: le(zeroTerm, difference), facts: [fact] });
                return nonnegative ? [{ difference, proof: nonnegative, positive }] : [];
              }).slice(0, 12);
              const products = comparisons.flatMap((first, index) => comparisons.slice(index).flatMap(second => {
                const proof = first.positive && second.positive
                  ? rule("realMulValue.positive", [first.difference, second.difference], [first.positive, second.positive])
                  : rule("realMulValue.nonnegative", [first.difference, second.difference], [first.proof, second.proof]);
                if (!proof) return [];
                try { return [{ formula: kernel.checkProof(proof, activeAssumptions()), proof }]; } catch { return []; }
              }));
              const facts = [...realContext.facts, ...(negated ? [negated] : []), ...bounds, ...products];
              const absurd = proveRealLinearArithmetic({ ...realContext, goal: bottom, facts });
              if (!absurd) return undefined;
              const proof = negated ? dne(goal, impIntro(not(goal), absurd)) : absurd;
              return formulaEquals(kernel.checkProof(proof, current.assumptions), goal) ? proof : undefined;
            } catch { return undefined; } finally { if (negated) extraAssumptions.pop(); }
          };
          const realProof = proveRealLinearArithmetic(realContext) ?? absoluteCases() ?? withProducts();
          if (realProof) { close(line, realProof); continue; }
          unplacedReal = () => unplacedRealAtoms(realContext, realComparisonSides(current.goal,
            [...current.locals.values()].map(item => item.formula), { less: app(lessName), le: app(leName) }));
        }
      }
      // Integer linear arithmetic: the elimination of the reals over the
      // order of ℤ, with the order laws of Grace.Cumulus.Int.Linarith. The
      // integers are discrete: a strict fact a < b also enters as
      // a + 1 ≤ b, and a comparison goal the facts do not give rationally
      // is argued by contradiction, its negation b < a read as b + 1 ≤ a.
      // omega runs the same core on each case of its splits.
      const integerCore = (): { prove: (goal: Formula, facts: readonly LocalProof[]) => Proof | undefined;
        extraAssumptions: Formula[]; split: (left: Term, right: Term, different: Proof) => Proof | undefined;
        splits: (facts: readonly LocalProof[]) => LocalProof[]; refinements: typeof refinements;
        isInteger: (term: Term) => boolean } | undefined => {
        const integerPredicate = resolveOptional("Integer", scope, candidate => kernel.predicates.has(candidate));
        const leName = resolveOptional("integerLe", scope, candidate => kernel.predicates.get(candidate) === 2);
        const lessName = resolveOptional("integerLess", scope, candidate => kernel.predicates.get(candidate) === 2);
        const stepName = resolveOptional("integerLess.iff_add_one_le", scope, candidate => kernel.theorems.has(candidate));
        const lawsLoaded = resolveOptional("integerLinarith.le_add", scope, candidate => kernel.theorems.has(candidate));
        if (!(integerPredicate && leName && lessName && stepName && lawsLoaded)) return undefined;
          const symbol = (name: string): string | undefined =>
            resolveOptional(name, scope, candidate => kernel.functions.has(candidate));
          const extraAssumptions: Formula[] = [];
          const activeAssumptions = (): Formula[] => [...current.assumptions, ...extraAssumptions];
          // Typing that also sees what a search assumed, such as Nat(q) for
          // an opened witness.
          const refinements = {
            prove: (term: Term, predicate: string): Proof | undefined => outerRefinements.prove(term, predicate) ??
              (extraAssumptions.some(item => item.tag === "pred")
                ? prepareRefinementProver(kernel, activeAssumptions(), refinementFacts, visibility).prove(term, predicate)
                : undefined),
          } as typeof outerRefinements;
          const dischargeInteger = (proof: Proof): Proof | undefined => {
            let result = proof;
            while (true) {
              const formula = kernel.checkProof(result, activeAssumptions());
              if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length !== 1 ||
                  formula.left.pred !== integerPredicate) return result;
              const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
              if (!evidence) return undefined;
              result = impElim(result, evidence);
            }
          };
          const ruleName = (name: string): string =>
            name === "realZero.lt_one" ? "integerLinarith.zero_less_one"
              : name.replace(/^realLe\./u, "integerLinarith.le_").replace(/^realLess\./u, "integerLinarith.less_");
          const rule = (name: string, terms: readonly Term[], premises: readonly Proof[]): Proof | undefined => {
            const resolved = resolveOptional(ruleName(name), scope, candidate => kernel.theorems.has(candidate));
            if (!resolved) return undefined;
            try {
              let proof: Proof | undefined = at(theorem(resolved), ...terms);
              for (const premise of premises) {
                proof = dischargeInteger(proof);
                if (!proof) return undefined;
                proof = impElim(proof, premise);
              }
              return dischargeInteger(proof);
            } catch { return undefined; }
          };
          const localProofs = [...current.locals.values()].map(item => item.proof);
          const ringEqualityUnder = (left: Term, right: Term, typing: readonly Proof[]): Proof | undefined => {
            try {
              const ring = prepareCommutativeRing(kernel, [left, right], [...current.assumptions, ...typing.map(item => (item as { formula: Formula }).formula)], [...localProofs, ...typing], scope, line.number);
              const normalized = ring?.normalize([left, right]);
              if (!normalized || !termEquals(normalized[0]!.term, normalized[1]!.term)) return undefined;
              const proof = calc(normalized[0]!.proof, symm(normalized[1]!.proof));
              kernel.checkProof(proof, activeAssumptions());
              return proof;
            } catch { return undefined; }
          };
          // Under the tactic's assumptions first; then also under what the
          // search assumed, which types an opened witness.
          const ringEquality = (left: Term, right: Term): Proof | undefined => {
            const typing = extraAssumptions.filter(item => item.tag === "pred" && item.args.length === 1).map(assume);
            return ringEqualityUnder(left, right, []) ?? (typing.length ? ringEqualityUnder(left, right, typing) : undefined);
          };
          const addName = symbol("integerAdd");
          const zeroName = symbol("integerZero");
          const oneName = symbol("integerOne");
          const integerNumeral = (term: Term): bigint | undefined => {
            const template = (visibleInfixNotationGroups(kernel, scope, line.number, "function", "numeral").get("_") ?? [])
              .find(item => item.operandType === integerPredicate);
            if (template && term.tag === "app" && term.fn === template.target) {
              const leading = template.leadingArguments ?? [];
              if (term.args.length === leading.length + 1 && leading.every((arg, i) => termEquals(arg, term.args[i]!))) {
                const value = naturalValue(term.args.at(-1)!);
                if (value !== undefined) return value;
              }
            }
            return addName && zeroName && oneName
              ? ringNumeralValue(term, { add: app(addName), zero: app(zeroName), one: app(oneName) })
              : undefined;
          };
          const comparison = {
            build: (strict: boolean, left: Term, right: Term): Formula => pred(strict ? lessName : leName, left, right),
            parse: (formula: Formula) => formula.tag === "pred" && formula.args.length === 2 &&
              (formula.pred === leName || formula.pred === lessName)
              ? { strict: formula.pred === lessName, left: formula.args[0]!, right: formula.args[1]! } : undefined,
          };
          const one = oneName ? app(oneName) : undefined;
          const addValue = symbol("integerAddValue");
          // a < b gives a + 1 ≤ b.
          const discrete = (formula: Formula, proof: Proof): LocalProof | undefined => {
            if (!one || !addValue || formula.tag !== "pred" || formula.pred !== lessName) return undefined;
            try {
              const law = dischargeInteger(at(theorem(stepName), formula.args[0]!, formula.args[1]!));
              if (!law) return undefined;
              const step = impElim(iffElimLeft(law), proof);
              return { formula: kernel.checkProof(step, activeAssumptions()), proof: step };
            } catch { return undefined; }
          };
          const run = (goal: Formula, facts: readonly LocalProof[]): Proof | undefined => {
            const strengthened = facts.flatMap(item => {
              const step = discrete(item.formula, item.proof);
              return step ? [item, step] : [item];
            });
            return proveRealLinearArithmetic({
              goal, facts: strengthened,
              symbols: { add: addValue, sub: symbol("integerSubValue"), neg: symbol("integerNegValue"),
                zero: zeroName, one: oneName, mul: symbol("integerMulValue") },
              comparison,
              numeral: integerNumeral,
              rule,
              theoremFact: name => {
                const resolved = resolveOptional(ruleName(name), scope, candidate => kernel.theorems.has(candidate));
                return resolved ? theorem(resolved) : undefined;
              },
              isReal: term => refinements.prove(term, integerPredicate) !== undefined,
              ringEquality,
              check: proof => kernel.checkProof(proof, activeAssumptions()),
              extraAssumptions,
            });
          };
          const prove = (goal: Formula, facts: readonly LocalProof[]): Proof | undefined => {
            let proof = run(goal, facts);
            const goalComparison = comparison.parse(goal);
            if (!proof && goalComparison) {
              const negated = not(goal);
              extraAssumptions.push(negated);
              const opposite = goalComparison.strict
                ? rule("realLe.of_not_less", [goalComparison.right, goalComparison.left], [assume(negated)])
                : rule("realLess.of_not_le", [goalComparison.left, goalComparison.right], [assume(negated)]);
              const absurd = opposite
                ? run(bottom, [...facts, { formula: kernel.checkProof(opposite, activeAssumptions()), proof: opposite }])
                : undefined;
              extraAssumptions.pop();
              if (absurd) proof = dne(goal, impIntro(negated, absurd));
            }
            return proof;
          };
          const split = (left: Term, right: Term, different: Proof): Proof | undefined =>
            rule("integerLinarith.less_or_greater", [left, right], [different]);
          // Integer case splits the rational relaxation misses: for an
          // equality whose coefficients share a divisor that does not divide
          // its constant, s ≤ q ∨ q < s on the scaled-down combination s.
          const negValue = symbol("integerNegValue");
          const mulValue = symbol("integerMulValue");
          const integerTerm = (value: bigint): Term | undefined => {
            const magnitude = typedNumeral(kernel, scope, line.number, nat(value < 0n ? -value : value), integerPredicate);
            if (!magnitude) return undefined;
            return value < 0n ? (negValue ? app(negValue, magnitude) : undefined) : magnitude;
          };
          const splits = (facts: readonly LocalProof[]): LocalProof[] => {
            if (!addValue || !mulValue) return [];
            const found = integerEqualitySplits({
              symbols: { add: addValue, sub: symbol("integerSubValue"), neg: negValue, zero: zeroName, one: oneName, mul: mulValue },
              numeral: integerNumeral,
              isReal: term => refinements.prove(term, integerPredicate) !== undefined,
            }, facts, comparison.parse);
            return found.flatMap(({ coefficients, bound }) => {
              // s = Σ cᵢ·xᵢ, a negative coefficient written as a subtraction,
              // so the linear reading sees each term as a numeral multiple.
              const subValue = symbol("integerSubValue");
              const parts = coefficients.map(({ atom, coefficient }) => {
                const magnitude = coefficient < 0n ? -coefficient : coefficient;
                const factor = magnitude === 1n ? atom : (() => {
                  const numeral = integerTerm(magnitude);
                  return numeral ? app(mulValue, numeral, atom) : undefined;
                })();
                return factor ? { term: factor, negative: coefficient < 0n } : undefined;
              });
              const limit = integerTerm(bound);
              if (!limit || parts.some(part => !part) || (!subValue && parts.some(part => part!.negative))) return [];
              const ordered = [...(parts as { term: Term; negative: boolean }[])].sort((x, y) => Number(x.negative) - Number(y.negative));
              const first = ordered[0]!;
              const combination = ordered.slice(1).reduce((sum, part) => app(part.negative ? subValue! : addValue, sum, part.term),
                first.negative ? (negValue ? app(negValue, first.term) : first.term) : first.term);
              const le = pred(leName, combination, limit);
              const greater = pred(lessName, limit, combination);
              extraAssumptions.push(not(le));
              let flipped: Proof | undefined;
              try { flipped = rule("integerLinarith.less_of_not_le", [combination, limit], [assume(not(le))]); }
              finally { extraAssumptions.pop(); }
              if (!flipped) return [];
              const proof = orElim(excludedMiddle(le), orIntroLeft(assume(le), greater), orIntroRight(le, flipped));
              try {
                const formula = kernel.checkProof(proof, activeAssumptions());
                return formula.tag === "or" ? [{ formula, proof }] : [];
              } catch { return []; }
            });
          };
          return { prove, extraAssumptions, split, splits, refinements, isInteger: term => refinements.prove(term, integerPredicate) !== undefined };
      };
      if (command === "linarith") {
        const core = integerCore();
        const integerProof = core?.prove(current.goal, [...current.locals.values()]);
        if (integerProof) { close(line, integerProof); continue; }
      }
      // omega: linear arithmetic over ℤ with the case splits a decision
      // procedure needs. A ¬P or P → Q goal assumes P, a conjunction is
      // proved side by side, a conjunction fact is taken apart, a
      // disjunction fact is split into its cases, and a disequality of
      // integers is split into its two strict sides; each leaf is decided
      // by the integer core.
      if (command === "omega") {
        const core = integerCore();
        if (!core) throw new SurfaceError(line.number, "omega needs the integers and their order laws: import Grace.Cumulus.Int");
        let budget = 512;
        const natural = naturalTransport(kernel, scope, core.refinements, () => [...current.assumptions, ...core.extraAssumptions]);
        // A fact assumed during the search moves to ℤ as the root facts did.
        const lifted = (fact: LocalProof): LocalProof[] =>
          natural?.lift(bottom, [fact])?.facts ?? [fact];
        const assuming = <T>(premise: Formula, run: () => T): T => {
          core.extraAssumptions.push(premise);
          try { return run(); } finally { core.extraAssumptions.pop(); }
        };
        const search = (goal: Formula, facts: readonly LocalProof[]): Proof | undefined => {
          budget -= 1;
          if (budget < 0) return undefined;
          if (goal.tag === "imp") {
            const premise = goal.left;
            const inner = assuming(premise, () => search(goal.right, [...facts, ...lifted({ formula: premise, proof: assume(premise) })]));
            return inner ? impIntro(premise, inner) : undefined;
          }
          if (goal.tag === "and") {
            const left = search(goal.left, facts);
            const right = left && search(goal.right, facts);
            return left && right ? andIntro(left, right) : undefined;
          }
          if (goal.tag === "exists" || goal.tag === "forall") {
            // A goal outside linear arithmetic holds when the facts are
            // contradictory, as in the base case 8 ≤ 0 → ∃ a ∈ ℕ, ….
            const absurd = search(bottom, facts);
            return absurd ? falseElim(goal, absurd) : undefined;
          }
          if (goal.tag === "or") {
            // A ∨ B by contradiction: ¬(A ∨ B) gives ¬A and ¬B.
            const negated = not(goal);
            const denied = (side: Formula, other: Formula, left: boolean): LocalProof => ({
              formula: not(side),
              proof: impIntro(side, impElim(assume(negated),
                left ? orIntroLeft(assume(side), other) : orIntroRight(other, assume(side)))),
            });
            const inner = assuming(negated, () => search(bottom, [...facts,
              ...lifted(denied(goal.left, goal.right, true)), ...lifted(denied(goal.right, goal.left, false))]));
            return inner ? dne(goal, impIntro(negated, inner)) : undefined;
          }
          for (const [index, fact] of facts.entries()) {
            const rest = facts.filter((_, other) => other !== index);
            const formula = fact.formula;
            if (formula.tag === "and") {
              // Both halves move together, so a Nat(q) half makes q natural for the other.
              const halves = [{ formula: formula.left, proof: andElimLeft(fact.proof) }, { formula: formula.right, proof: andElimRight(fact.proof) }];
              return search(goal, [...rest, ...(natural?.lift(bottom, halves)?.facts ?? halves)]);
            }
            if (formula.tag === "exists") {
              // An existential, the quotient of a remainder, opens under a
              // fresh witness.
              const taken = new Set([...freeFormulaVariables(goal), ...facts.flatMap(item => [...freeFormulaVariables(item.formula)]),
                ...current.assumptions.flatMap(item => [...freeFormulaVariables(item)]), ...core.extraAssumptions.flatMap(item => [...freeFormulaVariables(item)])]);
              // A name used by no other opening: a fact's proof may open an
              // existential of its own, and the kernel refuses a witness
              // that is free in an assumption around it.
              for (const item of [...facts, ...current.locals.values()]) proofWitnesses(item.proof).forEach(name => taken.add(name));
              let witness = `${formula.variable}_omega`;
              while (taken.has(witness)) witness += "'";
              const instance = substituteFormula(formula.body, formula.variable, v(witness));
              if (instance.tag === "and") {
                // ∃ q, A ∧ B opens as A and B, each its own assumption, so
                // a typing fact A such as Nat(q) serves the other.
                const [a, b] = [instance.left, instance.right];
                const halves = [{ formula: a, proof: assume(a) }, { formula: b, proof: assume(b) }];
                const inner = assuming(a, () => assuming(b, () =>
                  search(goal, [...rest, ...(natural?.lift(bottom, halves)?.facts ?? halves)])));
                if (!inner) return undefined;
                const opened = impElim(impElim(impIntro(a, impIntro(b, inner)), andElimLeft(assume(instance))), andElimRight(assume(instance)));
                return existsElim(fact.proof, witness, opened);
              }
              const inner = assuming(instance, () => search(goal, [...rest, ...lifted({ formula: instance, proof: assume(instance) })]));
              return inner ? existsElim(fact.proof, witness, inner) : undefined;
            }
            if (formula.tag === "or") {
              const branch = (side: Formula): Proof | undefined => {
                // orElim checks each branch under its disjunct as an assumption.
                return assuming(side, () => search(goal, [...rest, ...lifted({ formula: side, proof: assume(side) })]));
              };
              const left = branch(formula.left);
              const right = left && branch(formula.right);
              return left && right ? orElim(fact.proof, left, right) : undefined;
            }
            if (formula.tag === "imp" && formula.right.tag === "bottom" && formula.left.tag === "or") {
              // ¬(A ∨ B) is ¬A and ¬B, so a goal of three cases or more
              // gives every case's denial.
              const [a, b] = [formula.left.left, formula.left.right];
              const notA = impIntro(a, impElim(fact.proof, orIntroLeft(assume(a), b)));
              const notB = impIntro(b, impElim(fact.proof, orIntroRight(a, assume(b))));
              return search(goal, [...rest, ...lifted({ formula: not(a), proof: notA }), ...lifted({ formula: not(b), proof: notB })]);
            }
            if (formula.tag === "imp" && formula.right.tag === "bottom" &&
                formula.left.tag === "imp" && formula.left.right.tag === "bottom") {
              // ¬¬A is A.
              const inner = formula.left.left;
              return search(goal, [...rest, ...lifted({ formula: inner, proof: dne(inner, fact.proof) })]);
            }
            if (formula.tag === "imp" && formula.right.tag === "bottom" && formula.left.tag === "and") {
              // ¬(A ∧ B) is ¬A ∨ ¬B, by cases on A.
              const [a, b] = [formula.left.left, formula.left.right];
              const notB = impIntro(b, impElim(fact.proof, andIntro(assume(a), assume(b))));
              const cases = orElim(excludedMiddle(a), orIntroRight(not(a), notB), orIntroLeft(assume(not(a)), not(b)));
              return search(goal, [...rest, { formula: or(not(a), not(b)), proof: cases }]);
            }
            if (formula.tag === "imp" && formula.right.tag === "bottom" && formula.left.tag === "eq" &&
                core.isInteger(formula.left.left) && core.isInteger(formula.left.right)) {
              const sides = core.split(formula.left.left, formula.left.right, fact.proof);
              if (!sides) continue;
              const split = kernel.checkProof(sides, [...current.assumptions, ...core.extraAssumptions]);
              return search(goal, [...rest, { formula: split, proof: sides }]);
            }
          }
          const moved = natural ? natural.lift(goal, []) : undefined;
          const leaf = moved ? (() => {
            const lifted = core.prove(moved.goal, [...facts, ...moved.facts]);
            return lifted ? moved.back(lifted) : undefined;
          })() : core.prove(goal, facts);
          if (!leaf) {
            // A comparison or equation goal by contradiction, so the splits
            // below see its negation.
            if (goal.tag === "pred" || goal.tag === "eq") {
              const negated = not(goal);
              const inner = assuming(negated, () => search(bottom, [...facts, ...lifted({ formula: negated, proof: assume(negated) })]));
              return inner ? dne(goal, impIntro(negated, inner)) : undefined;
            }
            // An integer split the relaxation needs: tightening an equation or
            // inequality whose coefficients share a divisor, once on each path.
            for (const split of core.splits([...facts, ...(moved?.facts ?? [])])) {
              const sides = split.formula.tag === "or" ? [split.formula, split.formula.left, split.formula.right] : [split.formula];
              const present = new Set(facts.map(item => formulaCanonical(item.formula)));
              if (sides.some(side => present.has(formulaCanonical(side)))) continue;
              return search(goal, [...facts, split]);
            }
            return undefined;
          }
          // The core may refute the facts outright; ⊥ then gives the goal.
          const proved = kernel.checkProof(leaf, [...current.assumptions, ...core.extraAssumptions]);
          if (formulaEquals(proved, goal)) return leaf;
          return proved.tag === "bottom" ? falseElim(goal, leaf) : undefined;
        };
        // Facts about naturals move to ℤ once, so the splits see them; the
        // goal of each case moves at its leaf.
        const rootLocals = [...current.locals.values()];
        const rootFacts = [...rootLocals,
          ...(natural?.remainders([current.goal, ...rootLocals.map(item => item.formula)]) ?? [])];
        const proof = search(current.goal, [...(natural?.lift(bottom, rootFacts)?.facts ?? rootFacts),
          ...(natural?.scan([current.goal]) ?? [])]);
        if (!proof) {
          const shown = formatFormula(current.goal, goalDisplayOptions(kernel, scope,
            [...current.assumptions, ...[...current.locals.values()].map(item => item.formula)], [current.goal]));
          throw new SurfaceError(line.number, `omega could not prove ${shown} from the linear facts about integers in context` +
            (budget < 0 ? " within its budget of case splits" : ""));
        }
        close(line, proof);
        continue;
      }
      // Rational linear arithmetic: the same elimination over the strict
      // rational order, with equalities as the non-strict comparisons and
      // trichotomy settling comparison and equality goals.
      if (command === "linarith") {
        const rationalPredicate = resolveOptional("Rational", scope, candidate => kernel.predicates.has(candidate));
        const lessName = resolveOptional("rationalLess", scope, candidate => kernel.functions.has(candidate));
        const trichotomyName = resolveOptional("rationalLess.trichotomy", scope, candidate => kernel.theorems.has(candidate));
        if (rationalPredicate && lessName && trichotomyName) {
          const symbol = (name: string): string | undefined =>
            resolveOptional(name, scope, candidate => kernel.functions.has(candidate));
          const extraAssumptions: Formula[] = [];
          const activeAssumptions = (): Formula[] => [...current.assumptions, ...extraAssumptions];
          const dischargeRational = (proof: Proof): Proof | undefined => {
            let result = proof;
            while (true) {
              const formula = kernel.checkProof(result, activeAssumptions());
              if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length !== 1 ||
                  formula.left.pred !== rationalPredicate) return result;
              const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
              if (!evidence) return undefined;
              result = impElim(result, evidence);
            }
          };
          const lemma = (name: string, terms: readonly Term[], premises: readonly Proof[]): Proof | undefined => {
            const resolved = resolveOptional(name, scope, candidate => kernel.theorems.has(candidate));
            if (!resolved) return undefined;
            try {
              let proof: Proof | undefined = at(theorem(resolved), ...terms);
              for (const premise of premises) {
                proof = dischargeRational(proof);
                if (!proof) return undefined;
                proof = impElim(proof, premise);
              }
              return dischargeRational(proof);
            } catch { return undefined; }
          };
          const localProofs = [...current.locals.values()].map(item => item.proof);
          const session = (terms: readonly Term[]): ReturnType<typeof prepareCommutativeRing> => {
            try { return prepareCommutativeRing(kernel, terms, current.assumptions, localProofs, scope, line.number); }
            catch { return undefined; }
          };
          const addName = symbol("rationalAdd");
          const negName = symbol("rationalNeg");
          const rationalProof = proveRationalLinearArithmetic({
            goal: current.goal,
            facts: [...current.locals.values()].map(item => ({ formula: item.formula, proof: item.proof })),
            symbols: { add: symbol("rationalAddValue"), sub: symbol("rationalSubValue"), neg: symbol("rationalNegValue"),
              zero: symbol("rationalZero"), one: symbol("rationalOne"),
              call2: symbol("call2") ?? [...kernel.functions.keys()].find(candidate => candidate.endsWith(".Algebra.call2")),
              addGraph: addName ? app(addName) : undefined,
              negGraph: negName ? app(negName) : undefined },
            less: app(lessName),
            lemma,
            theoremFact: name => {
              const resolved = resolveOptional(name, scope, candidate => kernel.theorems.has(candidate));
              return resolved ? theorem(resolved) : undefined;
            },
            isRational: term => refinements.prove(term, rationalPredicate) !== undefined,
            ringEquality: (left, right) => {
              const ring = session([left, right]);
              if (!ring) return undefined;
              try {
                const normalized = ring.normalize([left, right]);
                if (!normalized || !termEquals(normalized[0]!.term, normalized[1]!.term)) return undefined;
                return calc(normalized[0]!.proof, symm(normalized[1]!.proof));
              } catch { return undefined; }
            },
            check: proof => kernel.checkProof(proof, activeAssumptions()),
            extraAssumptions,
          });
          if (rationalProof) { close(line, rationalProof); continue; }
          const rationalGoal = current.goal.tag === "imp" && current.goal.right.tag === "bottom"
            ? current.goal.left : current.goal;
          if (rationalGoal.tag === "pred" && rationalGoal.pred === "relates" && rationalGoal.args.length === 3 &&
              termEquals(rationalGoal.args[0]!, app(lessName))) {
            throw new SurfaceError(line.number, "linarith found no checked rational-order derivation");
          }
        }
      }
      // An ordered ring's affine reasoning uses only its additive ordered
      // group. Resolve that checked interface from the visible instances (or
      // a local structure hypothesis), with no carrier names baked in.
      if (command === "linarith" && current.goal.tag === "pred" &&
          current.goal.pred === "relates" && current.goal.args.length === 3) {
        const className = resolveOptional("OrderedAdditiveGroup", scope, candidate => kernel.predicates.has(candidate));
        if (className) {
          const instanceProver = prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope),
            current.assumptions, [], {}, visibility);
          const synthesis = instanceProver.resolve(className,
            [undefined, undefined, undefined, undefined, current.goal.args[0]!]);
          let structureProof = synthesis?.proof;
          if (!structureProof) {
            const ringName = resolveOptional("OrderedRing", scope, candidate => kernel.predicates.has(candidate));
            const projection = resolveOptional("OrderedRing.additive", scope,
              candidate => kernel.theorems.has(candidate));
            if (ringName && projection) {
              const ring = instanceProver.resolve(ringName,
                [undefined, undefined, undefined, undefined, undefined, undefined, current.goal.args[0]!]);
              if (ring) {
                const formula = kernel.checkProof(ring.proof, current.assumptions);
                if (formula.tag === "pred" && formula.args.length === 7) {
                  structureProof = impElim(at(theorem(projection), ...formula.args), ring.proof);
                }
              }
            }
          }
          if (structureProof) {
            const witness = kernel.checkProof(structureProof, current.assumptions);
            if (witness.tag !== "pred" || witness.args.length !== 5) throw new SurfaceError(line.number,
              "ordered additive instance returned a malformed certificate");
            const [carrier, add, zero, neg, relation] = witness.args;
            const memberCache = new Map<string, Proof | undefined>();
            const membership = (term: Term): Proof | undefined => {
              const key = termCanonical(term);
              if (memberCache.has(key)) return memberCache.get(key);
              const derive = (): Proof | undefined => {
              const goal = pred("in", term, carrier!);
              const local = [...current.locals.values()].find(item => formulaEquals(item.formula, goal));
              if (local) return local.proof;
              const assumed = current.assumptions.find(item => formulaEquals(item, goal));
              if (assumed) return assume(assumed);
              if (term.tag === "app" && term.fn === "apply" &&
                  term.args.length === 2 && termEquals(term.args[0]!, neg!)) {
                const input = membership(term.args[1]!);
                const law = resolveOptional("OrderedAdditiveGroup.neg_closed", scope,
                  candidate => kernel.theorems.has(candidate));
                if (input && law) return impElim(impElim(
                  at(theorem(law), carrier!, add!, zero!, neg!, relation!, term.args[1]!),
                  structureProof), input);
              }
              if (term.tag === "app" && term.fn.endsWith(".Algebra.call2") &&
                  term.args.length === 3 && termEquals(term.args[0]!, add!)) {
                const left = membership(term.args[1]!);
                const right = membership(term.args[2]!);
                const law = resolveOptional("OrderedAdditiveGroup.add_closed", scope,
                  candidate => kernel.theorems.has(candidate));
                if (left && right && law) return impElim(impElim(
                  at(theorem(law), carrier!, add!, zero!, neg!, relation!, term.args[1]!, term.args[2]!),
                  structureProof), andIntro(left, right));
              }
              try {
                return settle(kernel, goal, {
                  using: resolveRules(kernel, ["Real"], line.number, scope),
                  assumptions: current.assumptions, fuel: 100, visibility,
                });
              } catch { return undefined; }
              };
              const result = derive();
              memberCache.set(key, result);
              return result;
            };
            const conjunction = (proofs: readonly Proof[]): Proof =>
              proofs.slice(0, -1).reduceRight<Proof>((tail, proof) => andIntro(proof, tail), proofs.at(-1)!);
            const applyLaw = (name: string, terms: readonly Term[], ordered: readonly Proof[]): Proof | undefined => {
              const law = resolveOptional(`OrderedAdditiveGroup.${name}`, scope,
                candidate => kernel.theorems.has(candidate));
              if (!law) return undefined;
              try {
                let result = at(theorem(law), carrier!, add!, zero!, neg!, relation!, ...terms);
                result = impElim(result, structureProof);
                const formula = kernel.checkProof(result, current.assumptions);
                if (formula.tag === "imp" && formula.left.tag === "pred" && formula.left.pred === "in") {
                  const proof = membership(formula.left.args[0]!);
                  if (!proof) return undefined;
                  result = impElim(result, proof);
                } else if (formula.tag === "imp" && formula.left.tag === "and") {
                  const members = terms.map(membership);
                  if (members.some(proof => !proof)) return undefined;
                  result = impElim(result, conjunction(members as Proof[]));
                }
                for (const proof of ordered) result = impElim(result, proof);
                return result;
              } catch { return undefined; }
            };
            const goalLeft = current.goal.args[1]!;
            const goalRight = current.goal.args[2]!;
            const locals = [...current.locals.values()].filter(item => item.formula.tag === "pred" &&
              item.formula.pred === "relates" && termEquals(item.formula.args[0]!, relation!));
            const sameGoal = (proof: Proof | undefined): Proof | undefined =>
              proof && formulaEquals(kernel.checkProof(proof, current.assumptions), current.goal) ? proof : undefined;
            let genericProof: Proof | undefined;
            if (termEquals(goalLeft, goalRight)) genericProof = sameGoal(applyLaw("reflexive", [goalLeft], []));
            const sum = (term: Term): readonly [Term, Term] | undefined =>
              term.tag === "app" && term.fn.endsWith(".Algebra.call2") &&
              term.args.length === 3 && termEquals(term.args[0]!, add!)
                ? [term.args[1]!, term.args[2]!] : undefined;
            const opposite = (term: Term): Term | undefined =>
              term.tag === "app" && term.fn === "apply" &&
              term.args.length === 2 && termEquals(term.args[0]!, neg!)
                ? term.args[1]! : undefined;
            for (const local of locals.slice(0, 16)) {
              if (genericProof) break;
              if (formulaEquals(local.formula, current.goal)) { genericProof = local.proof; break; }
              const formula = local.formula;
              if (formula.tag !== "pred") continue;
              const x = formula.args[1]!;
              const y = formula.args[2]!;
              if (termEquals(opposite(goalLeft) ?? goalLeft, y) &&
                  termEquals(opposite(goalRight) ?? goalRight, x) &&
                  opposite(goalLeft) && opposite(goalRight)) {
                genericProof = sameGoal(applyLaw("neg_reverse", [x, y], [local.proof]));
              }
              for (const later of locals.slice(0, 16)) {
                if (genericProof || later.formula.tag !== "pred") continue;
                const z = later.formula.args[1]!;
                const w = later.formula.args[2]!;
                if (termEquals(y, z) && termEquals(x, goalLeft) && termEquals(w, goalRight)) {
                  genericProof = sameGoal(applyLaw("transitive", [x, y, w], [local.proof, later.proof]));
                }
                const leftParts = sum(goalLeft);
                const rightParts = sum(goalRight);
                if (leftParts && rightParts && termEquals(leftParts[0], x) &&
                    termEquals(rightParts[0], y) && termEquals(leftParts[1], z) &&
                    termEquals(rightParts[1], w)) {
                  genericProof = sameGoal(applyLaw("add", [x, y, z, w], [local.proof, later.proof]));
                }
                if (leftParts && rightParts && termEquals(leftParts[0], x) &&
                    termEquals(rightParts[0], y) && termEquals(opposite(leftParts[1]) ?? leftParts[1], w) &&
                    termEquals(opposite(rightParts[1]) ?? rightParts[1], z) &&
                    opposite(leftParts[1]) && opposite(rightParts[1])) {
                  const reversed = applyLaw("neg_reverse", [z, w], [later.proof]);
                  if (reversed) genericProof = sameGoal(applyLaw("add", [x, y,
                    leftParts[1], rightParts[1]], [local.proof, reversed]));
                }
              }
              if (genericProof) break;
              if (termEquals(goalLeft, zero!) && goalRight.tag === "app" &&
                  goalRight.fn.endsWith(".Algebra.call2") && termEquals(goalRight.args[0]!, add!) &&
                  termEquals(goalRight.args[1]!, y) && goalRight.args[2]?.tag === "app" &&
                  goalRight.args[2].fn === "apply" &&
                  termEquals(goalRight.args[2].args[0]!, neg!) &&
                  termEquals(goalRight.args[2].args[1]!, x)) {
                genericProof = sameGoal(applyLaw("nonnegative_sub", [x, y], [local.proof]));
              }
              const leftSum = goalLeft.tag === "app" && goalLeft.fn.endsWith(".Algebra.call2") &&
                termEquals(goalLeft.args[0]!, add!) ? goalLeft.args : undefined;
              const rightSum = goalRight.tag === "app" && goalRight.fn.endsWith(".Algebra.call2") &&
                termEquals(goalRight.args[0]!, add!) ? goalRight.args : undefined;
              if (!genericProof && leftSum && rightSum && termEquals(leftSum[1]!, x) &&
                  termEquals(rightSum[1]!, y) && termEquals(leftSum[2]!, rightSum[2]!)) {
                const z = leftSum[2]!;
                const reflexive = applyLaw("reflexive", [z], []);
                if (reflexive) genericProof = sameGoal(applyLaw("add", [x, y, z, z], [local.proof, reflexive]));
              }
              if (genericProof) break;
            }
            if (!genericProof && locals.length > 0) {
              type AffineForm = Map<string, bigint>;
              const atomTerms = new Map<string, Term>();
              const affine = (term: Term): AffineForm => {
                if (termEquals(term, zero!)) return new Map();
                const parts = sum(term);
                const negated = opposite(term);
                if (parts || negated) {
                  const result = new Map<string, bigint>();
                  const merge = (source: AffineForm, sign: bigint): void => {
                    for (const [key, value] of source) {
                      const next = (result.get(key) ?? 0n) + sign * value;
                      if (next === 0n) result.delete(key); else result.set(key, next);
                    }
                  };
                  if (parts) { merge(affine(parts[0]), 1n); merge(affine(parts[1]), 1n); }
                  else merge(affine(negated!), -1n);
                  return result;
                }
                const key = termCanonical(term);
                atomTerms.set(key, term);
                return new Map([[key, 1n]]);
              };
              const combineForms = (left: AffineForm, right: AffineForm, sign = 1n): AffineForm => {
                const result = new Map(left);
                for (const [key, value] of right) {
                  const next = (result.get(key) ?? 0n) + sign * value;
                  if (next === 0n) result.delete(key); else result.set(key, next);
                }
                return result;
              };
              const formKey = (form: AffineForm): string => [...form].sort(([a], [b]) => a.localeCompare(b))
                .map(([key, value]) => `${key}:${value}`).join("|");
              const sameAffine = (left: Term, right: Term): boolean => {
                const a = affine(left);
                const b = affine(right);
                return a.size === b.size && [...a].every(([key, value]) => b.get(key) === value);
              };
              const addFunction = [...kernel.functions.keys()].find(name => name.endsWith(".Algebra.call2"));
              const negFunction = "apply";
              const addTerm = (left: Term, right: Term): Term => app(addFunction!, add!, left, right);
              const negTerm = (term: Term): Term => app(negFunction!, neg!, term);
              const equation = (name: string, terms: readonly Term[], left: Term, right: Term): Proof | undefined => {
                const proof = applyLaw(name, terms, []);
                if (!proof) return undefined;
                const formula = kernel.checkProof(proof, current.assumptions);
                if (formulaEquals(formula, eq(left, right))) return proof;
                if (formulaEquals(formula, eq(right, left))) return symm(proof);
                return undefined;
              };
              const neighbors = (term: Term, depth: number): Array<{ term: Term; proof: Proof }> => {
                if (depth > 5) return [];
                const result: Array<{ term: Term; proof: Proof }> = [];
                const push = (target: Term, proof: Proof | undefined): void => {
                  if (proof && !termEquals(term, target)) result.push({ term: target, proof });
                };
                const parts = sum(term);
                if (parts) {
                  const [x, y] = parts;
                  push(addTerm(y, x), equation("add_comm", [x, y], term, addTerm(y, x)));
                  if (termEquals(x, zero!)) push(y, equation("zero_left", [y], term, y));
                  if (termEquals(y, zero!)) push(x, equation("zero_right", [x], term, x));
                  if (termEquals(opposite(y) ?? y, x) && opposite(y))
                    push(zero!, equation("add_neg", [x], term, zero!));
                  if (termEquals(opposite(x) ?? x, y) && opposite(x))
                    push(zero!, equation("neg_add", [y], term, zero!));
                  const lhs = sum(x);
                  if (lhs) {
                    const [a, b] = lhs;
                    const target = addTerm(a, addTerm(b, y));
                    push(target, equation("add_assoc", [a, b, y], term, target));
                    if (opposite(y) && termEquals(opposite(y)!, a))
                      push(b, equation("add_cancel_left", [a, b], term, b));
                  }
                  const rhs = sum(y);
                  if (rhs) {
                    const [b, c] = rhs;
                    const target = addTerm(addTerm(x, b), c);
                    push(target, equation("add_assoc", [x, b, c], term, target));
                    const exchanged = addTerm(b, addTerm(x, c));
                    push(exchanged, equation("add_swap", [x, b, c], term, exchanged));
                  }
                  for (const child of neighbors(x, depth + 1))
                    push(addTerm(child.term, y), congr(addFunction!, refl(add!), child.proof, refl(y)));
                  for (const child of neighbors(y, depth + 1))
                    push(addTerm(x, child.term), congr(addFunction!, refl(add!), refl(x), child.proof));
                }
                const inner = opposite(term);
                if (inner) {
                  const doubled = opposite(inner);
                  if (doubled) push(doubled, equation("neg_neg", [doubled], term, doubled));
                  for (const child of neighbors(inner, depth + 1))
                    push(negTerm(child.term), congr(negFunction!, refl(neg!), child.proof));
                }
                return result;
              };
              interface AdditiveNormal { readonly leaves: readonly Term[]; readonly term: Term; readonly proof: Proof }
              const additiveTerm = (leaves: readonly Term[]): Term => leaves.slice(0, -1)
                .reduceRight<Term>((tail, head) => addTerm(head, tail), leaves.at(-1)!);
              const appendAdditive = (left: readonly Term[], right: readonly Term[]): Proof => {
                if (left.length === 1) return refl(addTerm(left[0]!, additiveTerm(right)));
                const head = left[0]!;
                const tail = additiveTerm(left.slice(1));
                const end = additiveTerm(right);
                const associated = equation("add_assoc", [head, tail, end],
                  addTerm(addTerm(head, tail), end), addTerm(head, addTerm(tail, end)));
                if (!associated) throw new Error("ordered additive association certificate unavailable");
                return calc(associated, congr(addFunction!, refl(add!), refl(head),
                  appendAdditive(left.slice(1), right)));
              };
              const swapAdditive = (leaves: readonly Term[], index: number): Proof => {
                if (index > 0) return congr(addFunction!, refl(add!), refl(leaves[0]!),
                  swapAdditive(leaves.slice(1), index - 1));
                const [first, second] = leaves;
                const target = [second!, first!, ...leaves.slice(2)];
                const rule = leaves.length === 2
                  ? equation("add_comm", [first!, second!], additiveTerm(leaves), additiveTerm(target))
                  : equation("add_swap", [first!, second!, additiveTerm(leaves.slice(2))],
                    additiveTerm(leaves), additiveTerm(target));
                if (!rule) throw new Error("ordered additive exchange certificate unavailable");
                return rule;
              };
              const additiveOrder = (term: Term): string => {
                const inner = opposite(term);
                return `${termCanonical(inner ?? term)}:${inner ? "1" : "0"}`;
              };
              const reduceAdditive = (leaves: readonly Term[], index: number,
                  law: Proof): Proof => {
                if (index > 0) return congr(addFunction!, refl(add!), refl(leaves[0]!),
                  reduceAdditive(leaves.slice(1), index - 1, law));
                if (leaves.length === 2) return law;
                const rest = additiveTerm(leaves.slice(2));
                const pair = addTerm(leaves[0]!, leaves[1]!);
                const associated = symm(equation("add_assoc", [leaves[0]!, leaves[1]!, rest],
                  addTerm(pair, rest), additiveTerm(leaves))!);
                const reduced = calc(associated,
                  congr(addFunction!, refl(add!), law, refl(rest)));
                return calc(reduced, equation("zero_left", [rest], addTerm(zero!, rest), rest)!);
              };
              const flattenAdditive = (term: Term): AdditiveNormal => {
                const parts = sum(term);
                if (!parts) return { leaves: [term], term, proof: refl(term) };
                const left = flattenAdditive(parts[0]);
                const right = flattenAdditive(parts[1]);
                const leaves = [...left.leaves, ...right.leaves];
                const proof = calc(congr(addFunction!, refl(add!), left.proof, right.proof),
                  appendAdditive(left.leaves, right.leaves));
                return { leaves, term: additiveTerm(leaves), proof };
              };
              const normalizeAdditive = (term: Term): AdditiveNormal => {
                const flat = flattenAdditive(term);
                const leaves = [...flat.leaves];
                let proof = flat.proof;
                const keys = leaves.map(additiveOrder);
                for (let target = 0; target < leaves.length; target += 1) {
                  let selected = target;
                  for (let candidate = target + 1; candidate < leaves.length; candidate += 1)
                    if (keys[candidate]! < keys[selected]!) selected = candidate;
                  while (selected > target) {
                    proof = calc(proof, swapAdditive(leaves, selected - 1));
                    [leaves[selected - 1], leaves[selected]] = [leaves[selected]!, leaves[selected - 1]!];
                    [keys[selected - 1], keys[selected]] = [keys[selected]!, keys[selected - 1]!];
                    selected -= 1;
                  }
                }
                for (let index = 0; index < leaves.length;) {
                  const first = leaves[index]!;
                  const next = leaves[index + 1];
                  const atom = opposite(first) ?? first;
                  const cancel = next && (termEquals(next, negTerm(atom)) && termEquals(first, atom)
                    ? equation("add_neg", [atom], addTerm(first, next), zero!)
                    : termEquals(first, negTerm(atom)) && termEquals(next, atom)
                      ? equation("neg_add", [atom], addTerm(first, next), zero!) : undefined);
                  if (cancel) {
                    proof = calc(proof, reduceAdditive(leaves, index, cancel));
                    if (index > 0 && index + 2 === leaves.length) {
                      const prefix = additiveTerm(leaves.slice(0, index));
                      const withoutZero = equation("zero_right", [prefix],
                        addTerm(prefix, zero!), prefix);
                      // The prefix is right associated, so move its final
                      // zero to the outer level before removing it.
                      if (index === 1 && withoutZero) proof = calc(proof, withoutZero);
                      else if (index > 1) {
                        const removeLast = (items: readonly Term[]): Proof => {
                          if (items.length === 1) return equation("zero_right", [items[0]!],
                            addTerm(items[0]!, zero!), items[0]!)!;
                          return congr(addFunction!, refl(add!), refl(items[0]!),
                            removeLast(items.slice(1)));
                        };
                        proof = calc(proof, removeLast(leaves.slice(0, index)));
                      }
                    }
                    leaves.splice(index, 2);
                    if (leaves.length === 0) leaves.push(zero!);
                    continue;
                  }
                  index += 1;
                }
                return { leaves, term: additiveTerm(leaves), proof };
              };
              const proveEquality = (left: Term, right: Term): Proof | undefined => {
                if (termEquals(left, right)) return refl(left);
                if (!sameAffine(left, right) || !addFunction || !negFunction) return undefined;
                try {
                  const normalLeft = normalizeAdditive(left);
                  const normalRight = normalizeAdditive(right);
                  if (termEquals(normalLeft.term, normalRight.term))
                    return calc(normalLeft.proof, symm(normalRight.proof));
                } catch { /* Signed cancellation may still need local rewriting. */ }
                const queue: Array<{ term: Term; proof: Proof; depth: number }> = [
                  { term: left, proof: refl(left), depth: 0 },
                ];
                const visited = new Set([termCanonical(left)]);
                for (let index = 0; index < queue.length && queue.length < 512; index += 1) {
                  const item = queue[index]!;
                  if (item.depth >= 8) continue;
                  for (const next of neighbors(item.term, 0)) {
                    const key = termCanonical(next.term);
                    if (visited.has(key)) continue;
                    const proof = calc(item.proof, next.proof);
                    if (termEquals(next.term, right)) return proof;
                    visited.add(key);
                    queue.push({ term: next.term, proof, depth: item.depth + 1 });
                    if (queue.length >= 512) break;
                  }
                }
                return undefined;
              };
              const align = (candidate: Proof): Proof | undefined => {
                const formula = kernel.checkProof(candidate, current.assumptions);
                if (formula.tag !== "pred" || formula.pred !== "relates" ||
                    !termEquals(formula.args[0]!, relation!)) return undefined;
                const left = formula.args[1]!;
                const right = formula.args[2]!;
                if (!sameAffine(left, goalLeft) || !sameAffine(right, goalRight)) return undefined;
                const leftEquality = proveEquality(left, goalLeft);
                const rightEquality = proveEquality(right, goalRight);
                if (!leftEquality || !rightEquality) return undefined;
                let variable = "__orderedAffine";
                const forbidden = new Set([...freeTermVariables(left), ...freeTermVariables(right),
                  ...freeTermVariables(goalLeft), ...freeTermVariables(goalRight)]);
                while (forbidden.has(variable)) variable += "_";
                const replacedLeft = eqElim(leftEquality, variable,
                  pred("relates", relation!, v(variable), right), candidate);
                const replacedRight = eqElim(rightEquality, variable,
                  pred("relates", relation!, goalLeft, v(variable)), replacedLeft);
                return sameGoal(replacedRight);
              };
              const terms = new Map<string, Term>();
              const collect = (term: Term): void => {
                if (terms.size > 20) return;
                terms.set(termCanonical(term), term);
                const parts = sum(term);
                if (parts) { collect(parts[0]); collect(parts[1]); }
                const inner = opposite(term);
                if (inner) collect(inner);
              };
              collect(goalLeft);
              collect(goalRight);
              const bases: Proof[] = locals.map(item => item.proof);
              // Small goals benefit from immediate two-fact certificates.
              // For larger contexts the directed sparse solver below chooses
              // facts first; eagerly checking every pair is quadratic work.
              if (locals.length <= 2) for (const first of locals) for (const second of locals) {
                if (first.formula.tag !== "pred" || second.formula.tag !== "pred") continue;
                const combined = applyLaw("add", [first.formula.args[1]!, first.formula.args[2]!,
                  second.formula.args[1]!, second.formula.args[2]!], [first.proof, second.proof]);
                if (combined) bases.push(combined);
              }
              for (const base of bases) {
                genericProof = align(base);
                if (genericProof) break;
                const formula = kernel.checkProof(base, current.assumptions);
                if (formula.tag !== "pred") continue;
                for (const shift of terms.values()) {
                  const left = addTerm(formula.args[1]!, shift);
                  const right = addTerm(formula.args[2]!, shift);
                  if (!sameAffine(left, goalLeft) || !sameAffine(right, goalRight)) continue;
                  const reflexive = applyLaw("reflexive", [shift], []);
                  if (!reflexive) continue;
                  const translated = applyLaw("add", [formula.args[1]!, formula.args[2]!, shift, shift],
                    [base, reflexive]);
                  if (translated && (genericProof = align(translated))) break;
                }
                if (genericProof) break;
              }
              if (!genericProof && locals.length > 1) {
                const targetGap = combineForms(affine(goalRight), affine(goalLeft), -1n);
                const localGaps = locals.map(item => item.formula.tag === "pred"
                  ? combineForms(affine(item.formula.args[2]!), affine(item.formula.args[1]!), -1n)
                  : new Map<string, bigint>());
                const factsByAtom = new Map<string, number[]>();
                localGaps.forEach((gap, index) => {
                  for (const atom of gap.keys()) {
                    const facts = factsByAtom.get(atom) ?? [];
                    facts.push(index);
                    factsByAtom.set(atom, facts);
                  }
                });
                interface Combination { readonly indices: readonly number[]; readonly gap: AffineForm }
                const queue: Combination[] = [];
                const visited = new Set<string>();
                for (let index = 0; index < locals.length; index += 1) {
                  const gap = localGaps[index]!;
                  const key = formKey(gap);
                  if (visited.has(key)) continue;
                  visited.add(key);
                  queue.push({ indices: [index], gap });
                }
                const certificate = (indices: readonly number[]): Proof | undefined => {
                  let result = locals[indices[0]!]!.proof;
                  for (const index of indices.slice(1)) {
                    const left = kernel.checkProof(result, current.assumptions);
                    const right = locals[index]!.formula;
                    if (left.tag !== "pred" || right.tag !== "pred") return undefined;
                    const combined = applyLaw("add", [left.args[1]!, left.args[2]!,
                      right.args[1]!, right.args[2]!], [result, locals[index]!.proof]);
                    if (!combined) return undefined;
                    result = combined;
                  }
                  return result;
                };
                const shiftTerm = (form: AffineForm): Term | undefined => {
                  const leaves: Term[] = [];
                  for (const [key, coefficient] of [...form].sort(([a], [b]) => a.localeCompare(b))) {
                    if (coefficient > 16n || coefficient < -16n) return undefined;
                    const atom = atomTerms.get(key);
                    if (!atom) return undefined;
                    const item = coefficient < 0n ? negTerm(atom) : atom;
                    for (let count = 0; count < Number(coefficient < 0n ? -coefficient : coefficient); count += 1)
                      leaves.push(item);
                  }
                  return leaves.length === 0 ? zero! : leaves.slice(1)
                    .reduce<Term>((left, right) => addTerm(left, right), leaves[0]!);
                };
                // Solve the common independent-bound case directly. Choose a
                // remaining coordinate and subtract a bound that moves it
                // toward zero; the breadth-first search below handles cases
                // that require temporary movement away from the target.
                const failed = new Set<string>();
                let directedNodes = 0;
                const directed = (remaining: AffineForm, budget: number,
                    active: Set<string>): readonly number[] | undefined => {
                  if (remaining.size === 0) return [];
                  if (budget === 0 || ++directedNodes > 2048) return undefined;
                  const key = formKey(remaining);
                  if (active.has(key) || failed.has(`${budget}|${key}`)) return undefined;
                  active.add(key);
                  const candidates = [...remaining].map(([atom, value]) => ({
                    atom, value,
                    options: (factsByAtom.get(atom) ?? []).map(index => ({ gap: localGaps[index]!, index }))
                      .filter(({ gap }) => {
                        const contribution = gap.get(atom) ?? 0n;
                        return contribution !== 0n &&
                          (contribution > 0n) === (value > 0n) &&
                          (contribution < 0n ? -contribution : contribution) <=
                          (value < 0n ? -value : value);
                      }),
                  })).sort((a, b) => a.options.length - b.options.length);
                  for (const { options } of candidates) {
                    for (const { gap, index } of options) {
                      const next = combineForms(remaining, gap, -1n);
                      const solution = directed(next, budget - 1, active);
                      if (solution) { active.delete(key); return [index, ...solution]; }
                    }
                    if (options.length === 0) break;
                  }
                  active.delete(key);
                  failed.add(`${budget}|${key}`);
                  return undefined;
                };
                const directIndices = directed(targetGap, 64, new Set());
                if (directIndices?.length) {
                  const base = certificate(directIndices);
                  if (base) {
                    const formula = kernel.checkProof(base, current.assumptions);
                    if (formula.tag === "pred") {
                      const shift = shiftTerm(combineForms(affine(goalLeft), affine(formula.args[1]!), -1n));
                      if (shift && !termEquals(shift, zero!)) {
                        const reflexive = applyLaw("reflexive", [shift], []);
                        const translated = reflexive && applyLaw("add", [formula.args[1]!,
                          formula.args[2]!, shift, shift], [base, reflexive]);
                        if (translated) genericProof = align(translated);
                      } else if (shift) genericProof = align(base);
                    }
                  }
                }
                for (let head = 0; !genericProof && head < queue.length && queue.length < 512; head += 1) {
                  const item = queue[head]!;
                  if (formKey(item.gap) === formKey(targetGap)) {
                    const base = certificate(item.indices);
                    if (base) {
                      const formula = kernel.checkProof(base, current.assumptions);
                      if (formula.tag === "pred") {
                        const shift = shiftTerm(combineForms(affine(goalLeft), affine(formula.args[1]!), -1n));
                        if (shift && !termEquals(shift, zero!)) {
                          const reflexive = applyLaw("reflexive", [shift], []);
                          const translated = reflexive && applyLaw("add", [formula.args[1]!,
                            formula.args[2]!, shift, shift], [base, reflexive]);
                          if (translated) genericProof = align(translated);
                        } else genericProof = align(base);
                      }
                    }
                    if (genericProof) break;
                  }
                  if (item.indices.length >= 12) continue;
                  for (let index = item.indices.at(-1)!; index < locals.length; index += 1) {
                    const gap = combineForms(item.gap, localGaps[index]!);
                    const key = formKey(gap);
                    if (visited.has(key)) continue;
                    visited.add(key);
                    queue.push({ indices: [...item.indices, index], gap });
                    if (queue.length >= 512) break;
                  }
                }
              }
            }
            if (genericProof) { close(line, genericProof); continue; }
            if (relation?.tag === "var" || (relation?.tag === "app" &&
                !relation.fn.endsWith(".realLe") && !relation.fn.endsWith(".realLess"))) {
              throw new SurfaceError(line.number, "linarith found no checked ordered-additive derivation");
            }
          }
        }
      }
      // A bounded real-order slice of linarith: use the checked order laws
      // before entering the Nat-specific affine procedure. Each candidate is
      // instantiated and replayed by the kernel.
      if (command === "linarith" && current.goal.tag === "pred" && current.goal.args.length === 3) {
        const realKind = (formula: Formula): "realLess" | "realLe" | undefined => {
          if (formula.tag !== "pred" || formula.pred !== "relates" || formula.args.length !== 3) return undefined;
          const graph = formula.args[0]!;
          if (graph.tag !== "app" || graph.args.length !== 0) return undefined;
          return graph.fn.endsWith(".realLess") ? "realLess"
            : graph.fn.endsWith(".realLe") ? "realLe" : undefined;
        };
        const goalRealKind = realKind(current.goal);
        if (goalRealKind) {
          const localOrders = [...current.locals.values()].filter(item =>
            realKind(item.formula));
          const rules = [
            { name: "realLess.implies_le", inputs: ["realLess"], output: "realLe" },
            { name: "realLess.transitive", inputs: ["realLess", "realLess"], output: "realLess" },
            { name: "realLe.transitive", inputs: ["realLe", "realLe"], output: "realLe" },
            { name: "realLe.transitive_less", inputs: ["realLe", "realLess"], output: "realLess" },
            { name: "realLess.transitive_le", inputs: ["realLess", "realLe"], output: "realLess" },
            { name: "realLess.add", inputs: ["realLess", "realLess"], output: "realLess" },
            { name: "realLe.add", inputs: ["realLe", "realLe"], output: "realLe" },
          ];
          let realProof: Proof | undefined;
          for (const rule of rules) {
            if (rule.output !== goalRealKind) continue;
            const name = resolveOptional(rule.name, scope, candidate => kernel.theorems.has(candidate));
            if (!name) continue;
            const choices = localOrders.filter(item => realKind(item.formula) === rule.inputs[0]).slice(0, 32);
            const later = rule.inputs.length === 2
              ? localOrders.filter(item => realKind(item.formula) === rule.inputs[1]).slice(0, 32)
              : [];
            for (const first of choices) {
              const candidates = rule.inputs.length === 1 ? [undefined] : later;
              for (const second of candidates) {
                if (first.formula.tag !== "pred" || (second && second.formula.tag !== "pred")) continue;
                const terms = second && second.formula.tag === "pred"
                  ? rule.name.endsWith(".add")
                    ? [first.formula.args[1]!, first.formula.args[2]!,
                      second.formula.args[1]!, second.formula.args[2]!]
                    : [first.formula.args[1]!, first.formula.args[2]!, second.formula.args[2]!]
                  : [first.formula.args[1]!, first.formula.args[2]!];
                try {
                  let proof = at(theorem(name), ...terms);
                  while (true) {
                    const formula = kernel.checkProof(proof, current.assumptions);
                    if (formula.tag !== "imp" || formula.left.tag !== "pred" ||
                        formula.left.args.length !== 1 || !formula.left.pred.endsWith(".Real")) break;
                    const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
                    if (!evidence) break;
                    proof = impElim(proof, evidence);
                  }
                  proof = impElim(proof, first.proof);
                  if (second) proof = impElim(proof, second.proof);
                  if (formulaEquals(kernel.checkProof(proof, current.assumptions), current.goal)) {
                    realProof = proof;
                    break;
                  }
                } catch { /* This candidate does not fit the checked goal. */ }
              }
              if (realProof) break;
            }
            if (realProof) break;
          }
          // Prove affine real goals by composing checked order laws. The
          // decomposition follows the expression tree, so subtraction may
          // occur on either side and at any depth. The kernel checks every
          // instantiated law and every intermediate order proof.
          if (!realProof) {
            const binary = (term: Term, suffix: string): readonly [Term, Term] | undefined =>
              term.tag === "app" && term.fn.endsWith(`.${suffix}`) && term.args.length === 2
                ? [term.args[0]!, term.args[1]!]
                : suffix === "realAddValue" && term.tag === "app" && term.fn.endsWith(".Algebra.call2") &&
                  term.args.length === 3 && term.args[0]?.tag === "app" &&
                  term.args[0].fn.endsWith(".realAdd")
                  ? [term.args[1]!, term.args[2]!] : undefined;
            const unary = (term: Term, suffix: string): Term | undefined =>
              term.tag === "app" && term.fn.endsWith(`.${suffix}`) && term.args.length === 1
                ? term.args[0]!
                : suffix === "realNegValue" && term.tag === "app" && term.fn === "apply" &&
                  term.args.length === 2 && term.args[0]?.tag === "app" &&
                  term.args[0].fn.endsWith(".realNeg")
                  ? term.args[1]! : undefined;
            const checkedRule = (name: string, terms: readonly Term[], premises: readonly Proof[]): Proof | undefined => {
              const resolved = resolveOptional(name, scope, candidate => kernel.theorems.has(candidate));
              if (!resolved) return undefined;
              try {
                let proof: Proof = at(theorem(resolved), ...terms);
                for (const premise of premises) {
                  while (true) {
                    const formula = kernel.checkProof(proof, current.assumptions);
                    if (formula.tag !== "imp" || formula.left.tag !== "pred" ||
                        formula.left.args.length !== 1 || !formula.left.pred.endsWith(".Real")) break;
                    const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
                    if (!evidence) return undefined;
                    proof = impElim(proof, evidence);
                  }
                  proof = impElim(proof, premise);
                }
                while (true) {
                  const formula = kernel.checkProof(proof, current.assumptions);
                  if (formula.tag !== "imp" || formula.left.tag !== "pred" ||
                      formula.left.args.length !== 1 || !formula.left.pred.endsWith(".Real")) break;
                  const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
                  if (!evidence) return undefined;
                  proof = impElim(proof, evidence);
                }
                return proof;
              } catch { return undefined; }
            };
            const graphs = new Map<"realLess" | "realLe", Term>();
            for (const local of localOrders) {
              const kind = realKind(local.formula);
              if (kind && local.formula.tag === "pred") graphs.set(kind, local.formula.args[0]!);
            }
            graphs.set(goalRealKind, current.goal.args[0]!);
            for (const kind of ["realLess", "realLe"] as const) if (!graphs.has(kind)) {
              const name = resolveOptional(kind, scope, candidate => kernel.functions.has(candidate));
              if (name) graphs.set(kind, app(name));
            }
            const order = (kind: "realLess" | "realLe", left: Term, right: Term): Formula =>
              pred("relates", graphs.get(kind) ?? current.goal.args[0]!, left, right);
            const visiting = new Set<string>();
            const proveOrder = (kind: "realLess" | "realLe", left: Term, right: Term, depth: number): Proof | undefined => {
              if (depth > 5) return undefined;
              const target = order(kind, left, right);
              const key = `${kind}|${termCanonical(left)}|${termCanonical(right)}`;
              if (visiting.has(key)) return undefined;
              visiting.add(key);
              try {
                for (const local of localOrders) {
                  if (formulaEquals(local.formula, target) && realKind(local.formula) === kind) return local.proof;
                }
                const rightDifference = binary(right, "realSubValue");
                if (kind === "realLess" && rightDifference && left.tag === "app" &&
                    left.args.length === 0 && left.fn.endsWith(".realZero")) {
                  const premise = proveOrder("realLess", rightDifference[1], rightDifference[0], depth + 1);
                  const equivalence = checkedRule("realLess.iff_pos_sub", [rightDifference[1], rightDifference[0]], []);
                  if (premise && equivalence) {
                    const result = impElim(iffElimLeft(equivalence), premise);
                    if (formulaEquals(kernel.checkProof(result, current.assumptions), target)) return result;
                  }
                }
                if (kind === "realLe" && termEquals(left, right)) {
                  const reflexive = checkedRule("realLe.reflexive", [left], []);
                  if (reflexive && formulaEquals(kernel.checkProof(reflexive, current.assumptions), target)) return reflexive;
                }
                if (kind === "realLe") {
                  const rightSub = binary(right, "realSubValue");
                  const leftSub = binary(left, "realSubValue");
                  if (rightSub && left.tag === "app" && left.args.length === 0 && left.fn.endsWith(".realZero")) {
                    const premise = proveOrder("realLe", rightSub[1], rightSub[0], depth + 1);
                    if (premise) {
                      const result = checkedRule("realSubValue.nonnegative_of_le", [rightSub[1], rightSub[0]], [premise]);
                      if (result && formulaEquals(kernel.checkProof(result, current.assumptions), target)) return result;
                    }
                  }
                  if (leftSub && rightSub) {
                    const first = proveOrder("realLe", leftSub[0], rightSub[0], depth + 1);
                    const second = termEquals(leftSub[1], rightSub[1])
                      ? proveOrder("realLe", leftSub[1], leftSub[1], depth + 1)
                      : proveOrder("realLe", rightSub[1], leftSub[1], depth + 1);
                    if (first && second) {
                      const result = checkedRule("realSubValue.le",
                        [leftSub[0], leftSub[1], rightSub[0], rightSub[1]], [first, second]);
                      if (result && formulaEquals(kernel.checkProof(result, current.assumptions), target)) return result;
                    }
                  }
                  const negLeft = unary(left, "realNegValue");
                  const negRight = unary(right, "realNegValue");
                  if (negLeft && negRight) {
                    const premise = proveOrder("realLe", negRight, negLeft, depth + 1);
                    if (premise) {
                      const result = checkedRule("realLe.neg_reverse", [negRight, negLeft], [premise]);
                      if (result && formulaEquals(kernel.checkProof(result, current.assumptions), target)) return result;
                    }
                  }
                }
                if (kind === "realLess") {
                  const leftSub = binary(left, "realSubValue");
                  const rightSub = binary(right, "realSubValue");
                  if (leftSub && rightSub && termEquals(leftSub[1], rightSub[1])) {
                    const premise = proveOrder("realLess", leftSub[0], rightSub[0], depth + 1);
                    if (premise) {
                      const result = checkedRule("realSubValue.lt_left",
                        [leftSub[0], rightSub[0], leftSub[1]], [premise]);
                      if (result && formulaEquals(kernel.checkProof(result, current.assumptions), target)) return result;
                    }
                  }
                }
                const leftAdd = binary(left, "realAddValue");
                const rightAdd = binary(right, "realAddValue");
                if (leftAdd && rightAdd) {
                  const first = proveOrder(kind, leftAdd[0], rightAdd[0], depth + 1);
                  const second = proveOrder(kind, leftAdd[1], rightAdd[1], depth + 1);
                  if (first && second) {
                    const rule = kind === "realLe" ? "realLe.add" : "realLess.add";
                    const result = checkedRule(rule,
                      [leftAdd[0], rightAdd[0], leftAdd[1], rightAdd[1]], [first, second]);
                    if (result && formulaEquals(kernel.checkProof(result, current.assumptions), target)) return result;
                  }
                }
                for (const local of localOrders) {
                  if (local.formula.tag !== "pred" || !termEquals(local.formula.args[1]!, left)) continue;
                  const middle = local.formula.args[2]!;
                  const firstKind = realKind(local.formula);
                  const rule = kind === "realLe" && firstKind === "realLe" ? "realLe.transitive"
                    : kind === "realLess" && firstKind === "realLe" ? "realLe.transitive_less"
                      : kind === "realLess" && firstKind === "realLess" ? "realLess.transitive_le" : undefined;
                  if (!rule) continue;
                  const second = proveOrder(kind === "realLe" ? "realLe" : firstKind === "realLe" ? "realLess" : "realLe",
                    middle, right, depth + 1);
                  if (!second) continue;
                  const result = checkedRule(rule, [left, middle, right], [local.proof, second]);
                  if (result && formulaEquals(kernel.checkProof(result, current.assumptions), target)) return result;
                }
                return undefined;
              } finally { visiting.delete(key); }
            };
            realProof = proveOrder(goalRealKind, current.goal.args[1]!, current.goal.args[2]!, 0);
            if (!realProof && goalRealKind === "realLe") {
              // Search a small collection of checked consequences, comparing
              // their affine forms before attempting algebraic equality proof.
              // This permits associative/commutative rearrangement and
              // cancellation without asking the kernel to trust normalization.
              const goalLeft = current.goal.args[1]!;
              const goalRight = current.goal.args[2]!;
              type Affine = Map<string, bigint>;
              const affine = (term: Term): Affine => {
                const add = (left: Affine, right: Affine, sign = 1n): Affine => {
                  const result = new Map(left);
                  for (const [key, value] of right) {
                    const next = (result.get(key) ?? 0n) + sign * value;
                    if (next === 0n) result.delete(key); else result.set(key, next);
                  }
                  return result;
                };
                if (term.tag === "app" && term.args.length === 0 && term.fn.endsWith(".realZero")) return new Map();
                const sum = binary(term, "realAddValue");
                if (sum) return add(affine(sum[0]), affine(sum[1]));
                const sub = binary(term, "realSubValue");
                if (sub) return add(affine(sub[0]), affine(sub[1]), -1n);
                const neg = unary(term, "realNegValue");
                if (neg) return add(new Map(), affine(neg), -1n);
                return new Map([[termCanonical(term), 1n]]);
              };
              const sameAffine = (left: Term, right: Term): boolean => {
                const a = affine(left);
                const b = affine(right);
                return a.size === b.size && [...a].every(([key, value]) => b.get(key) === value);
              };
              const realRewriteNames = [
                "realAddValue.associative", "realAddValue.commutative",
                "realAddValue.zero_left", "realAddValue.zero_right",
                "realAddValue.neg_left", "realAddValue.neg_right",
                "realNegValue.involutive", "realNegValue.add", "realNegValue.zero",
                "realSubValue.add_cancel_left", "realSubValue.add_cancel_right",
                "realSubValue.add_right_cancel", "realSubValue.zero_left", "realSubValue.zero_right",
              ];
              let realRewrites: PreparedRewrites | undefined;
              const proveAffineEquality = (left: Term, right: Term): Proof | undefined => {
                if (termEquals(left, right)) return refl(left);
                if (!sameAffine(left, right)) return undefined;
                try {
                  realRewrites ??= prepareRewrites(kernel, resolveRules(kernel, realRewriteNames, line.number, scope));
                  return settle(kernel, eq(left, right), {
                    using: realRewrites, assumptions: current.assumptions, visibility,
                    useContextEqualities: false, fuel: 4_000,
                  });
                } catch { return undefined; }
              };
              const align = (candidate: Proof): Proof | undefined => {
                const formula = kernel.checkProof(candidate, current.assumptions);
                if (formula.tag !== "pred" || realKind(formula) !== "realLe") return undefined;
                const left = formula.args[1]!;
                const right = formula.args[2]!;
                if (!sameAffine(left, goalLeft) || !sameAffine(right, goalRight)) return undefined;
                const leftEq = proveAffineEquality(left, goalLeft);
                const rightEq = proveAffineEquality(right, goalRight);
                if (!leftEq || !rightEq) return undefined;
                let variable = "__realAffine";
                const forbidden = new Set([...freeTermVariables(left), ...freeTermVariables(right),
                  ...freeTermVariables(goalLeft), ...freeTermVariables(goalRight)]);
                while (forbidden.has(variable)) variable += "_";
                const shiftedLeft = eqElim(leftEq, variable,
                  order("realLe", v(variable), right), candidate);
                const shiftedRight = eqElim(rightEq, variable,
                  order("realLe", goalLeft, v(variable)), shiftedLeft);
                return formulaEquals(kernel.checkProof(shiftedRight, current.assumptions), current.goal)
                  ? shiftedRight : undefined;
              };
              const parts = new Map<string, Term>();
              const collect = (term: Term, depth: number): void => {
                if (depth > 5 || parts.size > 24) return;
                parts.set(termCanonical(term), term);
                const pair = binary(term, "realAddValue") ?? binary(term, "realSubValue");
                if (pair) { collect(pair[0], depth + 1); collect(pair[1], depth + 1); }
              };
              collect(goalLeft, 0);
              collect(goalRight, 0);
              const addition = [...parts.values()].find(item => binary(item, "realAddValue") &&
                item.tag === "app" && item.fn.endsWith(".Algebra.call2"));
              const addGraph = addition?.tag === "app" ? addition.args[0] : undefined;
              const addFn = addition?.tag === "app" ? addition.fn : undefined;
              const realAdd = resolveOptional("realAdd", scope, candidate => kernel.functions.has(candidate));
              const addTerm = (left: Term, right: Term): Term | undefined =>
                addFn && (addGraph ?? realAdd) ? app(addFn, addGraph ?? app(realAdd!), left, right) : undefined;
              const subName = resolveOptional("realSubValue", scope, candidate => kernel.functions.has(candidate));
              const subTerm = (left: Term, right: Term): Term | undefined => subName ? app(subName, left, right) : undefined;
              const available = localOrders.filter(item => realKind(item.formula) === "realLe" && item.formula.tag === "pred").slice(0, 16);
              const bases: Proof[] = available.map(item => item.proof);
              for (const first of available) for (const second of available) {
                if (first.formula.tag !== "pred" || second.formula.tag !== "pred") continue;
                const combined = checkedRule("realLe.add", [first.formula.args[1]!, first.formula.args[2]!,
                  second.formula.args[1]!, second.formula.args[2]!], [first.proof, second.proof]);
                if (combined) bases.push(combined);
              }
              for (const base of bases) {
                realProof = align(base);
                if (realProof) break;
                const formula = kernel.checkProof(base, current.assumptions);
                if (formula.tag !== "pred") continue;
                for (const part of parts.values()) {
                  const leftSum = addTerm(formula.args[1]!, part);
                  const rightSum = addTerm(formula.args[2]!, part);
                  if (leftSum && rightSum && sameAffine(leftSum, goalLeft) && sameAffine(rightSum, goalRight)) {
                    const translated = checkedRule("realLe.add_right",
                      [formula.args[1]!, formula.args[2]!, part], [base]);
                    if (translated && (realProof = align(translated))) break;
                  }
                  const leftSub = subTerm(formula.args[1]!, part);
                  const rightSub = subTerm(formula.args[2]!, part);
                  if (leftSub && rightSub && sameAffine(leftSub, goalLeft) && sameAffine(rightSub, goalRight)) {
                    const translated = checkedRule("realSubValue.le_left",
                      [formula.args[1]!, formula.args[2]!, part], [base]);
                    if (translated && (realProof = align(translated))) break;
                  }
                }
                if (realProof) break;
              }
            }
          }
          if (realProof) { close(line, realProof); continue; }
          throw new SurfaceError(line.number, "linarith found no checked real-order derivation" +
            unplacedAtomsClause(unplacedReal?.() ?? [], "real", "ℝ", "Real"));
        }
      }
      const presentation = naturalLinearArithmeticPresentation(kernel, line.number, scope);
      const dischargeArithmeticTypes = (proof: Proof, terms: readonly Term[]): Proof | undefined => {
        let result = at(proof, ...terms);
        while (true) {
          const formula = kernel.checkProof(result, current.assumptions);
          if (formula.tag !== "imp" || formula.left.tag !== "pred" || formula.left.args.length !== 1) break;
          const evidence = refinements.prove(formula.left.args[0]!, formula.left.pred);
          if (!evidence) return undefined;
          result = impElim(result, evidence);
        }
        return result;
      };
      const comparisonKind = (formula: Formula): "lt" | "le" | undefined =>
        formula.tag === "pred" && formula.args.length === 2
          ? formula.pred === presentation.less ? "lt"
            : formula.pred === presentation.lessEqual ? "le" : undefined
          : undefined;
      const goalKind = comparisonKind(current.goal);
      if (goalKind && current.goal.tag === "pred") {
        interface LinearForm { readonly coefficients: Map<string, bigint>; readonly constant: bigint }
        const atomTerms = new Map<string, Term>();
        const plus = (left: LinearForm, right: LinearForm): LinearForm => {
          const coefficients = new Map(left.coefficients);
          for (const [atom, coefficient] of right.coefficients) {
            const sum = (coefficients.get(atom) ?? 0n) + coefficient;
            if (sum === 0n) coefficients.delete(atom); else coefficients.set(atom, sum);
          }
          return { coefficients, constant: left.constant + right.constant };
        };
        const scale = (coefficient: bigint, form: LinearForm): LinearForm => ({
          coefficients: new Map([...form.coefficients].flatMap(([atom, value]) => coefficient * value === 0n
            ? [] : [[atom, coefficient * value] as const])),
          constant: coefficient * form.constant,
        });
        const negate = (form: LinearForm): LinearForm => scale(-1n, form);
        const linearize = (term: Term): LinearForm => {
          const value = naturalValue(term);
          if (value !== undefined) return { coefficients: new Map(), constant: value };
          if (term.tag === "app" && term.fn === presentation.add && term.args.length === 2) {
            return plus(linearize(term.args[0]!), linearize(term.args[1]!));
          }
          if (term.tag === "app" && term.fn === presentation.successor && term.args.length === 1) {
            return plus(linearize(term.args[0]!), { coefficients: new Map(), constant: 1n });
          }
          if (term.tag === "app" && term.fn === presentation.mul && term.args.length === 2) {
            const leftValue = naturalValue(term.args[0]!);
            if (leftValue !== undefined) return scale(leftValue, linearize(term.args[1]!));
            const rightValue = naturalValue(term.args[1]!);
            if (rightValue !== undefined) return scale(rightValue, linearize(term.args[0]!));
          }
          const key = termCanonical(term);
          atomTerms.set(key, term);
          return { coefficients: new Map([[key, 1n]]), constant: 0n };
        };
        const difference = (left: Term, right: Term): LinearForm =>
          plus(linearize(right), negate(linearize(left)));
        const formKey = (form: LinearForm): string => [
          `#:${form.constant}`,
          ...[...form.coefficients].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)
            .map(([atom, coefficient]) => `${atom}:${coefficient}`),
        ].join("|");
        const goalLeft = current.goal.args[0]!;
        const goalRight = current.goal.args[1]!;
        const goalVariables = freeFormulaVariables(current.goal);
        const equalityFacts: Proof[] = [];
        for (const local of current.locals.values()) {
          if (local.formula.tag === "eq" && !termEquals(local.formula.left, local.formula.right) &&
              [...freeFormulaVariables(local.formula)].some(variable => goalVariables.has(variable))) {
            equalityFacts.push(local.proof);
          }
        }
        const ringRules = preparedRingRules(kernel, line.number, scope);
        const dischargeTypes = dischargeArithmeticTypes;
        const addAssociative = resolveProof(kernel, "Grace.Core.Nat.Algebra.add.associative", line.number, scope);
        const addCommutative = resolveProof(kernel, "Grace.Core.Nat.Algebra.add.commutative", line.number, scope);
        const mulCommutative = resolveProof(kernel, "Grace.Core.Nat.Algebra.mul.commutative", line.number, scope);
        const scalarRules = resolveRules(kernel, [
          "mul", "Grace.Core.Nat.Algebra.add.right_unit",
        ], line.number, scope);
        interface AdditiveNormalForm { readonly leaves: readonly Term[]; readonly term: Term; readonly proof: Proof }
        const additiveTerm = (leaves: readonly Term[]): Term => leaves.length === 0 ? nat(0)
          : leaves.slice(0, -1).reduceRight<Term>((tail, head) => app(presentation.add, head, tail), leaves.at(-1)!);
        const appendAdditive = (left: readonly Term[], right: readonly Term[]): Proof => {
          const rightTerm = additiveTerm(right);
          const visit = (leaves: readonly Term[]): Proof => {
            if (leaves.length <= 1) return refl(app(presentation.add, leaves[0]!, rightTerm));
            const head = leaves[0]!;
            const tail = leaves.slice(1);
            const tailTerm = additiveTerm(tail);
            const associative = dischargeTypes(addAssociative, [tailTerm, rightTerm, head]);
            if (!associative) throw new SurfaceError(line.number, "arith could not type additive reassociation");
            const rest = visit(tail);
            return calc(associative, congr(presentation.add, refl(head), rest));
          };
          return visit(left);
        };
        const swapAdditive = (leaves: readonly Term[], index: number): Proof => {
          if (index > 0) return congr(
            presentation.add, refl(leaves[0]!), swapAdditive(leaves.slice(1), index - 1),
          );
          const first = leaves[0]!;
          const second = leaves[1]!;
          if (leaves.length === 2) {
            const commutative = dischargeTypes(addCommutative, [second, first]);
            if (!commutative) throw new SurfaceError(line.number, "arith could not type additive commutativity");
            return commutative;
          }
          const tail = additiveTerm(leaves.slice(2));
          const swap = dischargeTypes(
            resolveProof(kernel, "Grace.Core.Nat.Algebra.add.swap", line.number, scope),
            [second, tail, first],
          );
          if (!swap) throw new SurfaceError(line.number, "arith could not type additive exchange");
          return swap;
        };
        const compareLeaves = (left: Term, right: Term): number => {
          const leftValue = naturalValue(left);
          const rightValue = naturalValue(right);
          if (leftValue !== undefined && rightValue !== undefined) return leftValue < rightValue ? -1 : leftValue > rightValue ? 1 : 0;
          if (leftValue !== undefined) return -1;
          if (rightValue !== undefined) return 1;
          const leftKey = termCanonical(left);
          const rightKey = termCanonical(right);
          return leftKey < rightKey ? -1 : leftKey > rightKey ? 1 : 0;
        };
        const sortAdditive = (input: readonly Term[]): AdditiveNormalForm => {
          const leaves = [...input];
          let term = additiveTerm(leaves);
          let proof: Proof = refl(term);
          for (let target = 0; target < leaves.length; target += 1) {
            let selected = target;
            for (let candidate = target + 1; candidate < leaves.length; candidate += 1) {
              if (compareLeaves(leaves[candidate]!, leaves[selected]!) < 0) selected = candidate;
            }
            while (selected > target) {
              const exchange = swapAdditive(leaves, selected - 1);
              proof = calc(proof, exchange);
              [leaves[selected - 1], leaves[selected]] = [leaves[selected]!, leaves[selected - 1]!];
              selected -= 1;
            }
          }
          term = additiveTerm(leaves);
          return { leaves, term, proof };
        };
        const collapseAdditiveConstants = (input: AdditiveNormalForm): AdditiveNormalForm => {
          const leaves = [...input.leaves];
          let proof = input.proof;
          let count = 0;
          while (count < leaves.length && naturalValue(leaves[count]!) !== undefined) count += 1;
          while (count > 1) {
            const first = leaves[0]!;
            const second = leaves[1]!;
            const rest = leaves.slice(2);
            const restTerm = additiveTerm(rest);
            const sum = (naturalValue(first)! + naturalValue(second)!).toString();
            const computed = kernel.proveComputation(app(presentation.add, first, second), nat(sum));
            if (rest.length === 0) proof = calc(proof, computed);
            else {
              const associative = dischargeTypes(addAssociative, [second, restTerm, first]);
              if (!associative) throw new SurfaceError(line.number, "arith could not type constant reassociation");
              const grouped = symm(associative);
              const folded = congr(presentation.add, computed, refl(restTerm));
              proof = calc(proof, grouped, folded);
            }
            leaves.splice(0, 2, nat(sum));
            count -= 1;
          }
          // The search linearizer discards zero constants. Its certificate
          // normalizer must do the same, using the checked additive identity.
          if (leaves.length > 1 && naturalValue(leaves[0]!) === 0n) {
            const rest = additiveTerm(leaves.slice(1));
            const identity = dischargeTypes(
              resolveProof(kernel, "Grace.Core.Nat.Rec.add.left_unit", line.number, scope), [rest],
            );
            if (!identity) throw new SurfaceError(line.number, "arith could not type additive identity");
            proof = calc(proof, identity);
            leaves.shift();
          }
          return { leaves, term: additiveTerm(leaves), proof };
        };
        const normalizeAdditive = (term: Term): AdditiveNormalForm => {
          if (term.tag === "app" && term.fn === presentation.successor && term.args.length === 1) {
            const argument = term.args[0]!;
            const expansion = dischargeTypes(
              resolveProof(kernel, "Grace.Core.Nat.Algebra.add.right_one", line.number, scope), [argument],
            );
            if (!expansion) throw new SurfaceError(line.number, "arith could not type successor expansion");
            const normalized = normalizeAdditive(app(presentation.add, argument, nat(1)));
            return { ...normalized, proof: calc(symm(expansion), normalized.proof) };
          }
          if (term.tag === "app" && term.fn === presentation.mul && term.args.length === 2) {
            const leftValue = naturalValue(term.args[0]!);
            const rightValue = naturalValue(term.args[1]!);
            if (leftValue !== undefined || rightValue !== undefined) {
              const coefficient = leftValue ?? rightValue!;
              if (coefficient > 4_096n) throw new SurfaceError(line.number, "arith scalar expansion exceeds 4,096");
              const atom = leftValue !== undefined ? term.args[1]! : term.args[0]!;
              const repeated = Array.from({ length: Number(coefficient) }, () => atom);
              const expanded = additiveTerm(repeated);
              let expansion: Proof;
              if (leftValue !== undefined) {
                expansion = settle(kernel, eq(term, expanded), {
                  using: scalarRules, assumptions: current.assumptions, facts: equalityFacts, fuel: 50_000, visibility,
                });
              } else {
                const commute = dischargeTypes(mulCommutative, [term.args[1]!, term.args[0]!]);
                if (!commute) throw new SurfaceError(line.number, "arith could not type scalar commutativity");
                const unfolded = settle(kernel, eq(app(presentation.mul, term.args[1]!, term.args[0]!), expanded), {
                  using: scalarRules, assumptions: current.assumptions, facts: equalityFacts, fuel: 50_000, visibility,
                });
                expansion = calc(commute, unfolded);
              }
              const normalized = normalizeAdditive(expanded);
              return { leaves: normalized.leaves, term: normalized.term, proof: calc(expansion, normalized.proof) };
            }
          }
          if (term.tag !== "app" || term.fn !== presentation.add || term.args.length !== 2) {
            return { leaves: [term], term, proof: refl(term) };
          }
          const left = normalizeAdditive(term.args[0]!);
          const right = normalizeAdditive(term.args[1]!);
          const congruence = congr(presentation.add, left.proof, right.proof);
          const reassociated = appendAdditive(left.leaves, right.leaves);
          const sorted = sortAdditive([...left.leaves, ...right.leaves]);
          const collapsed = collapseAdditiveConstants(sorted);
          return {
            leaves: collapsed.leaves, term: collapsed.term,
            proof: calc(congruence, reassociated, collapsed.proof),
          };
        };
        const proveTermEquality = (left: Term, right: Term): Proof => {
          if (termEquals(left, right)) return refl(left);
          if (freeTermVariables(left).size === 0 && freeTermVariables(right).size === 0) {
            try { return kernel.proveComputation(left, right); } catch {}
          }
          try {
            return settle(kernel, eq(left, right), {
              using: ringRules, assumptions: current.assumptions, facts: equalityFacts, visibility,
              useContextEqualities: false, fuel: 50_000,
            });
          } catch {
            const normalizedLeft = normalizeAdditive(left);
            const normalizedRight = normalizeAdditive(right);
            if (!termEquals(normalizedLeft.term, normalizedRight.term)) throw new SurfaceError(line.number, "arith certificate normalization disagrees with its linear form");
            return calc(normalizedLeft.proof, symm(normalizedRight.proof));
          }
        };
        const typed = (proof: Proof, terms: readonly Term[]): Proof | undefined => {
          return dischargeTypes(proof, terms);
        };
        interface LinearComparison {
          readonly left: Term;
          readonly right: Term;
          readonly form: LinearForm;
          readonly proof: Proof;
        }
        const comparison = (left: Term, right: Term, proof: Proof): LinearComparison =>
          ({ left, right, form: difference(left, right), proof });
        const strictToWeak = (left: Term, right: Term, proof: Proof): LinearComparison | undefined => {
          const gap = typed(presentation.strictGap, [left, right]);
          if (!gap) return undefined;
          // a + 1 as the lemma states it, succ(a), at whatever a.
          const gapLeft = app(presentation.successor, left);
          return comparison(gapLeft, right, impElim(iffElimLeft(gap), proof));
        };
        const originals: LinearComparison[] = [];
        for (const local of current.locals.values()) {
          const kind = comparisonKind(local.formula);
          if (!kind || local.formula.tag !== "pred") continue;
          const left = local.formula.args[0]!;
          const right = local.formula.args[1]!;
          const item = kind === "le" ? comparison(left, right, local.proof) : strictToWeak(left, right, local.proof);
          if (item) originals.push(item);
        }
        // A denied bound in the context, `¬(a ≤ b)` or `¬(a < b)`, is the
        // opposite bound, as the negated goal is.
        for (const local of current.locals.values()) {
          const formula = local.formula;
          if (formula.tag !== "imp" || formula.right.tag !== "bottom" || formula.left.tag !== "pred") continue;
          const kind = comparisonKind(formula.left);
          if (!kind) continue;
          const [left, right] = formula.left.args as [Term, Term];
          if (kind === "le") {
            const theoremProof = typed(presentation.lessOfNotLessEqual, [left, right]);
            const item = theoremProof ? strictToWeak(right, left, impElim(theoremProof, local.proof)) : undefined;
            if (item) originals.push(item);
          } else {
            const theoremProof = typed(presentation.lessEqualOfNotLess, [left, right]);
            if (theoremProof) originals.push(comparison(right, left, impElim(theoremProof, local.proof)));
          }
        }
        const equalityToComparison = (left: Term, right: Term, proof: Proof): LinearComparison | undefined => {
          const reflexive = typed(presentation.lessEqualReflexive, [left]);
          if (!reflexive) return undefined;
          let variable = "__arithEquality";
          const forbidden = new Set([...freeTermVariables(left), ...freeTermVariables(right)]);
          while (forbidden.has(variable)) variable += "_";
          return comparison(left, right, eqElim(
            proof, variable, pred(presentation.lessEqual, left, v(variable)), reflexive,
          ));
        };
        // An equation whose side the prover cannot type, t = 1 for an opaque
        // t with no Nat(t) in reach, cannot enter as two comparisons; it
        // still substitutes that side into the comparison facts, which is
        // what rewriting by hand does, and asks nothing of t.
        const substituted = (source: Term, target: Term, equality: Proof): void => {
          if (naturalValue(source) !== undefined) return;
          for (const local of current.locals.values()) {
            const kind = comparisonKind(local.formula);
            if (!kind || local.formula.tag !== "pred") continue;
            const left = replaceSubterm(local.formula.args[0]!, source, target);
            const right = replaceSubterm(local.formula.args[1]!, source, target);
            if (left === local.formula.args[0] && right === local.formula.args[1]) continue;
            let variable = "__arithSubstituted";
            const forbidden = new Set([...freeFormulaVariables(local.formula), ...freeTermVariables(target)]);
            while (forbidden.has(variable)) variable += "_";
            const motive = pred(local.formula.pred,
              replaceSubterm(local.formula.args[0]!, source, v(variable)),
              replaceSubterm(local.formula.args[1]!, source, v(variable)));
            const proof = eqElim(equality, variable, motive, local.proof);
            const item = kind === "le" ? comparison(left, right, proof) : strictToWeak(left, right, proof);
            if (item) originals.push(item);
          }
        };
        for (const local of current.locals.values()) {
          if (local.formula.tag !== "eq") continue;
          const forward = equalityToComparison(local.formula.left, local.formula.right, local.proof);
          const backward = equalityToComparison(local.formula.right, local.formula.left, symm(local.proof));
          if (forward) originals.push(forward);
          else substituted(local.formula.left, local.formula.right, local.proof);
          if (backward) originals.push(backward);
          else substituted(local.formula.right, local.formula.left, symm(local.proof));
        }
        const negatedGoal = assume(not(current.goal));
        let opposite: LinearComparison | undefined;
        if (goalKind === "le") {
          const theoremProof = typed(presentation.lessOfNotLessEqual, [goalLeft, goalRight]);
          if (theoremProof) opposite = strictToWeak(goalRight, goalLeft, impElim(theoremProof, negatedGoal));
        } else {
          const theoremProof = typed(presentation.lessEqualOfNotLess, [goalLeft, goalRight]);
          if (theoremProof) opposite = comparison(goalRight, goalLeft, impElim(theoremProof, negatedGoal));
        }
        if (!opposite) {
          atomTerms.clear();
          linearize(goalLeft);
          linearize(goalRight);
          const unplaced = [...atomTerms.values()].filter(atom => !refinements.prove(atom, "Nat"));
          throw new SurfaceError(line.number, "arith could not construct the negated comparison" +
            unplacedAtomsClause(unplaced, "a natural number", "ℕ", "Nat"));
        }
        originals.push(opposite);

        const addComparisons = (left: LinearComparison, right: LinearComparison): LinearComparison | undefined => {
          const terms = [left.left, left.right, right.left, right.right] as const;
          let proof = typed(presentation.addLessEqualLessEqual, terms);
          if (!proof) return undefined;
          proof = impElim(impElim(proof, left.proof), right.proof);
          return {
            left: app(presentation.add, left.left, right.left),
            right: app(presentation.add, left.right, right.right),
            form: plus(left.form, right.form), proof,
          };
        };
        const scaleComparison = (source: LinearComparison, coefficient: bigint): LinearComparison | undefined => {
          if (coefficient <= 0n) return undefined;
          let remaining = coefficient;
          let power = source;
          let result: LinearComparison | undefined;
          while (remaining > 0n) {
            if (remaining & 1n) {
              result = result ? addComparisons(result, power) : power;
              if (!result) return undefined;
            }
            remaining >>= 1n;
            if (remaining > 0n) {
              power = addComparisons(power, power)!;
              if (!power) return undefined;
            }
          }
          return result;
        };
        const gcd = (left: bigint, right: bigint): bigint => {
          let a = left < 0n ? -left : left;
          let b = right < 0n ? -right : right;
          while (b) [a, b] = [b, a % b];
          return a;
        };
        const deduplicate = (items: readonly LinearComparison[]): LinearComparison[] => {
          const unique = new Map<string, LinearComparison>();
          for (const item of items) if (!unique.has(formKey(item.form))) unique.set(formKey(item.form), item);
          return [...unique.values()];
        };
        // Integer tightening: when every atom coefficient of a comparison
        // shares a factor g, divide through and round the constant, which is
        // what makes the elimination exact over the naturals. The certificate
        // cancels the common atom part, then applies the floor or ceiling
        // quotient lemma with a computed quotient.
        const quotientFloor = resolveOptional("LessEqual.quotient_floor", scope, candidate => kernel.theorems.has(candidate));
        const quotientCeiling = resolveOptional("LessEqual.quotient_ceiling", scope, candidate => kernel.theorems.has(candidate));
        const quotientName = resolveOptional("quotientNat", scope, candidate => kernel.functions.has(candidate));
        const scaledSum = (entries: readonly (readonly [string, bigint])[]): Term => {
          const parts = [...entries].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0).map(([atom, coefficient]) => {
            const term = atomTerms.get(atom)!;
            return coefficient === 1n ? term : app(presentation.mul, nat(coefficient.toString()), term);
          });
          return parts.length === 0 ? nat(0) : parts.slice(1).reduce<Term>((sum, term) => app(presentation.add, sum, term), parts[0]!);
        };
        const tighten = (item: LinearComparison): LinearComparison | undefined => {
          if (!quotientFloor || !quotientCeiling || !quotientName) return undefined;
          const entries = [...item.form.coefficients].filter(([, coefficient]) => coefficient !== 0n);
          if (entries.length === 0) return undefined;
          let g = 0n;
          for (const [, coefficient] of entries) g = gcd(g, coefficient);
          if (g <= 1n || item.form.constant % g === 0n) return undefined;
          try {
            const leftForm = linearize(item.left);
            const rightForm = linearize(item.right);
            const atoms = new Set([...leftForm.coefficients.keys(), ...rightForm.coefficients.keys()]);
            const common: [string, bigint][] = [];
            const lower: [string, bigint][] = [];
            const upper: [string, bigint][] = [];
            for (const atom of atoms) {
              const a = leftForm.coefficients.get(atom) ?? 0n;
              const b = rightForm.coefficients.get(atom) ?? 0n;
              const shared = a < b ? a : b;
              if (shared > 0n) common.push([atom, shared]);
              if (a > b) lower.push([atom, (a - b) / g]);
              if (b > a) upper.push([atom, (b - a) / g]);
            }
            const C = scaledSum(common);
            const Q = scaledSum(lower);
            const P = scaledSum(upper);
            const k = app(presentation.successor, nat((g - 1n).toString()));
            const cL = leftForm.constant;
            const cR = rightForm.constant;
            const add = (x: Term, y: Term): Term => app(presentation.add, x, y);
            const mul = (x: Term, y: Term): Term => app(presentation.mul, x, y);
            const transport = (left: Term, right: Term): Proof => {
              // item.left ≤ item.right becomes left ≤ right through two term equalities.
              const leftEquality = proveTermEquality(item.left, left);
              const rightEquality = proveTermEquality(item.right, right);
              let variable = "__arithTighten";
              const forbidden = new Set([...freeTermVariables(left), ...freeTermVariables(right)]);
              while (forbidden.has(variable)) variable += "_";
              const first = eqElim(leftEquality, variable, pred(presentation.lessEqual, v(variable), item.right), item.proof);
              return eqElim(rightEquality, variable, pred(presentation.lessEqual, left, v(variable)), first);
            };
            const cancelTwice = (innerLeft: Term, innerRight: Term, constant: Term, proof: Proof): Proof | undefined => {
              const outer = typed(presentation.lessEqualAddLeftCancel, [add(constant, innerLeft), add(constant, innerRight), C]);
              if (!outer) return undefined;
              const inner = typed(presentation.lessEqualAddLeftCancel, [innerLeft, innerRight, constant]);
              if (!inner) return undefined;
              return impElim(inner, impElim(outer, proof));
            };
            let variable = "__arithQuotient";
            const forbidden = new Set([...freeTermVariables(Q), ...freeTermVariables(P)]);
            while (forbidden.has(variable)) variable += "_";
            if (cL <= cR) {
              const d = nat((cR - cL).toString());
              const innerLeft = mul(k, Q);
              const innerRight = add(mul(k, P), d);
              const constant = nat(cL.toString());
              const moved = transport(add(C, add(constant, innerLeft)), add(C, add(constant, innerRight)));
              const cancelled = cancelTwice(innerLeft, innerRight, constant, moved);
              if (!cancelled) return undefined;
              const lemma = typed(theorem(quotientFloor), [Q, P, nat((g - 1n).toString()), d]);
              if (!lemma) return undefined;
              const bounded = impElim(lemma, cancelled);
              const quotientValue = (cR - cL) / g;
              const computed = kernel.proveComputation(app(quotientName, d, k), nat(quotientValue.toString()));
              const result = eqElim(computed, variable, pred(presentation.lessEqual, Q, add(P, v(variable))), bounded);
              return comparison(Q, add(P, nat(quotientValue.toString())), result);
            }
            const e = cL - cR - 1n;
            const eTerm = nat(e.toString());
            const innerLeft = add(mul(k, Q), app(presentation.successor, eTerm));
            const innerRight = mul(k, P);
            const constant = nat(cR.toString());
            const moved = transport(add(C, add(constant, innerLeft)), add(C, add(constant, innerRight)));
            const cancelled = cancelTwice(innerLeft, innerRight, constant, moved);
            if (!cancelled) return undefined;
            const lemma = typed(theorem(quotientCeiling), [Q, P, nat((g - 1n).toString()), eTerm]);
            if (!lemma) return undefined;
            const bounded = impElim(lemma, cancelled);
            const quotientValue = e / g;
            const computed = kernel.proveComputation(app(quotientName, eTerm, k), nat(quotientValue.toString()));
            const result = eqElim(computed, variable,
              pred(presentation.lessEqual, add(Q, app(presentation.successor, v(variable))), P), bounded);
            return comparison(add(Q, app(presentation.successor, nat(quotientValue.toString()))), P, result);
          } catch {
            return undefined;
          }
        };
        const tightened = (item: LinearComparison): LinearComparison => tighten(item) ?? item;
        const eliminate = (input: readonly LinearComparison[]): LinearComparison | undefined => {
          let constraints = deduplicate(input.map(tightened));
          const variables = new Set(constraints.flatMap(item => [...item.form.coefficients.keys()]));
          while (variables.size > 0) {
          let selected: string | undefined;
          let selectedCost: bigint | undefined;
          for (const variable of variables) {
            let positive = 0n;
            let negative = 0n;
            let unitPositive = true;
            let unitNegative = true;
            for (const item of constraints) {
              const coefficient = item.form.coefficients.get(variable) ?? 0n;
              if (coefficient > 0n) { positive += 1n; if (coefficient !== 1n) unitPositive = false; }
              else if (coefficient < 0n) { negative += 1n; if (coefficient !== -1n) unitNegative = false; }
            }
            // An elimination is exact when one side's coefficients are all
            // units; prefer it, then the cheapest projection.
            const exact = unitPositive || unitNegative;
            const cost = (exact ? 0n : 1n << 40n) + positive * negative;
            if (selectedCost === undefined || cost < selectedCost || (cost === selectedCost && variable < selected!)) {
              selected = variable;
              selectedCost = cost;
            }
          }
          const variable = selected!;
          variables.delete(variable);
          const positive = constraints.filter(item => (item.form.coefficients.get(variable) ?? 0n) > 0n);
          const negative = constraints.filter(item => (item.form.coefficients.get(variable) ?? 0n) < 0n);
          const next = constraints.filter(item => !item.form.coefficients.has(variable));
          for (const upper of positive) for (const lower of negative) {
            const upperCoefficient = upper.form.coefficients.get(variable)!;
            const lowerCoefficient = -lower.form.coefficients.get(variable)!;
            const divisor = gcd(upperCoefficient, lowerCoefficient);
            const scaledUpper = scaleComparison(upper, lowerCoefficient / divisor);
            const scaledLower = scaleComparison(lower, upperCoefficient / divisor);
            if (!scaledUpper || !scaledLower) continue;
            const combined = addComparisons(scaledUpper, scaledLower);
            if (combined) next.push(tightened(combined));
            if (next.length > 16_384) {
              throw new SurfaceError(line.number, "arith linear elimination exceeded 16,384 projected constraints");
            }
          }
            constraints = deduplicate(next);
          }
          return constraints.find(item => item.form.coefficients.size === 0 && item.form.constant < 0n);
        };

        // Independent atom components cannot contribute to one another during
        // Fourier-Motzkin elimination. Search the goal component first, then
        // the remaining components for an unrelated contradiction, which keeps
        // explosion valid while avoiding quadratic work on large contexts.
        interface ConstraintComponent {
          readonly items: LinearComparison[];
          readonly atoms: Set<string>;
          containsGoal: boolean;
        }
        const components: ConstraintComponent[] = [];
        for (const item of originals) {
          const atoms = new Set(item.form.coefficients.keys());
          const touching = components.filter(component =>
            [...atoms].some(atom => component.atoms.has(atom)));
          if (touching.length === 0) {
            components.push({ items: [item], atoms, containsGoal: item === opposite });
            continue;
          }
          const target = touching[0]!;
          target.items.push(item);
          atoms.forEach(atom => target.atoms.add(atom));
          target.containsGoal ||= item === opposite;
          for (const merged of touching.slice(1)) {
            target.items.push(...merged.items);
            merged.atoms.forEach(atom => target.atoms.add(atom));
            target.containsGoal ||= merged.containsGoal;
            components.splice(components.indexOf(merged), 1);
          }
        }
        components.sort((left, right) => Number(right.containsGoal) - Number(left.containsGoal));
        let contradiction: LinearComparison | undefined;
        for (const component of components) {
          const constraints = [...component.items];
          // Nat atoms are nonnegative. These constraints make each projection
          // faithful to the carrier's lower bound without coupling components.
          for (const key of component.atoms) {
            const term = atomTerms.get(key)!;
            const zero = typed(presentation.lessEqualZero, [term]);
            if (zero) constraints.push({
              left: nat(0), right: term,
              form: { coefficients: new Map([[key, 1n]]), constant: 0n }, proof: zero,
            });
          }
          contradiction = eliminate(constraints);
          if (contradiction) break;
        }
        if (!contradiction) throw new SurfaceError(line.number, "arith found no linear arithmetic contradiction");

        const leftForm = linearize(contradiction.left);
        const rightForm = linearize(contradiction.right);
        const atoms = [...new Set([...leftForm.coefficients.keys(), ...rightForm.coefficients.keys()])].sort();
        const commonParts: Term[] = [];
        for (const atom of atoms) {
          const coefficient = leftForm.coefficients.get(atom) ?? 0n;
          if (coefficient !== (rightForm.coefficients.get(atom) ?? 0n) || coefficient < 0n) {
            throw new SurfaceError(line.number, "arith produced a malformed ground projection");
          }
          if (coefficient === 0n) continue;
          const term = atomTerms.get(atom)!;
          commonParts.push(coefficient === 1n ? term : app(presentation.mul, nat(coefficient.toString()), term));
        }
        const common = commonParts.length === 0 ? nat(0) : commonParts.slice(1)
          .reduce<Term>((sum, term) => app(presentation.add, sum, term), commonParts[0]!);
        const normalizedLeft = app(presentation.add, common, nat(leftForm.constant.toString()));
        const normalizedRight = app(presentation.add, common, nat(rightForm.constant.toString()));
        const leftEquality = proveTermEquality(contradiction.left, normalizedLeft);
        const rightEquality = proveTermEquality(contradiction.right, normalizedRight);
        let variable = "__arithGround";
        const forbidden = new Set([...freeTermVariables(contradiction.left), ...freeTermVariables(contradiction.right)]);
        while (forbidden.has(variable)) variable += "_";
        const leftTransport = eqElim(
          leftEquality, variable, pred(presentation.lessEqual, v(variable), contradiction.right), contradiction.proof,
        );
        const normalized = eqElim(
          rightEquality, variable, pred(presentation.lessEqual, normalizedLeft, v(variable)), leftTransport,
        );
        let cancel = typed(presentation.lessEqualAddLeftCancel,
          [nat(leftForm.constant.toString()), nat(rightForm.constant.toString()), common]);
        if (!cancel) throw new SurfaceError(line.number, "arith could not type its ground projection");
        const impossible = impElim(cancel, normalized);
        const smaller = rightForm.constant;
        const larger = leftForm.constant;
        const gapStart = app(presentation.successor, nat(smaller.toString()));
        const gap = larger - smaller - 1n;
        let groundLe = typed(presentation.lessEqualAddRight, [gapStart, nat(gap.toString())]);
        if (!groundLe) throw new SurfaceError(line.number, "arith could not type its ground witness");
        const groundRight = app(presentation.add, gapStart, nat(gap.toString()));
        groundLe = eqElim(
          kernel.proveComputation(groundRight, nat(larger.toString())), variable,
          pred(presentation.lessEqual, gapStart, v(variable)), groundLe,
        );
        const groundGap = typed(presentation.strictGap, [nat(smaller.toString()), nat(larger.toString())]);
        if (!groundGap) throw new SurfaceError(line.number, "arith could not type its strict ground witness");
        const groundLess = impElim(iffElimRight(groundGap), groundLe);
        let cycle = typed(presentation.lessTransitiveLessEqual,
          [nat(smaller.toString()), nat(larger.toString()), nat(smaller.toString())]);
        if (!cycle) throw new SurfaceError(line.number, "arith could not type its contradiction certificate");
        cycle = impElim(impElim(cycle, groundLess), impossible);
        const irreflexive = typed(presentation.lessIrreflexive, [nat(smaller.toString())]);
        if (!irreflexive) throw new SurfaceError(line.number, "arith could not type irreflexivity");
        const absurdity = impElim(irreflexive, cycle);
        close(line, dne(current.goal, impIntro(not(current.goal), absurdity)));
        continue;
      }
      if (current.goal.tag !== "eq") {
        const tactic = command === "linarith" ? "linarith" : "arith";
        throw new SurfaceError(line.number, `${tactic} cannot read ${formatFormula(current.goal)} as linear arithmetic it decides: ` +
          "arith decides equalities and comparisons of naturals, and linarith comparisons over ℝ, ℚ, and ℤ with the operands' sorts in context; " +
          "for case splits over ℤ and ℕ, try omega");
      }
      const goalVariables = freeFormulaVariables(current.goal);
      const relevantEqualities = [...current.locals.values()].filter(item =>
        item.formula.tag === "eq" && !termEquals(item.formula.left, item.formula.right) &&
        [...freeFormulaVariables(item.formula)].some(variable => goalVariables.has(variable)));
      let normalizedEquality: Proof | undefined;
      const equalityDirections = [
        relevantEqualities.map(item => item.proof),
        relevantEqualities.map(item => symm(item.proof)),
      ];
      for (const facts of equalityDirections) {
        try {
          normalizedEquality = settle(kernel, current.goal, {
            using: preparedRingRules(kernel, line.number, scope), assumptions: current.assumptions, visibility,
            facts: [...facts, ...refinementFacts], useContextEqualities: false, fuel: 50_000,
          });
          break;
        } catch {}
      }
      // The ring rewrites leave succ(t) and t + 1 apart; the semiring
      // normalizer reads both as t + 1, so succ(k) + 1 = succ(succ(k))
      // closes without a bridge lemma. It is tried only after settle fails,
      // and an atom it cannot type leaves the equality graph below to decide.
      if (!normalizedEquality) {
        try {
          const goalLeft = normalizeNaturalSemiring(kernel, current.goal.left, line.number, scope,
            current.assumptions, refinements);
          const goalRight = normalizeNaturalSemiring(kernel, current.goal.right, line.number, scope,
            current.assumptions, refinements);
          if (termEquals(goalLeft.term, goalRight.term)) normalizedEquality = calc(goalLeft.proof, symm(goalRight.proof));
        } catch {}
      }
      if (normalizedEquality) {
        close(line, normalizedEquality);
        continue;
      }
      const forwardBound = [...current.locals.values()].find(item => item.formula.tag === "pred" &&
        item.formula.pred === presentation.lessEqual && item.formula.args.length === 2 &&
        termEquals(item.formula.args[0]!, current.goal.left) && termEquals(item.formula.args[1]!, current.goal.right));
      const backwardBound = [...current.locals.values()].find(item => item.formula.tag === "pred" &&
        item.formula.pred === presentation.lessEqual && item.formula.args.length === 2 &&
        termEquals(item.formula.args[0]!, current.goal.right) && termEquals(item.formula.args[1]!, current.goal.left));
      if (forwardBound && backwardBound) {
        const antisymmetric = dischargeArithmeticTypes(
          presentation.lessEqualAntisymmetric, [current.goal.left, current.goal.right],
        );
        if (antisymmetric) {
          close(line, impElim(impElim(antisymmetric, forwardBound.proof), backwardBound.proof));
          continue;
        }
      }
      const binary = (term: Term): readonly [string, Term, Term] | undefined =>
        term.tag === "app" && term.args.length === 2 ? [term.fn, term.args[0]!, term.args[1]!] : undefined;
      const isAddition = (name: string): boolean => name === "add" || name.endsWith(".add");
      let cancellation = arithmeticCancellation.get(kernel);
      if (!cancellation) {
        cancellation = {
          left: resolveProof(kernel, "Grace.Cumulus.Nat.Core.add.left_cancel", line.number, scope),
          right: resolveProof(kernel, "Grace.Cumulus.Nat.Core.add.right_cancel", line.number, scope),
        };
        arithmeticCancellation.set(kernel, cancellation);
      }
      interface ArithmeticEdge { readonly term: Term; readonly proof: Proof }
      const graph = new Map<string, ArithmeticEdge[]>();
      const knownEdges = new Set<string>();
      const nodeTerms = new Map<string, Term>();
      const addEdge = (from: Term, to: Term, proof: Proof): void => {
        const fromKey = termCanonical(from);
        const toKey = termCanonical(to);
        const key = `${fromKey}\u0000${toKey}`;
        if (knownEdges.has(key)) return;
        knownEdges.add(key);
        nodeTerms.set(fromKey, from);
        nodeTerms.set(toKey, to);
        const edges = graph.get(fromKey) ?? [];
        edges.push({ term: to, proof });
        graph.set(fromKey, edges);
      };
      const addEquality = (formula: Extract<Formula, { readonly tag: "eq" }>, proof: Proof): void => {
        addEdge(formula.left, formula.right, proof);
        addEdge(formula.right, formula.left, symm(proof));
      };
      for (const fact of current.locals.values()) {
        if (fact.formula.tag !== "eq") continue;
        let derivedFormula = fact.formula;
        let derivedProof = fact.proof;
        addEquality(derivedFormula, derivedProof);
        while (true) {
          const left = binary(derivedFormula.left);
          const right = binary(derivedFormula.right);
          if (!left || !right || left[0] !== right[0] || !isAddition(left[0])) break;
          if (termEquals(left[2], right[2])) {
            let candidate = at(cancellation.right, left[1], right[1], left[2]);
            let typedArguments = true;
            for (const term of [left[1], right[1], left[2]]) {
              const typed = refinements.prove(term, "Nat");
              if (!typed) { typedArguments = false; break; }
              candidate = impElim(candidate, typed);
            }
            if (!typedArguments) break;
            derivedProof = impElim(candidate, derivedProof);
            derivedFormula = eq(left[1], right[1]);
            addEquality(derivedFormula, derivedProof);
            continue;
          }
          if (!termEquals(left[1], right[1])) break;
          const typed = refinements.prove(left[1], "Nat");
          if (!typed) break;
          derivedProof = impElim(impElim(at(cancellation.left, left[2], right[2], left[1]), typed), derivedProof);
          derivedFormula = eq(left[2], right[2]);
          addEquality(derivedFormula, derivedProof);
        }
      }
      // succ(t) and t + 1 are one node of the graph: every term it holds, and
      // both goal sides, are joined to their semiring normal form, so a
      // hypothesis stated with succ meets a goal stated with + 1.
      const joined = new Set<string>();
      const joinNormalForm = (term: Term): void => {
        const key = termCanonical(term);
        if (joined.has(key)) return;
        joined.add(key);
        try {
          const normal = normalizeNaturalSemiring(kernel, term, line.number, scope, current.assumptions, refinements);
          if (!termEquals(normal.term, term)) addEquality(eq(term, normal.term), normal.proof);
        } catch {}
      };
      // A truncated subtraction whose subtrahend the minuend contains is its
      // difference: 4 + k - 1 is 3 + k, and a + b - b is a. For a subterm
      // m - n whose normal forms satisfy N(m) = N(y) + N(n), y the
      // monomials of m that n leaves over, the lemma sub.of_add_eq turns
      // the normalization certificate of y + n = m into m - n = y, and the
      // term with y in place of m - n joins the graph. The lemma is read
      // from Grace.Cumulus.Nat.SubtractionLemmas when it is imported, and
      // the subtraction symbol off its conclusion.
      const subtractionLemma = resolveOptional("sub.of_add_eq", scope, candidate => kernel.theorems.has(candidate));
      const subtractionSymbol = ((): string | undefined => {
        let statement = subtractionLemma ? kernel.theorems.get(subtractionLemma) : undefined;
        while (statement?.tag === "forall") statement = statement.body;
        while (statement?.tag === "imp") statement = statement.right;
        return statement?.tag === "eq" && statement.left.tag === "app" && statement.left.args.length === 2
          ? statement.left.fn : undefined;
      })();
      const monomialParts = (item: SemiringMonomial): { coefficient: bigint; body: readonly Term[] } => {
        const leading = item.factors.length ? naturalValue(item.factors[0]!) : undefined;
        return leading === undefined ? { coefficient: 1n, body: item.factors }
          : { coefficient: leading, body: item.factors.slice(1) };
      };
      const monomialTerm = (coefficient: bigint, body: readonly Term[]): Term => {
        const factors = coefficient === 1n && body.length ? body : [nat(coefficient), ...body];
        return factors.slice(0, -1).reduceRight<Term>((tail, head) => app(presentation.mul, head, tail), factors.at(-1)!);
      };
      const exactDifference = (minuend: Term, subtrahend: Term): { term: Term; proof: Proof } | undefined => {
        if (!subtractionLemma) return undefined;
        let left: SemiringNormalForm;
        let right: SemiringNormalForm;
        try {
          left = normalizeNaturalSemiring(kernel, minuend, line.number, scope, current.assumptions, refinements);
          right = normalizeNaturalSemiring(kernel, subtrahend, line.number, scope, current.assumptions, refinements);
        } catch { return undefined; }
        const remainder = new Map(left.monomials.map(item => {
          const parts = monomialParts(item);
          return [parts.body.map(termCanonical).join("\u0000"), parts] as const;
        }));
        for (const item of right.monomials) {
          const parts = monomialParts(item);
          const key = parts.body.map(termCanonical).join("\u0000");
          const held = remainder.get(key);
          if (!held || held.coefficient < parts.coefficient) return undefined;
          remainder.set(key, { coefficient: held.coefficient - parts.coefficient, body: held.body });
        }
        const terms = [...remainder.values()].filter(parts => parts.coefficient > 0n)
          .map(parts => monomialTerm(parts.coefficient, parts.body));
        const difference = terms.length === 0 ? nat(0)
          : terms.slice(0, -1).reduceRight<Term>((tail, head) => app(presentation.add, head, tail), terms.at(-1)!);
        let sum: SemiringNormalForm;
        try {
          sum = normalizeNaturalSemiring(kernel, app(presentation.add, difference, subtrahend), line.number, scope,
            current.assumptions, refinements);
        } catch { return undefined; }
        if (!termEquals(sum.term, left.term)) return undefined;
        const lemma = dischargeArithmeticTypes(theorem(subtractionLemma), [difference, subtrahend, minuend]);
        if (!lemma) return undefined;
        const proof = impElim(lemma, calc(sum.proof, symm(left.proof)));
        const statement = kernel.checkProof(proof, current.assumptions);
        if (statement.tag !== "eq" || !termEquals(statement.left, app(subtractionSymbol!, minuend, subtrahend)) ||
            !termEquals(statement.right, difference)) return undefined;
        return { term: difference, proof };
      };
      const reduceSubtractions = (term: Term): { term: Term; proof: Proof } | undefined => {
        if (!subtractionSymbol || term.tag !== "app") return undefined;
        const inner = term.args.map(reduceSubtractions);
        const rebuilt = inner.some(Boolean)
          ? app(term.fn, ...term.args.map((argument, index) => inner[index]?.term ?? argument)) : term;
        const lifted = inner.some(Boolean)
          ? congr(term.fn, ...term.args.map((argument, index) => inner[index]?.proof ?? refl(argument))) : undefined;
        if (rebuilt.tag === "app" && rebuilt.fn === subtractionSymbol && rebuilt.args.length === 2) {
          const reduced = exactDifference(rebuilt.args[0]!, rebuilt.args[1]!);
          if (reduced) return { term: reduced.term, proof: lifted ? calc(lifted, reduced.proof) : reduced.proof };
        }
        return lifted ? { term: rebuilt, proof: lifted } : undefined;
      };
      const nodes = [current.goal.left, current.goal.right, ...[...graph.values()].flat().map(edge => edge.term)];
      for (const node of nodes) {
        const reduced = reduceSubtractions(node);
        if (reduced) { addEquality(eq(node, reduced.term), reduced.proof); joinNormalForm(reduced.term); }
        joinNormalForm(node);
      }
      // Two successors, or two sums with a common summand, in one class of
      // the graph cancel to an equation between their remaining parts, so
      // cardinality(F) = succ(cardinality(F ∖ {e})) and cardinality(F) =
      // succ(k) give cardinality(F ∖ {e}) = k. A successor cancels by
      // injectivity, with no typing; a summand needs Nat on the parts. The
      // parts join the graph with their normal forms, and the pass repeats
      // while it adds an edge.
      const successorInjective = resolveOptional("Naturals.injective.succ", scope, candidate => kernel.theorems.has(candidate));
      const unary = (term: Term): Term | undefined =>
        term.tag === "app" && term.args.length === 1 && term.fn === presentation.successor ? term.args[0] : undefined;
      for (let pass = 0; pass < 4; pass += 1) {
        let added = false;
        const classified = new Set<string>();
        for (const rootKey of [...graph.keys()]) {
          if (classified.has(rootKey)) continue;
          const members: { readonly term: Term; readonly path: Proof }[] = [{ term: nodeTerms.get(rootKey)!, path: refl(nodeTerms.get(rootKey)!) }];
          classified.add(rootKey);
          for (let cursor = 0; cursor < members.length; cursor += 1) {
            const member = members[cursor]!;
            for (const edge of graph.get(termCanonical(member.term)) ?? []) {
              const edgeKey = termCanonical(edge.term);
              if (classified.has(edgeKey)) continue;
              classified.add(edgeKey);
              members.push({ term: edge.term, path: calc(member.path, edge.proof) });
            }
          }
          const cancelled = (left: Term, right: Term, proof: () => Proof | undefined): void => {
            const leftKey = termCanonical(left);
            const rightKey = termCanonical(right);
            if (leftKey === rightKey || knownEdges.has(`${leftKey}\u0000${rightKey}`)) return;
            const derived = proof();
            if (!derived) return;
            addEquality(eq(left, right), derived);
            joinNormalForm(left);
            joinNormalForm(right);
            added = true;
          };
          for (let i = 0; i < members.length; i += 1) for (let j = i + 1; j < members.length; j += 1) {
            const first = members[i]!;
            const second = members[j]!;
            const equation = (): Proof => calc(symm(first.path), second.path);
            const firstInner = unary(first.term);
            const secondInner = unary(second.term);
            if (firstInner && secondInner) {
              if (successorInjective) {
                cancelled(firstInner, secondInner, () => impElim(at(theorem(successorInjective), firstInner, secondInner), equation()));
              }
              continue;
            }
            const left = binary(first.term);
            const right = binary(second.term);
            if (!left || !right || left[0] !== right[0] || !isAddition(left[0])) continue;
            if (termEquals(left[2], right[2])) {
              cancelled(left[1], right[1], () => {
                let candidate = at(cancellation.right, left[1], right[1], left[2]);
                for (const term of [left[1], right[1], left[2]]) {
                  const typed = refinements.prove(term, "Nat");
                  if (!typed) return undefined;
                  candidate = impElim(candidate, typed);
                }
                return impElim(candidate, equation());
              });
            } else if (termEquals(left[1], right[1])) {
              cancelled(left[2], right[2], () => {
                const typed = refinements.prove(left[1], "Nat");
                return typed ? impElim(impElim(at(cancellation.left, left[2], right[2], left[1]), typed), equation()) : undefined;
              });
            }
          }
        }
        if (!added) break;
      }
      const targetKey = termCanonical(current.goal.right);
      const startKey = termCanonical(current.goal.left);
      let arithmeticProof: Proof | undefined = startKey === targetKey ? refl(current.goal.left) : undefined;
      const queue: { readonly term: Term; readonly path?: Proof }[] = [{ term: current.goal.left }];
      const visited = new Set([startKey]);
      for (let cursor = 0; !arithmeticProof && cursor < queue.length; cursor += 1) {
        const current = queue[cursor]!;
        for (const edge of graph.get(termCanonical(current.term)) ?? []) {
          const edgeKey = termCanonical(edge.term);
          if (visited.has(edgeKey)) continue;
          const path = current.path ? calc(current.path, edge.proof) : edge.proof;
          if (edgeKey === targetKey) { arithmeticProof = path; break; }
          visited.add(edgeKey);
          queue.push({ term: edge.term, path });
        }
      }
      // Two opposite bounds on the goal sides, each found by the linear
      // comparison search over the context, with its substitution of local
      // equations, give the equality by antisymmetry: |T| + 1 = |V| from
      // |T| + c ≤ |V|, |V| ≤ |T| + c and c = 1.
      if (!arithmeticProof) {
        const antisymmetric = dischargeArithmeticTypes(
          presentation.lessEqualAntisymmetric, [current.goal.left, current.goal.right],
        );
        // A local equation with an exact subtraction, k + 3 - 1 = 5, is
        // read by the bound search in its reduced form, k + 2 = 5, as well.
        const boundLocals = new Map(current.locals);
        for (const [name, fact] of current.locals) {
          if (fact.formula.tag !== "eq") continue;
          const left = reduceSubtractions(fact.formula.left);
          const right = reduceSubtractions(fact.formula.right);
          if (!left && !right) continue;
          const steps = [...(left ? [symm(left.proof)] : []), fact.proof, ...(right ? [right.proof] : [])];
          boundLocals.set(`${name}__reduced`, {
            formula: eq(left?.term ?? fact.formula.left, right?.term ?? fact.formula.right),
            proof: calc(steps[0]!, ...steps.slice(1)),
          });
        }
        const bound = (left: Term, right: Term): Proof | undefined => {
          try {
            const nested = elaborateTacticTheorem(kernel, "", [], [], [], pred(presentation.lessEqual, left, right),
              [{ number: line.number, text: "arith", indent: line.indent + 2 }], scope,
              { assumptions: current.assumptions, locals: boundLocals, variables: current.variables });
            return nested?.proof;
          } catch { return undefined; }
        };
        const forward = antisymmetric ? bound(current.goal.left, current.goal.right) : undefined;
        const backward = forward ? bound(current.goal.right, current.goal.left) : undefined;
        if (antisymmetric && forward && backward) arithmeticProof = impElim(impElim(antisymmetric, forward), backward);
      }
      if (!arithmeticProof) throw new SurfaceError(line.number, "arith found no supported linear arithmetic step");
      close(line, arithmeticProof);
      continue;
    }
    const settleStep = tacticStep(command);
    const settleMatch = settleStep.head !== "settle" ? null : !settleStep.rest ? [command, undefined]
      : /^with\s/u.test(settleStep.rest) && settleStep.rest.slice(4).trim() ? [command, settleStep.rest.slice(4).trim()] : null;
    if (settleMatch) {
      const names = settleMatch[1] ? splitTopLevel(settleMatch[1], ",").map(item => item.trim()) : [];
      const localRules = names.flatMap(item => current.locals.has(item) ? [current.locals.get(item)!.proof] : []);
      const externalNames = names.filter(item => !current.locals.has(item));
      close(line, settle(kernel, current.goal, {
        using: names.length ? [...resolveRules(kernel, externalNames, line.number, scope), ...localRules] : defaultSettleRules(kernel, line.number, scope),
        assumptions: current.assumptions, visibility,
        facts: [...current.locals.values()].map(item => item.proof),
        ground: defaultGroundRules(kernel, line.number, scope),
      }));
      continue;
    }
    throw new SurfaceError(line.number, "unknown tactic");
    } catch (error) {
      if (tolerated) {
        // try t: the step failed, so the goals stand as they were.
        pending.splice(0, pending.length, ...tolerated.pending);
        tolerated.top.locals.clear();
        for (const [key, value] of tolerated.locals) tolerated.top.locals.set(key, value);
        tolerated.top.variables.clear();
        for (const item of tolerated.variables) tolerated.top.variables.add(item);
        continue;
      }
      stepFailed = true;
      const message = (error instanceof Error ? error.message : String(error)).replace(/^line \d+: /u, "");
      const unknown = /^unknown proof ([^\s;.]+)/u.exec(message);
      const removed = unknown ? removedLocals.get(unknown[1]!) : undefined;
      const failure = removed && removed.line.number < line.number
        ? new SurfaceError(line.number, `unknown proof ${unknown![1]}: line ${removed.line.number} (${removed.line.text}) ${removed.how}`)
        : error instanceof SurfaceError ? error : new SurfaceError(line.number, message);
      // `traceSteps` is retained by reference: the finally block
      // below appends the failing command and its unchanged/partial goal state.
      if (captureTrace) failure.partialTrace ??= { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) };
      throw failure;
    } finally {
      if (!stepFailed) {
        for (const frame of branchFrames) if (!frame.closedAt && pending.length <= frame.remaining) frame.closedAt = line;
      }
      const tacticProfileThreshold = Number((globalThis as typeof globalThis & {
        process?: { env?: Record<string, string | undefined> };
      }).process?.env?.GRACE_PROFILE_TACTICS_MS ?? "0");
      if (tacticProfileStart !== undefined && tacticProfileThreshold > 0) {
        const elapsed = globalThis.performance.now() - tacticProfileStart;
        if (elapsed >= tacticProfileThreshold) {
          console.error(`${elapsed.toFixed(2)} ms\t${name || "<nested>"}:${line.number}\t${line.text}`);
        }
      }
      if (captureTrace) traceSteps.push({
        line: line.number, columnStart: line.columnStart, columnEnd: line.columnEnd,
        command: line.text, ...(stepInfo ? { info: stepInfo } : {}), before, after: snapshot(),
      });
    }
  }

  for (const frame of [...branchFrames].reverse()) {
    if (pending.length > frame.remaining) throw unfinishedBranch(frame, lines.at(-1)!.number);
  }

  if (calculation) {
    throw new SurfaceError(lines.at(-1)!.number,
      `calc chain is incomplete; next is ${formatFormula(pending[0]!.goal)}`,
      captureTrace ? { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } : undefined);
  }

  if (pending.length !== 0) {
    throw new SurfaceError(
      lines.at(-1)!.number,
      `${pending.length} ${pending.length === 1 ? "goal remains" : "goals remain"}; next is ${formatFormula(pending[0]!.goal)}`,
      captureTrace ? { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } : undefined,
    );
  }
  if (!rootProof) throw new SurfaceError(lines.at(-1)!.number, "proof did not produce a term");
  if (seed) return { proof: rootProof, trace: { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) } };
  let proof = assumptions.reduceRight<Proof>((result, assumption) => impIntro(assumption, result), rootProof);
  for (const binder of [...binders].reverse()) proof = forallIntro(binder.name, proof);
  let statement = assumptions.reduceRight<Formula>((result, assumption) => imp(assumption, result), goal);
  for (const binder of [...binders].reverse()) statement = forall(binder.name, statement);
  try {
    kernel.addTheorem(name, statement, proof);
    if (captureTrace) kernel.setTheoremTacticTrace(name, { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) });
  }
  catch (error) { throw new SurfaceError(lines[0]!.number, error instanceof Error ? error.message : String(error)); }
}

export function formulaMentionsSymbol(formula: Formula, name: string): boolean {
  switch (formula.tag) {
    case "bottom": return false;
    case "eq": return containsFunction(formula.left, name) || containsFunction(formula.right, name);
    case "pred": return formula.pred === name || formula.args.some(argument => containsFunction(argument, name));
    case "imp":
    case "and":
    case "or":
    case "iff": return formulaMentionsSymbol(formula.left, name) || formulaMentionsSymbol(formula.right, name);
    case "forall":
    case "exists": return formulaMentionsSymbol(formula.body, name);
  }
}

/**
 * Theorem propositions follow layout rather than physical lines. A `requires`
 * or `shows` marker owns every more-indented non-command line up to the next
 * theorem clause, so tactics stay line-oriented while formulas can be
 * arranged as mathematics instead of serialized into one long row.
 */
/**
 * A formula and its unfolding, with the proofs each way between them:
 * `forward` turns a proof of the formula into a proof of the unfolding, as
 * a fact is unfolded; `backward` turns a proof of the unfolding into a
 * proof of the formula, as a goal is.
 */
export interface UnfoldTransport {
  readonly formula: Formula;
  readonly forward: (proof: Proof) => Proof;
  readonly backward: (proof: Proof) => Proof;
}
