// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { simpAtTactic, simpTactic, simpaTactic } from "./tactics/simp.ts";
import { rewriteTactic, unfoldTactic } from "./tactics/rewrite.ts";
import { finiteInductionTactic, membershipInductionTactic } from "./tactics/induction.ts";
import { refineTactic } from "./tactics/refine.ts";
import { ringNormalFormTactic, ringTactic, ringWithTactic } from "./tactics/ring.ts";
import { arithmeticTactic } from "./tactics/arithmetic.ts";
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
      simpaTactic({ assumptions, backchain, close, compute, current, instanceSearch, kernel, line, scope, simpa, step, variables, visibility });
      continue;
    }
    const simpAtRules = afterHead(command, "simp") !== undefined ? simpRules(afterHead(command, "simp")!) : undefined;
    const simpAtTarget = simpAtRules && /^at\s/u.test(simpAtRules.rest) ? simpAtRules.rest.slice(2).trim() : undefined;
    const simpAt = isIdentifier(simpAtTarget) ? [command, simpAtRules!.with, simpAtRules!.list, simpAtTarget] : null;
    if (simpAt) {
      simpAtTactic({ assumptions, backchain, close, compute, current, instanceSearch, kernel, line, scope, simpAt, steps, variables, visibility });
      continue;
    }
    const simp = command === "simp" ? "" :
      (() => {
        const rules = afterHead(command, "simp") !== undefined ? simpRules(afterHead(command, "simp")!) : undefined;
        return rules && !rules.rest ? rules.with ?? rules.list : undefined;
      })();
    if (simp !== undefined) {
      simpTactic({ assumptions, backchain, close, compute, current, goal, instanceSearch, kernel, line, replaceWith, scope, simp, step, steps, variables, visibility });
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
      rewriteTactic({ assumptions, before, close, current, goal, kernel, line, lineIndex, lines, name, replaceWith, rewrite, scope, step, variables, visibility });
      continue;
    }
    const unfoldAt = step.head === "unfold" ? splitAtWord(step.rest, "at") : undefined;
    const unfold = step.head !== "unfold" ? null
      : unfoldAt ? (/^\S+$/u.test(unfoldAt.before) && isIdentifier(unfoldAt.after) ? [command, unfoldAt.before, unfoldAt.after] : null)
      : /^\S+$/u.test(step.rest) ? [command, step.rest, undefined] : null;
    if (unfold) {
      unfoldTactic({ current, goal, kernel, line, name, replaceWith, scope, unfold, variables, visibility });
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
      membershipInductionTactic({ current, goal, kernel, line, membershipInduction, replaceWith, scope, variables });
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
      finiteInductionTactic({ current, finiteInduction, goal, kernel, line, name, pending, replaceWith, scope, variables });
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
      refineTactic({ assumptions, close, current, goal, kernel, line, refine, replaceWith, scope, variables, visibility });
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
      ringWithTactic({ close, current, have, kernel, line, name, ringWith, scope, step, variables, visibility });
      continue;
    }
    const ringNormalTarget = step.head === "ring_nf" && step.rest ? splitAtFirstWord(step.rest, "at") : undefined;
    const ringNormalForm = step.head !== "ring_nf" ? null : !step.rest ? [command, undefined]
      : ringNormalTarget && !ringNormalTarget.before && isIdentifier(ringNormalTarget.after) ? [command, ringNormalTarget.after] : null;
    if (ringNormalForm) {
      ringNormalFormTactic({ close, current, kernel, line, replaceWith, ringNormalForm, scope, visibility });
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
      ringTactic({ assumptions, close, current, kernel, line, ring, ringOptions, scope, visibility });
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
      arithmeticTactic({ assumptions, close, command, congruence, current, exact, goal, kernel, line, name, nonlinear, ordered, ring, ringRules, scope, shown, step, steps, variables, visibility, witness });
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
