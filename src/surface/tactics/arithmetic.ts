// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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

/** What arithmeticTactic reads of the tactic engine's state for the step it runs. */
export interface ArithmeticTacticContext {
  readonly assumptions: readonly Formula[];
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly command: string;
  readonly congruence: readonly (string | undefined)[] | null;
  readonly current: TacticGoal;
  readonly exact: readonly (string | undefined)[] | null;
  readonly goal: Formula;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  readonly name: string;
  readonly nonlinear: boolean;
  readonly ordered: { readonly before: string; readonly after: string } | undefined;
  readonly ring: readonly (string | undefined)[] | null;
  readonly ringRules: string | undefined;
  readonly scope: SurfaceScope;
  readonly shown: { readonly before: string; readonly after: string } | undefined;
  readonly step: TacticStepSyntax;
  readonly steps: number | undefined;
  readonly variables: Set<string>;
  readonly visibility: ScopeVisibility;
  readonly witness: readonly (string | undefined)[] | null;
}

/**
 * arith, linarith, nlinarith, and omega: linear arithmetic over the naturals,
 * the integers, the rationals, and the reals, with the case splits, the
 * products of hypotheses, and the bounds of |t|, min, and max that the
 * certificates need.
 */
/**
 * The arithmetic tactics, and for linarith a real disequality a ≠ b among
 * the facts when the facts alone decide nothing: the trichotomy
 * a < b ∨ a = b ∨ b < a, the middle case closed by the disequality and the
 * others by linarith beneath it, at most two splits deep.
 */
export function arithmeticTactic(context: ArithmeticTacticContext): void {
  try { arithmeticTacticCore(context); }
  catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
    if (context.nonlinear) {
      const products = naturalProducts(context);
      if (products) { context.close(context.line, products); return; }
    }
    if (context.command !== "linarith" || realSplitDepth >= 2) throw error;
    const split = realDisequalitySplit(context);
    if (!split) throw error;
    context.close(context.line, split);
  }
}

let realSplitDepth = 0;
let naturalProductDepth = 0;

/**
 * nlinarith over the naturals, as Lean's: the negated goal as a comparison,
 * 0 < x for each fact x ≠ 0, and the products of each pair of comparisons
 * (a ≤ b and c ≤ d give a * c ≤ b * d; 0 < x and 0 < y give 0 < x * y),
 * then arith. Only when the call without them fails.
 */
/**
 * The ring_nf steps that put the facts and the goal in polynomial normal
 * form when they multiply sums, (j + j) * (j + j), so that linear
 * arithmetic sees the monomials j * j rather than one opaque product.
 */
export function normalizationSteps(current: TacticGoal): string[] {
  const productOfSum = (term: Term): boolean => term.tag === "app" && (
    (shortName(term.fn) === "mul" && term.args.some(argument => argument.tag === "app" && ["add", "succ"].includes(shortName(argument.fn)))) ||
    term.args.some(productOfSum));
  const mentions = (formula: Formula): boolean => {
    switch (formula.tag) {
      case "eq": return productOfSum(formula.left) || productOfSum(formula.right);
      case "pred": return formula.args.some(productOfSum);
      case "imp": return formula.right.tag === "bottom" && mentions(formula.left);
      default: return false;
    }
  };
  const steps = [...current.locals].filter(([name, local]) => !name.startsWith("__") && mentions(local.formula))
    .map(([name]) => `try ring_nf at ${name}`);
  if (mentions(current.goal)) steps.push("try ring_nf");
  return steps;
}

export function naturalProducts(context: Pick<ArithmeticTacticContext, "current" | "kernel" | "line" | "scope">): Proof | undefined {
  const { current, kernel, line, scope } = context;
  if (naturalProductDepth > 0) return undefined;
  const presentation = naturalLinearArithmeticPresentation(kernel, line.number, scope);
  const monotone = resolveOptional("LessEqual.mul", scope, candidate => kernel.theorems.has(candidate));
  const positive = resolveOptional("Less.mul_positive", scope, candidate => kernel.theorems.has(candidate));
  if (!monotone || !positive) return undefined;
  const comparison = (formula: Formula): { left: Term; right: Term; strict: boolean } | undefined =>
    formula.tag === "pred" && formula.args.length === 2 && (formula.pred === presentation.less || formula.pred === presentation.lessEqual)
      ? { left: formula.args[0]!, right: formula.args[1]!, strict: formula.pred === presentation.less } : undefined;
  const text = (term: Term): string => `(${formatTerm(term)})`;
  const goal = comparison(current.goal);
  const equation = current.goal.tag === "eq";
  if (!goal && !equation && current.goal.tag !== "bottom" && !(current.goal.tag === "imp" && current.goal.right.tag === "bottom")) return undefined;
  const pairs: { left: Term; right: Term }[] = [];
  const positives: Term[] = [];
  for (const local of current.locals.values()) {
    const parsed = comparison(local.formula);
    if (parsed) pairs.push(parsed);
    const formula = local.formula;
    if (formula.tag === "imp" && formula.right.tag === "bottom" && formula.left.tag === "eq" && naturalValue(formula.left.right) === 0n) {
      positives.push(formula.left.left);
    }
  }
  const script: string[] = [];
  const normalizing = normalizationSteps(current);
  if (goal) {
    script.push("by_contra __nlDenied");
    pairs.push({ left: goal.right, right: goal.left });
    script.push(`have __nlFlip : ${text(goal.right)} ${goal.strict ? "≤" : "<"} ${text(goal.left)} by arith`);
  } else if (current.goal.tag === "imp") {
    script.push("intro __nlAssumed");
    const assumed = current.goal.left;
    if (assumed.tag === "eq") pairs.push({ left: assumed.left, right: assumed.right }, { left: assumed.right, right: assumed.left });
  }
  for (const local of current.locals.values()) {
    const formula = local.formula;
    if (formula.tag === "pred" && formula.pred === presentation.less && naturalValue(formula.args[0]!) === 0n) positives.push(formula.args[1]!);
  }
  if (pairs.length > 6 || (pairs.length + positives.length === 0 && normalizing.length === 0)) return undefined;
  const productNames: string[] = [];
  pairs.forEach((first, i) => pairs.slice(i).forEach((second, j) => {
    productNames.push(`__nlProduct${i}_${i + j}`);
    script.push(`have __nlProduct${i}_${i + j} := LessEqual.mul at ${text(first.left)}, ${text(first.right)}, ${text(second.left)}, ${text(second.right)} with (by arith), (by arith)`);
  }));
  // The products and the facts in one polynomial normal form, so a product
  // of sums meets the monomials of the facts.
  if (normalizing.length) {
    script.push(...normalizing.filter(item => item !== "try ring_nf"), ...productNames.map(name => `try ring_nf at ${name}`));
    if (normalizing.includes("try ring_nf")) script.push("try ring_nf");
  }
  positives.forEach((first, i) => positives.slice(i).forEach((second, j) => {
    script.push(`have __nlPositive${i}_${i + j} := Less.mul_positive at ${text(first)}, ${text(second)} with (by arith), (by arith)`);
  }));
  script.push("arith");
  const scriptLines = script.map(item => ({ number: line.number, text: item, indent: line.indent + 2 })).flatMap(splitTacticLine);
  naturalProductDepth += 1;
  try {
    return elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
      { assumptions: current.assumptions, locals: current.locals, variables: current.variables })!.proof;
  } catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
    return undefined;
  } finally {
    naturalProductDepth -= 1;
  }
}

function realDisequalitySplit(context: ArithmeticTacticContext): Proof | undefined {
  const { current, kernel, line, scope, visibility } = context;
  const trichotomy = resolveOptional("realLess.trichotomy", scope, candidate => kernel.theorems.has(candidate));
  if (!trichotomy) return undefined;
  const refinements = prepareRefinementProver(kernel, current.assumptions, [
    ...arithmeticTypingFacts(current.locals),
    ...orderTypingFacts(kernel, current.locals, current.assumptions, visibility, scope),
  ], visibility);
  for (const [name, local] of current.locals) {
    const formula = local.formula;
    if (formula.tag !== "imp" || formula.right.tag !== "bottom" || formula.left.tag !== "eq") continue;
    let instance: Proof = at(theorem(trichotomy), formula.left.left, formula.left.right);
    let typed = true;
    for (let premise = 0; premise < 2; premise += 1) {
      const stated = kernel.checkProof(instance, current.assumptions);
      if (stated.tag !== "imp" || stated.left.tag !== "pred" || stated.left.args.length !== 1) break;
      const evidence = refinements.prove(stated.left.args[0]!, stated.left.pred);
      if (!evidence) { typed = false; break; }
      instance = impElim(instance, evidence);
    }
    if (!typed) continue;
    const cases = kernel.checkProof(instance, current.assumptions);
    if (cases.tag !== "or") continue;
    const tag = `${realSplitDepth}_${name}`;
    const locals = new Map(current.locals);
    locals.set(`__realSplit${tag}`, { formula: cases, proof: instance });
    const script = [
      `rcases __realSplit${tag} with __realLess${tag} | __realEqual${tag} | __realGreater${tag}`,
      ". linarith",
      ". exfalso",
      `  exact ${name} with __realEqual${tag}`,
      ". linarith",
    ];
    const scriptLines = script.map(text => ({ number: line.number, text: text.trimStart(), indent: line.indent + 2 + (text.startsWith("  ") ? 2 : 0) }))
      .flatMap(splitTacticLine);
    realSplitDepth += 1;
    try {
      return elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
        { assumptions: current.assumptions, locals, variables: current.variables })!.proof;
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
    } finally {
      realSplitDepth -= 1;
    }
  }
  return undefined;
}

function arithmeticTacticCore(context: ArithmeticTacticContext): void {
  const { assumptions, close, command, congruence, current, exact, goal, kernel, line, name, nonlinear, ordered, ring, ringRules, scope, shown, step, steps, variables, visibility, witness } = context;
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
      if (realProof) { close(line, realProof); return; }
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
    if (integerProof) { close(line, integerProof); return; }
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
    return;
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
      if (rationalProof) { close(line, rationalProof); return; }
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
        if (genericProof) { close(line, genericProof); return; }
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
      if (realProof) { close(line, realProof); return; }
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
    if (!contradiction) {
      // The compound terms it treated as unknowns: when two are related by a
      // law it does not know, 2 ^ (m + 1) and 2 ^ m, naming them says what
      // rewrite would help.
      const opaque = [...atomTerms.values()].filter(term => term.tag === "app" && naturalValue(term) === undefined);
      const display = goalDisplayOptions(kernel, scope, [...current.locals.values()].map(item => item.formula), [current.goal]);
      const named = opaque.slice(0, 4).map(term => formatTerm(term, display));
      throw new SurfaceError(line.number, "arith found no linear arithmetic contradiction" + (named.length
        ? `; it treated ${named.length === 1 ? named[0] : `${named.slice(0, -1).join(", ")} and ${named.at(-1)}`} as unknown${named.length === 1 ? "" : "s"} unrelated to the rest${opaque.length > 4 ? " (and more)" : ""}, so a law relating ${named.length === 1 ? "it" : "them"} may be missing`
        : ""));
    }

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
    return;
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
    return;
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
      return;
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
}
