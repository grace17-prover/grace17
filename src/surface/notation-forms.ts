// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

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
import { SurfaceError } from "./errors.ts";
import type { SurfaceEnvironment, SurfaceNotationRecord, SurfaceScope } from "./types.ts";
import { surfaceSymbol } from "./syntax.ts";
import type { SourceLine } from "./syntax.ts";
import { registerNotationGuards } from "./notation.ts";
import { parseMixfixPattern } from "../mixfix-pattern.ts";
import { callShape } from "./declaration-syntax.ts";
import { shortName } from "./theorems.ts";
import { resolveExisting } from "./resolution.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

/**
 * `notation mixfix "_ : _ → _" => FunctionBetween`: the pattern starts with
 * a placeholder, literal runs of punctuation, words, and brackets stand
 * between the placeholders and may close the pattern, and the target is a
 * predicate of as many arguments as there are placeholders, taken in order
 * or in the order the target names, `IntegerCongruent($3, $1, $2)`. A `for`
 * clause names the sort of every operand, so the same pattern may be
 * declared for several sorts and the operands choose. The formula
 * `f : A → B` is FunctionBetween(f, A, B) and prints that way again when it
 * stands on its own.
 */
export function elaborateMixfixNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, pattern: string, rawTarget: string,
  transparent = false, rawType?: string,
): void {
  const trimmed = pattern.trim();
  const parsed = parseMixfixPattern(trimmed);
  if (typeof parsed === "string") {
    throw new SurfaceError(line.number, `${parsed}; a mixfix pattern puts literal tokens (punctuation, words, or brackets) between ` +
      'its placeholders and may end with one, as in "_ : _ → _" or "_ ≡ _ (mod _)"');
  }
  const arity = parsed.arity;
  // The target is a predicate name, its arguments the placeholders in
  // order, or a call naming each placeholder once by its position, $1 to $n.
  const call = callShape(rawTarget.trim());
  let order: number[] | undefined;
  if (call) {
    const pieces = call.args.trim() ? splitTopLevel(call.args, ",").map(piece => piece.trim()) : [];
    const positions = pieces.map(piece => /^\$([1-9]\d*)$/u.exec(piece)?.[1]).map(item => item === undefined ? NaN : Number(item) - 1);
    if (pieces.length !== arity || positions.some(item => !Number.isInteger(item) || item >= arity) || new Set(positions).size !== arity) {
      throw new SurfaceError(line.number, `the arguments of a mixfix target name each of the ${arity} placeholders once, ` +
        `$1 to $${arity} in the order the pattern writes them, as in IntegerCongruent($3, $1, $2) for "_ ≡ _ (mod _)"`);
    }
    if (positions.some((item, index) => item !== index)) order = positions;
  } else if (/\s/u.test(rawTarget.trim())) {
    throw new SurfaceError(line.number, "a mixfix target is a predicate name, or a predicate applied to the placeholders $1 to $n");
  }
  const target = resolveExisting(surfaceSymbol(call ? call.name : rawTarget.trim()), scope,
    candidate => kernel.predicates.get(candidate) === arity, line.number, `mixfix notation target, a predicate of ${arity} arguments`);
  const operandType = rawType === undefined ? undefined : resolveExisting(surfaceSymbol(rawType.trim()), scope,
    candidate => kernel.predicates.get(candidate) === 1, line.number, "unary soft type for notation");
  if (environment.notations.some(item => item.token === trimmed && item.fixity === "mixfix" && item.module === scope.moduleName &&
      !item.hypothesis && item.operandType === operandType)) {
    throw new SurfaceError(line.number, `notation ${trimmed} is already declared in this module${operandType ? ` for ${rawType!.trim()}` : ""}`);
  }
  const record: SurfaceNotationRecord = {
    token: trimmed, precedence: 0, fixity: "mixfix", associativity: "none", kind: "predicate", reversed: false, target,
    ...(operandType ? { operandType } : {}), ...(order ? { order } : {}),
    ...(transparent ? { transparent: true } : {}), ...(scope.moduleName ? { module: scope.moduleName } : {}),
  };
  environment.notations.push(record);
  registerNotationGuards(kernel, [record]);
}

/** How far a binder's body extends when its declaration names no precedence: over products, not sums. */
export const BINDER_BODY_PRECEDENCE = 61;

/** A big operator over an index below a bound: `∑ k < n, uₖ` for a two-argument function of the sequence and the bound. */
export function elaborateBinderNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  token: string, rawTarget: string, rawType: string | undefined, bodyPrecedence?: number,
): void {
  if (/[\p{L}\p{N}_(),.\s"]/u.test(token)) throw new SurfaceError(line.number, "a binder token must be a symbol such as ∑");
  if (bodyPrecedence !== undefined && !(Number.isSafeInteger(bodyPrecedence) && bodyPrecedence >= 0 && bodyPrecedence <= 1000)) {
    throw new SurfaceError(line.number, "a binder's body precedence is a whole number from 0 to 1000");
  }
  // A target of two arguments takes the sequence and the bound; one of four,
  // bigSum(add, unit, f, n), sums in the structure whose addition the body's
  // place selects, as + selects it.
  const target = resolveExisting(surfaceSymbol(rawTarget), scope,
    candidate => kernel.functions.get(candidate) === 2 || kernel.functions.get(candidate) === 4, line.number,
    "binder notation target taking the sequence and the bound, or the addition, its unit, the sequence, and the bound");
  const operandType = rawType
    ? resolveExisting(surfaceSymbol(rawType), scope, candidate => kernel.predicates.get(candidate) === 1, line.number, "unary soft type for notation")
    : undefined;
  if (environment.notations.some(item => item.token === token && item.fixity === "binder" &&
      item.module === scope.moduleName && item.operandType === operandType)) {
    throw new SurfaceError(line.number, `notation ${token} is already declared in this module`);
  }
  environment.notations.push({
    token, precedence: bodyPrecedence ?? BINDER_BODY_PRECEDENCE, fixity: "binder", associativity: "none", kind: "function", reversed: false, target,
    ...(operandType ? { operandType } : {}), ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `notation sequence taylorTerms`: the bounded graph `taylorTerms(f, X, B)`,
 * defined by `defgraph` as the image of `k ↦ value` over its domain, is
 * written in a big operator by that value, `∑ k ≤ n, f⁽ᵏ⁾(A) * (B - A) ^ k / k!`
 * for `∑ k ≤ n, taylorTerms(f, A, B)(k)`, matching the body against the
 * value with the parameters as pattern variables, and such a sum prints
 * with the value written out. The template is read off the graph's
 * membership law, so nothing is declared twice.
 */
export function elaborateSequenceNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, rawTarget: string,
): void {
  const target = resolveExisting(surfaceSymbol(rawTarget), scope,
    candidate => kernel.definitions.get(candidate)?.kind === "replacement", line.number, "sequence notation graph defined by defgraph");
  const record = kernel.definitions.get(target)!;
  let membership = record.properties.get("membership");
  const bound: string[] = [];
  while (membership?.tag === "forall") { bound.push(membership.variable); membership = membership.body; }
  const image = membership?.tag === "iff" && membership.right.tag === "exists" && membership.right.body.tag === "and" &&
    membership.right.body.right.tag === "eq" ? membership.right : undefined;
  const pairing = image?.body.tag === "and" && image.body.right.tag === "eq" ? image.body.right.left : undefined;
  if (!image || !pairing || pairing.tag !== "app" || pairing.args.length !== 2 || shortName(pairing.fn) !== "orderedPair" ||
      pairing.args[0]!.tag !== "var" || pairing.args[0]!.name !== image.variable) {
    throw new SurfaceError(line.number, `${rawTarget} is not a graph of the form { (k ↦ value) | k ∈ A }`);
  }
  const token = shortName(target);
  if (environment.notations.some(item => item.fixity === "sequence" && item.target === target && item.module === scope.moduleName)) {
    throw new SurfaceError(line.number, `notation sequence ${rawTarget} is already declared in this module`);
  }
  environment.notations.push({
    token, precedence: 0, fixity: "sequence", associativity: "none", kind: "function", reversed: false, target,
    template: pairing.args[1]!, parameters: [...record.parameters], index: image.variable, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `notation coercion realNat for Nat, Real`: an operand of the first sort
 * in a position of the second, an operand of a typed operator, a typed
 * comparison, or an equation whose other side has the second sort, is read
 * through the function, and prints without it where the position shows
 * the sort. Numerals keep their own typed declarations.
 */
export function elaborateCoercionNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  rawTarget: string, rawFrom: string, rawTo: string,
): void {
  const target = resolveExisting(surfaceSymbol(rawTarget), scope,
    candidate => kernel.functions.get(candidate) === 1, line.number, "unary coercion function");
  const operandType = resolveExisting(surfaceSymbol(rawFrom), scope,
    candidate => kernel.predicates.get(candidate) === 1, line.number, "unary soft type for the coercion's operand");
  const resultType = resolveExisting(surfaceSymbol(rawTo), scope,
    candidate => kernel.predicates.get(candidate) === 1, line.number, "unary soft type for the coercion's result");
  if (operandType === resultType) throw new SurfaceError(line.number, "a coercion must change the sort");
  if (environment.notations.some(item => item.fixity === "coercion" && item.module === scope.moduleName &&
      item.operandType === operandType && item.resultType === resultType)) {
    throw new SurfaceError(line.number, `a coercion from ${rawFrom} to ${rawTo} is already declared in this module`);
  }
  environment.notations.push({
    token: shortName(target), precedence: 1_000, fixity: "coercion", associativity: "none", kind: "function",
    reversed: false, target, operandType, resultType, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `notation alias "C" => choose`: the function is written and printed as
 * `C(...)` wherever the alias is visible. A variable of the same name in
 * scope still denotes the variable.
 */
export function elaborateAliasNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, token: string, rawTarget: string,
): void {
  const target = resolveExisting(surfaceSymbol(rawTarget), scope, candidate => kernel.functions.has(candidate), line.number, "alias notation target");
  const sameScope = environment.notations.find(item => item.token === token && item.module === scope.moduleName && item.fixity === "alias");
  if (sameScope) throw new SurfaceError(line.number, `notation ${token} is already declared in this module`);
  environment.notations.push({
    token, precedence: 1_000, fixity: "alias", associativity: "none", kind: "function", reversed: false, target,
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `notation alias "C(S, ℝ)" => continuousFunctions(S)`: the written
 * arguments are the target's parameters, identifiers, and fixed terms, ℝ,
 * that an application must match. The target applies the parameters in
 * order, so the form prints back as written.
 */
export function elaboratePatternAliasNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  token: string, rawPattern: string, rawTarget: string, rawParameters: string,
): void {
  const parameters = splitTopLevel(rawParameters, ",").map(item => item.trim());
  const identifier = /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u;
  if (!parameters.length || parameters.some(item => !identifier.test(item)) || new Set(parameters).size !== parameters.length) {
    throw new SurfaceError(line.number, "a pattern alias names its target applied to distinct parameters, `C(S, ℝ) => f(S)`");
  }
  const target = resolveExisting(surfaceSymbol(rawTarget), scope, candidate => kernel.functions.get(candidate) === parameters.length,
    line.number, "alias notation target");
  const variables = new Set(parameters);
  const written = splitTopLevel(rawPattern, ",").map(item => item.trim()).map(item =>
    variables.has(item) ? v(item) : parseTerm(item, kernel, new Set(), line.number, scope));
  if (parameters.some(name => !written.some(term => term.tag === "var" && term.name === name))) {
    throw new SurfaceError(line.number, "every parameter of a pattern alias is one of its written arguments");
  }
  if (!written.some(term => freeTermVariables(term).size === 0)) {
    throw new SurfaceError(line.number, "a pattern alias fixes at least one argument; write `notation alias \"C\" => f` otherwise");
  }
  environment.notations.push({
    token, precedence: 1_000, fixity: "alias", associativity: "none", kind: "function", reversed: false, target,
    parameters, leadingArguments: written,
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/** The application a pattern alias reads, when the written arguments match its fixed ones. */
export function patternAliasApplication(notations: readonly SurfaceNotationRecord[] | undefined, args: readonly Term[]): Term | undefined {
  for (const notation of notations ?? []) {
    const pattern = notation.leadingArguments;
    if (!notation.parameters || !pattern || pattern.length !== args.length) continue;
    const bound = new Map<string, Term>();
    if (!pattern.every((item, index) => item.tag === "var" && notation.parameters!.includes(item.name)
      ? (bound.has(item.name) ? termEquals(bound.get(item.name)!, args[index]!) : (bound.set(item.name, args[index]!), true))
      : termEquals(item, args[index]!))) continue;
    return app(notation.target, ...notation.parameters.map(name => bound.get(name)!));
  }
  return undefined;
}
