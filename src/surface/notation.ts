// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { callShape, parseNotationDeclaration } from "./declaration-syntax.ts";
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
import type { HypothesisPattern, SurfaceEnvironment, SurfaceNotationRecord, SurfaceScope } from "./types.ts";
import { SIMPLE_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import type { SourceLine } from "./syntax.ts";
import { mixfixFirstLiteral, parseMixfixPattern } from "../mixfix-pattern.ts";
import { elaborateAliasNotation, elaborateBinderNotation, elaborateCoercionNotation, elaborateMixfixNotation, elaboratePatternAliasNotation, elaborateSequenceNotation } from "./notation-forms.ts";
import { shortName } from "./theorems.ts";
import { resolveExisting, resolveOptional, scopeVisibility, visibleInfixNotationGroups, visibleInstanceNames } from "./resolution.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

export function elaborateNotation(
  kernel: Kernel,
  block: readonly SourceLine[],
  scope: SurfaceScope,
  environment: SurfaceEnvironment,
): void {
  const line = block[0]!;
  if (block.length !== 1) {
    throw new SurfaceError(block[1]!.number, "a notation declaration continues on more indented lines only");
  }
  // The declaration's parts, read once; each form below takes the parts it
  // has and the capture layout its elaborator expects.
  const syntax = parseNotationDeclaration(line.text);
  type Captures = (string | undefined)[] | null;
  const single = (text: string | undefined): text is string => text !== undefined && /^\S+$/u.test(text);
  const identifier = (text: string | undefined): boolean => text !== undefined && /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u.test(text);
  const operandPair = (text: string | undefined): [string, string | undefined] | undefined => {
    if (text === undefined) return undefined;
    const parts = splitTopLevel(text, ",").map(part => part.trim());
    return parts.length <= 2 && parts.every(single) ? [parts[0]!, parts[1]] : undefined;
  };
  const viaCall = (hypothesis: boolean) => syntax?.via?.hypothesis === hypothesis ? callShape(syntax.via.pattern) : undefined;
  const INFIX = ["infixl", "infixr", "infix"];
  const has = (...parts: (keyof NonNullable<typeof syntax>)[]): boolean => Boolean(syntax) &&
    (["precedence", "token", "underscore", "head", "target", "via", "operands"] as const).every(part =>
      parts.includes(part) || syntax![part] === undefined || syntax![part] === false);
  const quoted = syntax?.token;
  const infix: Captures = syntax && INFIX.includes(syntax.form) && has("precedence", "token", "target", "operands") &&
    syntax.precedence && quoted && syntax.arrow && single(syntax.target) && (syntax.operands === undefined || operandPair(syntax.operands))
    ? [line.text, syntax.form, syntax.precedence, quoted, syntax.reverse ? "reverse" : undefined, syntax.target,
      ...(operandPair(syntax.operands) ?? [undefined, undefined])] : null;
  const prefixOrPostfix: Captures = syntax && ["prefix", "postfix"].includes(syntax.form) && has("precedence", "token", "target", "operands") &&
    syntax.precedence && quoted && syntax.arrow && !syntax.reverse && single(syntax.target) && (syntax.operands === undefined || single(syntax.operands))
    ? [line.text, syntax.form, syntax.precedence, quoted, syntax.target, syntax.operands] : null;
  // A unary operator declaration, normalized to the prefix capture layout.
  const prefix = prefixOrPostfix ? [prefixOrPostfix[0], prefixOrPostfix[2], prefixOrPostfix[3], prefixOrPostfix[4], prefixOrPostfix[5]] : null;
  const unaryFixity: "prefix" | "postfix" = prefixOrPostfix?.[1] === "postfix" ? "postfix" : "prefix";
  if (syntax?.form === "alias" && has("token", "target") && identifier(quoted) && syntax.arrow && single(syntax.target)) {
    elaborateAliasNotation(kernel, line, scope, environment, quoted!, syntax.target!);
    return;
  }
  // `notation alias "C(S, ℝ)" => continuousFunctions(S)`: a function written
  // under another name with some arguments fixed, read where the written
  // arguments match and printed back that way.
  const aliasHead = syntax?.form === "alias" && quoted ? callShape(quoted) : undefined;
  const aliasTarget = syntax?.target ? callShape(syntax.target) : undefined;
  if (syntax?.form === "alias" && has("token", "target") && aliasHead && identifier(aliasHead.name) && aliasHead.args &&
      syntax.arrow && aliasTarget && /^[\p{L}_][\p{L}\p{M}\p{N}_'.]*$/u.test(aliasTarget.name)) {
    elaboratePatternAliasNotation(kernel, line, scope, environment, aliasHead.name, aliasHead.args, aliasTarget.name, aliasTarget.args);
    return;
  }
  // `notation binder "∑" => realPartialSum for Real`: the big operator
  // `∑ k < n, uₖ` is realPartialSum(u, n), and prints that way again.
  // `notation binder 61 "∑" => bigSum`: the body of `∑ k < n, …` extends
  // over the operators that bind at least as tightly as the precedence, 61
  // (products, not sums) when none is written.
  if (syntax?.form === "binder" && has("precedence", "token", "target", "operands") && single(quoted) && syntax.arrow &&
      single(syntax.target) && (syntax.operands === undefined || single(syntax.operands))) {
    elaborateBinderNotation(kernel, line, scope, environment, quoted, syntax.target, syntax.operands,
      syntax.precedence ? Number(syntax.precedence) : undefined);
    return;
  }
  // `notation sequence taylorTerms`: the graph is written in a big operator
  // by its value, `∑ k ≤ n, f⁽ᵏ⁾(A) * (B - A) ^ k / k!`, and prints that way.
  if (syntax?.form === "sequence" && has("head") && single(syntax.head) && !syntax.arrow) {
    elaborateSequenceNotation(kernel, line, scope, environment, syntax.head);
    return;
  }
  // `notation coercion realNat for Nat, Real`: a natural number in a real
  // position is read as realNat(n) and prints without the cast.
  const coerced = operandPair(syntax?.operands);
  if (syntax?.form === "coercion" && has("head", "operands") && single(syntax.head) && !syntax.arrow && coerced?.[1]) {
    elaborateCoercionNotation(kernel, line, scope, environment, syntax.head, coerced[0], coerced[1]);
    return;
  }
  // `notation mixfix "_ : _ → _" => FunctionBetween`: a predicate written
  // with its arguments in the placeholders, around the literal tokens.
  // `notation mixfix "_ : _ ⟶ _" => Morphism(M, dom, cod, _, _, _) via hypothesis Category(O, M, dom, cod, comp, id) for O`:
  // the named target arguments are read off a matching hypothesis in scope,
  // the placeholders are written, and `for O` names the objects.
  const mixfixTarget = syntax?.target ? callShape(syntax.target) : undefined;
  const hypothesisCall = viaCall(true);
  if (syntax?.form === "mixfix" && has("token", "target", "via", "operands") && quoted && syntax.arrow && mixfixTarget && hypothesisCall) {
    elaborateMixfixHypothesisNotation(kernel, line, scope, environment, quoted, mixfixTarget.name, mixfixTarget.args,
      hypothesisCall.name, hypothesisCall.args, syntax.operands);
    return;
  }
  // `notation guard "_ : _ ⥤ _" => Functor`: a mixfix predicate form whose
  // predicate is a transparent guard, opened to its conjuncts wherever local
  // evidence is consulted.
  // `notation mixfix "_ ≡ _ (mod _)" => IntegerCongruent($3, $1, $2) for Integer`:
  // the target takes the placeholders in the order it names, and `for`
  // names the sort of the operands.
  if ((syntax?.form === "mixfix" || syntax?.form === "guard") && has("token", "target", "operands") && quoted && syntax.arrow &&
      syntax.target && (single(syntax.target) || mixfixTarget) && (syntax.operands === undefined || single(syntax.operands))) {
    elaborateMixfixNotation(kernel, line, scope, environment, quoted, syntax.target, syntax.form === "guard", syntax.operands);
    return;
  }
  // `notation scoped IsIdeal(R, I) => IsIdeal(R.carrier, R.add, R.zero, R.neg, R.mul, I)`:
  // under a ring scope the written form names the scope in place of its pieces.
  const scopedHead = syntax?.form === "scoped" && syntax.head ? callShape(syntax.head) : undefined;
  if (scopedHead && identifier(scopedHead.name) && has("head", "target") && syntax!.arrow && mixfixTarget) {
    elaborateScopedNotation(kernel, line, scope, environment, scopedHead.name, scopedHead.args, mixfixTarget.name, mixfixTarget.args);
    return;
  }
  const digits = quoted !== undefined && /^\d+$/u.test(quoted);
  const numeral: Captures = syntax?.form === "numeral" && has("token", "target", "operands") && digits && syntax.arrow &&
    single(syntax.target) && single(syntax.operands) ? [line.text, quoted, syntax.target, syntax.operands] : null;
  // `notation infixr 70 "∘" => call2 via hypothesis Category(O, M, dom, cod, _, id) for M`:
  // the operation is the `_` argument of a matching hypothesis in scope, and
  // `for M` names the pattern variable whose members the operands are.
  // `notation postfix 90 "⁻¹" => apply(inv(G), _) via hypothesis Group(G) for carrier(G)`
  // reads a unary operation off the hypothesis the same way.
  // `notation function "ker(f)" => ringKernel(f, R, S[0]) via hypothesis RingHom(f, R, S)`:
  // a function written with an identifier; the parameters in the quoted are
  // its written arguments, and the hypothesis supplies the rest.
  const functionToken = syntax?.form === "function" && quoted ? callShape(quoted) : undefined;
  if (functionToken && identifier(functionToken.name) && !functionToken.args.includes(")") && has("token", "target", "via", "operands") &&
      syntax!.arrow && syntax!.target && hypothesisCall) {
    elaborateFunctionHypothesisNotation(kernel, line, scope, environment, functionToken.name, functionToken.args,
      syntax!.target, hypothesisCall.name, hypothesisCall.args, syntax!.operands);
    return;
  }
  if (syntax && [...INFIX, "prefix", "postfix"].includes(syntax.form) && has("precedence", "token", "target", "via", "operands") &&
      syntax.precedence && quoted && syntax.arrow && syntax.target && hypothesisCall && syntax.operands) {
    elaborateHypothesisNotation(kernel, line, scope, environment, syntax.form, syntax.precedence, quoted,
      syntax.target, hypothesisCall.name, hypothesisCall.args, syntax.operands);
    return;
  }
  // `notation constant "⊥" => bot(P) via hypothesis BoundedLattice(P) for P.points`:
  // a constant of the structure, a term over the pattern variables, read
  // off the hypothesis in scope and printed back with the quoted.
  if (syntax?.form === "constant" && has("token", "target", "via", "operands") && quoted && syntax.arrow && syntax.target &&
      hypothesisCall && syntax.operands) {
    elaborateHypothesisNotation(kernel, line, scope, environment, "constant", "1000", quoted,
      syntax.target, hypothesisCall.name, hypothesisCall.args, syntax.operands);
    return;
  }
  const instanceVia = syntax?.via && !syntax.via.hypothesis && /^\S+\(.*\)$/u.test(syntax.via.pattern) ? syntax.via.pattern : undefined;
  const infixVia: Captures = syntax && INFIX.includes(syntax.form) && has("precedence", "token", "target", "via", "operands") &&
    syntax.precedence && quoted && syntax.arrow && single(syntax.target) && instanceVia && operandPair(syntax.operands)
    ? [line.text, syntax.form, syntax.precedence, quoted, syntax.target, instanceVia, ...operandPair(syntax.operands)!] : null;
  const prefixVia: Captures = syntax?.form === "prefix" && has("precedence", "token", "target", "via", "operands") &&
    syntax.precedence && quoted && syntax.arrow && single(syntax.target) && instanceVia && single(syntax.operands)
    ? [line.text, syntax.precedence, quoted, syntax.target, instanceVia, syntax.operands] : null;
  const numeralVia: Captures = syntax?.form === "numeral" && has("token", "via", "operands") && digits && !syntax.arrow &&
    instanceVia && single(syntax.operands) ? [line.text, quoted, instanceVia, syntax.operands] : null;
  // `notation numeral _ => f(a, b, _) for T`: every literal n of type T is
  // f(a, b, n), so one declaration covers all numerals.
  const templateTarget = syntax?.underscore ? mixfixTarget : undefined;
  const numeralTemplate: Captures = syntax?.form === "numeral" && has("underscore", "target", "operands") && syntax.arrow &&
    templateTarget && single(syntax.operands) ? [line.text, templateTarget.name, templateTarget.args, syntax.operands] : null;
  if (!infix && !prefix && !numeral && !infixVia && !prefixVia && !numeralVia && !numeralTemplate) {
    throw new SurfaceError(line.number, 'expected infix, prefix, postfix, alias, or typed numeral notation');
  }
  const via = Boolean(infixVia || prefixVia || numeralVia);
  const fixity = numeralVia || numeralTemplate ? "numeral" : prefixVia ? "prefix" : infixVia?.[1] ??
    (numeral ? "numeral" : prefix ? unaryFixity : infix![1]!);
  const rawPrecedence = numeralVia || numeralTemplate ? "1000" : prefixVia ? prefixVia[1]! : infixVia ? infixVia[2]! :
    (numeral ? "1000" : prefix ? prefix[1]! : infix![2]!);
  const token = numeralTemplate ? "_" : numeralVia ? numeralVia[1]! : prefixVia ? prefixVia[2]! : infixVia ? infixVia[3]! :
    (numeral ? numeral[1]! : prefix ? prefix[2]! : infix![3]!);
  const reverse = via || prefix || numeral || numeralTemplate ? undefined : infix![4];
  let rawTarget = numeralTemplate ? numeralTemplate[1]! : numeralVia ? undefined : prefixVia ? prefixVia[3]! : infixVia ? infixVia[4]! :
    (numeral ? numeral[2]! : prefix ? prefix[3]! : infix![5]!);
  const instanceQuery = numeralTemplate ? undefined : numeralVia ? numeralVia[2]! : prefixVia ? prefixVia[4]! : infixVia?.[5];
  const rawOperandType = numeralTemplate ? numeralTemplate[3]! : numeralVia ? numeralVia[3]! : prefixVia ? prefixVia[5]! : infixVia ? infixVia[6]! :
    (numeral ? numeral[3]! : prefix ? prefix[4] : infix![6]);
  const rawRightOperandType = infixVia ? infixVia[7] : infix?.[7];
  const precedence = Number(rawPrecedence);
  if (!Number.isSafeInteger(precedence) || precedence < 0 || precedence > 1_000) {
    throw new SurfaceError(line.number, "notation precedence must be an integer from 0 to 1000");
  }
  // An infix operator may also be a word, as in `n choose k`; it is read
  // only between two operands, so it never shadows a name.
  const wordToken = /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u.test(token!);
  // An indexed postfix token, `⁽_⁾`, writes its index between the two
  // halves in superscript: f⁽ᵏ⁾ is iteratedDerivative(f, k).
  const indexedToken = fixity === "postfix" && /^[^\p{L}\p{M}\p{N}\s_(),."]+_[^\p{L}\p{M}\p{N}\s_(),."]+$/u.test(token!);
  // Superscript digits are punctuation here, so that ⁻¹ is a token, and so
  // are modifier letters, so that a postfix ᵀ or ᶜ is one.
  const modifierToken = fixity === "postfix" && /^(?:[^\p{L}\p{M}\p{Nd}\s_(),."]|\p{Lm})+$/u.test(token!);
  if (fixity !== "numeral" && !indexedToken && !modifierToken && !/^[^\p{L}\p{M}\p{N}\s_(),."]+$/u.test(token!) &&
      !(wordToken && (fixity === "infix" || fixity === "infixl" || fixity === "infixr"))) {
    throw new SurfaceError(line.number, "a notation token must be non-alphanumeric punctuation without whitespace, a modifier letter such as ᵀ for a postfix operator, or a word for an infix operator");
  }
  if (["=", "≠", "∈", "∉", "→", "↔", "∧", "∨"].includes(token!)) {
    throw new SurfaceError(line.number, `notation token ${token} is reserved by the formula grammar`);
  }
  const kind = fixity === "infix" ? "predicate" : "function";
  if (reverse && kind !== "predicate") throw new SurfaceError(line.number, "reverse notation is only valid for binary predicates");
  let leadingArguments: readonly Term[] | undefined;
  let definitionTarget: string | undefined;
  if (instanceQuery) {
    const query = /^(\S+?)\((.*)\)$/u.exec(instanceQuery);
    if (!query) throw new SurfaceError(line.number, "malformed notation instance query");
    const predicateName = resolveExisting(surfaceSymbol(query[1]!), scope,
      candidate => kernel.predicates.has(candidate), line.number, "instance predicate");
    const pieces = splitTopLevel(query[2]!, ",");
    const holes = pieces.flatMap((piece, index) => piece.trim() === "_" ? [index] : []);
    if (holes.length !== 1) throw new SurfaceError(line.number, "notation instance query must contain exactly one `_` output");
    const arguments_ = pieces.map(piece => piece.trim() === "_" ? undefined :
      parseTerm(piece, kernel, new Set(), line.number, scope));
    let resolved: InstanceSynthesisResult | undefined;
    try {
      resolved = prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope), [], [], {}, scopeVisibility(kernel, scope)).resolve(predicateName, arguments_);
    } catch (error) {
      if (error instanceof InstanceResolutionError || error instanceof InstanceResolutionLimitError) {
        throw new SurfaceError(line.number, error.message);
      }
      throw error;
    }
    if (!resolved) throw new SurfaceError(line.number, `no instance resolves notation query ${instanceQuery}`);
    const operation = resolved.arguments[holes[0]!]!;
    if (fixity === "numeral") {
      if (operation.tag !== "app" || freeTermVariables(operation).size !== 0) {
        throw new SurfaceError(line.number, "a numeral instance output must be a closed function expression");
      }
      rawTarget = operation.fn;
      leadingArguments = operation.args;
    } else {
      leadingArguments = [operation];
      if (operation.tag === "app" && operation.args.length === 0) definitionTarget = operation.fn;
    }
  }
  if (numeralTemplate) {
    const pieces = splitTopLevel(numeralTemplate[2]!, ",").map(piece => piece.trim());
    if (pieces.length === 0 || pieces.at(-1) !== "_" || pieces.slice(0, -1).includes("_")) {
      throw new SurfaceError(line.number, "a numeral template takes the literal as its last argument, written `_`");
    }
    leadingArguments = pieces.slice(0, -1).map(piece => parseTerm(piece, kernel, new Set(), line.number, scope));
  }
  const unary = fixity === "prefix" || fixity === "postfix";
  const target = resolveExisting(surfaceSymbol(rawTarget!), scope, candidate =>
    kind === "function" ? kernel.functions.get(candidate) ===
      ((fixity === "numeral" ? (numeralTemplate ? 1 : 0) : unary ? (indexedToken ? 2 : 1) : 2) + (leadingArguments?.length ?? 0)) :
      kernel.predicates.get(candidate) === 2 + (leadingArguments?.length ?? 0),
  line.number, `${fixity === "numeral" ? "nullary" : unary ? "unary" : "binary"} ${kind} notation target`);
  const operandType = rawOperandType
    ? resolveExisting(surfaceSymbol(rawOperandType), scope,
      candidate => kernel.predicates.get(candidate) === 1, line.number, "unary soft type for notation")
    : undefined;
  const rightOperandType = rawRightOperandType
    ? resolveExisting(surfaceSymbol(rawRightOperandType), scope,
      candidate => kernel.predicates.get(candidate) === 1, line.number, "right unary soft type for notation")
    : undefined;
  const leftOperandType = rightOperandType ? operandType : undefined;
  const homogeneousOperandType = rightOperandType ? undefined : operandType;
  const sameScope = environment.notations.find(item =>
    item.token === token && item.module === scope.moduleName &&
    item.operandType === homogeneousOperandType && item.leftOperandType === leftOperandType &&
    item.rightOperandType === rightOperandType &&
    (item.fixity ?? "infix") === (fixity === "prefix" || fixity === "postfix" || fixity === "numeral" ? fixity : "infix"));
  if (sameScope) throw new SurfaceError(line.number, `notation ${token} is already declared in this module`);
  environment.notations.push({
    token: token!, precedence,
    ...(fixity === "prefix" || fixity === "postfix" || fixity === "numeral" ? { fixity } : {}),
    associativity: fixity === "infixl" ? "left" : fixity === "infixr" ? "right" : "none",
    kind, reversed: Boolean(reverse), target,
    ...(definitionTarget ? { definitionTarget } : {}),
    ...(leadingArguments ? { leadingArguments } : {}),
    ...(homogeneousOperandType ? { operandType: homogeneousOperandType } : {}),
    ...(leftOperandType ? { leftOperandType } : {}),
    ...(rightOperandType ? { rightOperandType } : {}),
    // A record declared before the module graph has no module; leaving the
    // key out keeps the record identical after a JSON round trip.
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `notation infixr 70 "∘" => call2 via hypothesis Category(O, M, dom, cod, _, id) for M`.
 * The predicate's arguments are pattern variables except for one `_`, the
 * operation; `for M` names the pattern variable that is the operands'
 * carrier. Nothing is resolved here: each use reads the operation off a
 * hypothesis in scope, and several declarations of the same token may name
 * different hypothesis shapes.
 */
export function elaborateHypothesisNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  fixity: string, rawPrecedence: string, token: string, rawTarget: string,
  rawPredicate: string, rawArguments: string, carrierName: string,
): void {
  const precedence = Number(rawPrecedence);
  if (!Number.isSafeInteger(precedence) || precedence < 0 || precedence > 1_000) {
    throw new SurfaceError(line.number, "notation precedence must be an integer from 0 to 1000");
  }
  // Superscript digits are punctuation here, so that ⁻¹ is a token, and so
  // are modifier letters, so that ᶜ is one.
  if (!/^(?:[^\p{L}\p{M}\p{Nd}\s_(),."]|\p{Lm})+$/u.test(token)) {
    throw new SurfaceError(line.number, "a hypothesis notation token must be non-alphanumeric punctuation without whitespace");
  }
  if (["=", "≠", "∈", "∉", "→", "↔", "∧", "∨"].includes(token)) {
    throw new SurfaceError(line.number, `notation token ${token} is reserved by the formula grammar`);
  }
  const unary = fixity === "prefix" || fixity === "postfix";
  const constant = fixity === "constant";
  const pieces = splitTopLevel(rawArguments, ",").map(piece => piece.trim());
  const predicate = resolveExisting(surfaceSymbol(rawPredicate), scope,
    candidate => kernel.predicates.get(candidate) === pieces.length, line.number, "hypothesis notation predicate");
  const holes = pieces.flatMap((piece, index) => piece === "_" ? [index] : []);
  const names = pieces.filter(piece => piece !== "_");
  if (names.some(piece => !SIMPLE_IDENTIFIER.test(piece)) || new Set(names).size !== names.length) {
    throw new SurfaceError(line.number, "the arguments of a hypothesis notation pattern are distinct pattern variables");
  }
  const templateVariables = new Set(names);
  // The templates are read under the hypothesis itself, so that `C.obj`
  // under `Functor(F, C, D)` finds the category the guard opens to.
  const templateScope: SurfaceScope = { ...scope, localFormulas: () => [pred(predicate, ...pieces.map(v))] };
  const template = (text: string, role: string): Term => {
    try { return parseTerm(text, kernel, templateVariables, line.number, templateScope); }
    catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      throw new SurfaceError(line.number, `the ${role} ${text} must be a term over the pattern variables of ${shortName(predicate)}: ${error.message}`);
    }
  };
  // `call2 via hypothesis Category(O, M, dom, cod, _, id)` reads the operation
  // off the `_` hole; `call2(comp(C), _, _) via hypothesis Category(C)` builds
  // it from the pattern variables.
  const written = /^(\S+?)\((.*)\)$/u.exec(rawTarget);
  let output: Term | undefined;
  let targetName: string;
  // `Le(P, _, _) via hypothesis PartialOrder(P)`: an infix predicate whose
  // fixed arguments are read off the hypothesis and whose two placeholders
  // are the operands; the operands' carrier decides between it and the
  // typed declarations of the same token.
  let fixed: { readonly target: number; readonly template: Term }[] | undefined;
  let predicateTarget: string | undefined;
  let structureOperand: string | undefined;
  if (constant) {
    if (holes.length) throw new SurfaceError(line.number, "a hypothesis pattern has no `_` hole for a constant");
    output = template(rawTarget, "constant");
    targetName = output.tag === "app" ? output.fn : rawTarget;
  } else if (written) {
    if (holes.length) throw new SurfaceError(line.number, "a hypothesis pattern has no `_` hole when the target names the operation");
    targetName = written[1]!;
    const targetPieces = splitTopLevel(written[2]!, ",").map(piece => piece.trim());
    const operands = unary ? 1 : 2;
    const functionTarget = resolveOptional(surfaceSymbol(targetName), scope,
      candidate => kernel.functions.get(candidate) === operands + 1);
    predicateTarget = functionTarget === undefined && !unary ? resolveOptional(surfaceSymbol(targetName), scope,
      candidate => kernel.predicates.get(candidate) === targetPieces.length) : undefined;
    if (predicateTarget) {
      if (targetPieces.filter(piece => piece === "_").length !== 2 || targetPieces.length < 3) {
        throw new SurfaceError(line.number, "a binary hypothesis predicate target is written P(…, _, _), with two placeholders among its arguments");
      }
      fixed = targetPieces.flatMap((piece, index) => piece === "_" ? [] : [{ target: index, template: template(piece, "fixed argument") }]);
    } else if (!unary && targetPieces.length === 2 && targetPieces[0] !== "_" && targetPieces[1] === "_") {
      // `quotientGroup(G, _) via hypothesis Group(G) for G`: the left operand
      // is the structure itself and the target takes it with the right operand.
      output = template(targetPieces[0]!, "structure");
      structureOperand = targetPieces[0]!;
    } else {
      if (targetPieces.length !== operands + 1 || targetPieces[0] === "_" || targetPieces.slice(1).some(piece => piece !== "_")) {
        throw new SurfaceError(line.number, unary
          ? "a unary hypothesis notation target is written f(operation, _)"
          : "a binary hypothesis notation target is written op(operation, _, _) or f(structure, _)");
      }
      output = template(targetPieces[0]!, "operation");
    }
  } else {
    if (holes.length !== 1) throw new SurfaceError(line.number, "a hypothesis notation pattern must contain exactly one `_` operation");
    targetName = rawTarget;
    output = v("_");
  }
  const carrier = template(carrierName, "carrier");
  if (freeTermVariables(carrier).size === 0) {
    throw new SurfaceError(line.number, `the carrier ${carrierName} must mention a pattern variable`);
  }
  if (structureOperand && !termEquals(carrier, output!)) {
    throw new SurfaceError(line.number, `a binary hypothesis notation target is written op(operation, _, _), or f(structure, _) with the structure named after for; the carrier ${carrierName} is not ${structureOperand}`);
  }
  const target = predicateTarget ?? (constant ? targetName : resolveExisting(surfaceSymbol(targetName), scope,
    candidate => kernel.functions.get(candidate) === (unary || structureOperand ? 2 : 3), line.number,
    unary ? "unary operation application target"
      : structureOperand ? "structure operation application target" : "binary operation application target"));
  const hypothesis: HypothesisPattern = fixed
    ? { predicate, arity: pieces.length, names: pieces, carriers: [carrier], fixed }
    : { predicate, arity: pieces.length, names: pieces, output: output!, carriers: [carrier],
      ...(structureOperand ? { structureOperand: true as const } : {}) };
  const recordFixity = unary || constant ? fixity as "prefix" | "postfix" | "constant" : undefined;
  const same = environment.notations.find(item => item.token === token && item.module === scope.moduleName &&
    item.fixity === recordFixity && item.hypothesis && JSON.stringify(item.hypothesis) === JSON.stringify(hypothesis));
  if (same) throw new SurfaceError(line.number, `notation ${token} is already declared in this module for this hypothesis`);
  const record: SurfaceNotationRecord = {
    token, precedence, associativity: fixity === "infixl" ? "left" : fixity === "infixr" ? "right" : "none",
    ...(recordFixity ? { fixity: recordFixity } : {}),
    kind: predicateTarget ? "predicate" : "function", reversed: false, target, hypothesis, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  };
  environment.notations.push(record);
  registerNotationGuards(kernel, [record]);
}

/**
 * `notation function "ker(f)" => ringKernel(f, R, S[0]) via hypothesis RingHom(f, R, S)`:
 * a function written with an identifier. The parameters in the token are
 * the written arguments, and the target is a term over them and the pattern
 * variables of the hypothesis, which supplies the rest. A parameter named
 * as a pattern variable is that argument of the hypothesis, so `ker(f)` is
 * read off the hypothesis about `f`; `for X.carrier` names the carrier the
 * free parameters lie in, which chooses between several hypotheses.
 */
export function elaborateFunctionHypothesisNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  token: string, rawParameters: string, rawTarget: string, rawPredicate: string, rawArguments: string,
  carrierName: string | undefined,
): void {
  const parameters = splitTopLevel(rawParameters, ",").map(piece => piece.trim());
  if (!parameters.length || parameters.some(piece => !SIMPLE_IDENTIFIER.test(piece)) ||
      new Set(parameters).size !== parameters.length) {
    throw new SurfaceError(line.number, 'the parameters of a function notation are distinct identifiers, as in "ker(f)"');
  }
  const pieces = splitTopLevel(rawArguments, ",").map(piece => piece.trim());
  const predicate = resolveExisting(surfaceSymbol(rawPredicate), scope,
    candidate => kernel.predicates.get(candidate) === pieces.length, line.number, "hypothesis notation predicate");
  if (pieces.some(piece => !SIMPLE_IDENTIFIER.test(piece)) || new Set(pieces).size !== pieces.length) {
    throw new SurfaceError(line.number, "the arguments of a hypothesis pattern are distinct pattern variables");
  }
  const templateVariables = new Set([...pieces, ...parameters]);
  const templateScope: SurfaceScope = { ...scope, localFormulas: () => [pred(predicate, ...pieces.map(v))] };
  const template = (text: string, role: string): Term => {
    try { return parseTerm(text, kernel, templateVariables, line.number, templateScope); }
    catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      throw new SurfaceError(line.number, `the ${role} ${text} must be a term over the parameters and the pattern variables of ${shortName(predicate)}: ${error.message}`);
    }
  };
  const output = template(rawTarget, "target");
  const free = freeTermVariables(output);
  const unused = parameters.find(parameter => !free.has(parameter));
  if (unused !== undefined) {
    throw new SurfaceError(line.number, `the parameter ${unused} of ${token}(${parameters.join(", ")}) does not occur in ${rawTarget}`);
  }
  const carriers = carrierName === undefined ? [] : [template(carrierName.trim(), "carrier")];
  const hypothesis: HypothesisPattern = { predicate, arity: pieces.length, names: pieces, output, carriers, parameters };
  if (environment.notations.some(item => item.token === token && item.fixity === "function" && item.module === scope.moduleName &&
      JSON.stringify(item.hypothesis ?? null) === JSON.stringify(hypothesis))) {
    throw new SurfaceError(line.number, `notation ${token} is already declared in this module for this hypothesis`);
  }
  const record: SurfaceNotationRecord = {
    token, precedence: 1_000, fixity: "function", associativity: "none", kind: "function", reversed: false,
    target: output.tag === "app" ? output.fn : "$function", hypothesis, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  };
  environment.notations.push(record);
  registerNotationGuards(kernel, [record]);
}

/**
 * `notation mixfix "_ : _ ⟶ _" => Morphism(M, dom, cod, _, _, _) via hypothesis Category(O, M, dom, cod, comp, id) for O`:
 * a typed binder or formula `f : a ⟶ b` is the predicate applied to the
 * arguments a matching hypothesis in scope supplies at the named positions
 * and to the written terms at the placeholders, in order. `for O` names the
 * pattern variable whose members the endpoints are, used with the other
 * fixed arguments to choose between several hypotheses. The predicate
 * becomes a transparent guard: a local fact of it is opened to its
 * definitional conjuncts wherever local evidence is consulted.
 */
export function elaborateMixfixHypothesisNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  pattern: string, rawTarget: string, rawTargetArguments: string, rawPredicate: string, rawArguments: string, carrierName: string | undefined,
): void {
  const trimmed = pattern.trim();
  const parsed = parseMixfixPattern(trimmed);
  if (typeof parsed === "string") {
    throw new SurfaceError(line.number, `${parsed}; a mixfix pattern puts literal tokens (punctuation, words, or brackets) between ` +
      'its placeholders and may end with one, as in "_ : _ ⟶ _"');
  }
  const targetPieces = splitTopLevel(rawTargetArguments, ",").map(piece => piece.trim());
  const target = resolveExisting(surfaceSymbol(rawTarget), scope,
    candidate => kernel.predicates.get(candidate) === targetPieces.length, line.number,
    `mixfix notation target, a predicate of ${targetPieces.length} arguments`);
  const placeholders = targetPieces.flatMap((piece, index) => piece === "_" ? [index] : []);
  if (placeholders.length !== parsed.arity) {
    throw new SurfaceError(line.number, `the target takes ${parsed.arity} placeholder arguments \`_\`, one for each placeholder of the pattern`);
  }
  const pieces = splitTopLevel(rawArguments, ",").map(piece => piece.trim());
  const predicate = resolveExisting(surfaceSymbol(rawPredicate), scope,
    candidate => kernel.predicates.get(candidate) === pieces.length, line.number, "hypothesis notation predicate");
  if (pieces.some(piece => !SIMPLE_IDENTIFIER.test(piece)) || new Set(pieces).size !== pieces.length) {
    throw new SurfaceError(line.number, "the arguments of a hypothesis pattern are distinct pattern variables");
  }
  const templateVariables = new Set(pieces);
  const templateScope: SurfaceScope = { ...scope, localFormulas: () => [pred(predicate, ...pieces.map(v))] };
  const template = (text: string, role: string): Term => {
    try { return parseTerm(text, kernel, templateVariables, line.number, templateScope); }
    catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      throw new SurfaceError(line.number, `the ${role} ${text} must be a term over the pattern variables of ${shortName(predicate)}`);
    }
  };
  const fixed = targetPieces.flatMap((piece, index) =>
    piece === "_" ? [] : [{ target: index, template: template(piece, "fixed argument") }]);
  const carriers = carrierName === undefined ? [] :
    splitTopLevel(carrierName, ",").map(piece => template(piece.trim(), "carrier"));
  const hypothesis: HypothesisPattern = { predicate, arity: pieces.length, names: pieces, carriers, fixed };
  if (environment.notations.some(item => item.token === trimmed && item.fixity === "mixfix" && item.module === scope.moduleName &&
      JSON.stringify(item.hypothesis ?? null) === JSON.stringify(hypothesis))) {
    throw new SurfaceError(line.number, `notation ${trimmed} is already declared in this module for this hypothesis`);
  }
  const record: SurfaceNotationRecord = {
    token: trimmed, precedence: 0, fixity: "mixfix", associativity: "none", kind: "predicate", reversed: false, target,
    hypothesis, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  };
  environment.notations.push(record);
  registerNotationGuards(kernel, [record]);
}

/**
 * `notation scoped IsIdeal(R, I) => IsIdeal(R.carrier, R.add, R.zero, R.neg, R.mul, I)`:
 * under a ring scope the written form names the scope in place of its
 * pieces. The written parameters are distinct pattern variables, and each
 * argument of the target is one of them passed through, or a piece of one
 * that must name an active scope, `R.add`. A parameter whose only piece is
 * the carrier also accepts an ordinary set. The target is a predicate or a
 * function of as many arguments as the expansion lists.
 */
export function elaborateScopedNotation(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  head: string, rawParameters: string, rawTarget: string, rawArguments: string,
): void {
  const parameters = rawParameters.trim() ? splitTopLevel(rawParameters, ",").map(piece => piece.trim()) : [];
  if (!parameters.length || parameters.some(piece => !SIMPLE_IDENTIFIER.test(piece)) || new Set(parameters).size !== parameters.length) {
    throw new SurfaceError(line.number, `the parameters of the scoped notation ${head} are distinct pattern variables`);
  }
  const pieces = rawArguments.trim() ? splitTopLevel(rawArguments, ",").map(piece => piece.trim()) : [];
  const expansion: ScopedArgument[] = pieces.map(piece => {
    const dotted = /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\.(carrier|add|zero|neg|mul|one)$/u.exec(piece);
    if (dotted) {
      if (!parameters.includes(dotted[1]!)) throw new SurfaceError(line.number, `${piece} is not a piece of a parameter of ${head}`);
      return { parameter: dotted[1]!, piece: dotted[2] as RingPiece };
    }
    if (!parameters.includes(piece)) {
      throw new SurfaceError(line.number, `the argument ${piece} of the target must be a parameter of ${head}, or a ring piece of one, as R.add`);
    }
    return { parameter: piece };
  });
  for (const parameter of parameters) {
    const uses = expansion.filter(argument => argument.parameter === parameter);
    if (!uses.length) throw new SurfaceError(line.number, `the parameter ${parameter} of ${head} is not used by the target`);
    if (uses.some(use => use.piece) && uses.some(use => !use.piece)) {
      throw new SurfaceError(line.number, `the parameter ${parameter} of ${head} names a ring scope in one argument and is passed through in another`);
    }
  }
  if (!expansion.some(argument => argument.piece)) {
    throw new SurfaceError(line.number, `the scoped notation ${head} names no ring scope piece, as R.carrier or R.mul, in the target`);
  }
  const symbol = surfaceSymbol(rawTarget);
  const predicate = resolveOptional(symbol, scope, candidate => kernel.predicates.get(candidate) === expansion.length);
  const fn = resolveOptional(symbol, scope, candidate => kernel.functions.get(candidate) === expansion.length);
  if (predicate && fn) {
    throw new SurfaceError(line.number, `ambiguous scoped notation target ${rawTarget}: a predicate and a function of ${expansion.length} arguments`);
  }
  const target = predicate ?? fn;
  if (!target) throw new SurfaceError(line.number, `unknown scoped notation target ${rawTarget}, a predicate or function of ${expansion.length} arguments`);
  if (environment.notations.some(item => item.fixity === "scoped" && item.token === head && item.module === scope.moduleName &&
      item.parameters?.length === parameters.length)) {
    throw new SurfaceError(line.number, `scoped notation ${head} of ${parameters.length} arguments is already declared in this module`);
  }
  environment.notations.push({
    token: head, precedence: 1_000, fixity: "scoped", associativity: "none", kind: predicate ? "predicate" : "function",
    reversed: false, target, parameters, expansion, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * The visible scoped notation a written name of `count` arguments selects,
 * or undefined; several declarations for one name and count are ambiguous.
 */
export function scopedNotationFor(
  kernel: Kernel, scope: SurfaceScope, line: number, kind: "function" | "predicate", written: string, count: number,
): SurfaceNotationRecord | undefined {
  const candidates = visibleInfixNotationGroups(kernel, scope, line, kind, "scoped").get(shortName(written)) ?? [];
  const matching = candidates.filter(item => item.parameters?.length === count);
  if (matching.length > 1) {
    throw new SurfaceError(line, `ambiguous scoped notation ${written}; it is declared for ${matching.map(item => shortName(item.target)).join(" and ")}`);
  }
  return matching[0];
}

/**
 * The target's arguments for a written scoped form: a parameter passed
 * through is the written argument, a piece is read off the active ring
 * scope the written argument names, and a parameter used only as a carrier
 * may be an ordinary set.
 */
export function expandScopedArguments(
  record: SurfaceNotationRecord, written: readonly string[], argument: (index: number) => Term,
  scope: SurfaceScope, line: number, head: string,
): Term[] {
  const rings = scope.ringAliases ?? scope.rings ?? [];
  const parsed = new Map<number, Term>();
  const term = (index: number): Term => {
    const cached = parsed.get(index);
    if (cached) return cached;
    const value = argument(index);
    parsed.set(index, value);
    return value;
  };
  return record.expansion!.map(item => {
    const index = record.parameters!.indexOf(item.parameter);
    if (!item.piece) return term(index);
    const name = written[index]!.trim();
    const ring = rings.find(candidate => candidate.name === name);
    if (ring) return ring[item.piece];
    if (record.expansion!.every(other => other.parameter !== item.parameter || other.piece === "carrier")) return term(index);
    throw new SurfaceError(line, `${head} argument ${index + 1} requires a scoped ring name; ${name} is not an active ring notation`);
  });
}

/**
 * Enter the predicates that hypothesis notations single out in the
 * type-system registry: the hypothesis shapes bind rule variables their
 * conclusions leave open, and a mixfix target is a transparent guard.
 */
export function registerNotationGuards(kernel: Kernel, notations: readonly SurfaceNotationRecord[]): void {
  for (const notation of notations) {
    // A plain mixfix form is a guard when it types a binder, as `f : A → B`
    // does, or is declared one; a relation such as `a ≡ b (mod m)` is not.
    if (notation.fixity === "mixfix" && !notation.hypothesis && (notation.transparent || mixfixFirstLiteral(notation.token) === ":")) {
      registerGuardPredicate(kernel, notation.target, notation.transparent ? "transparent" : "binding", notation.module);
    }
    if (!notation.hypothesis) continue;
    registerGuardPredicate(kernel, notation.hypothesis.predicate, "binding", notation.module);
    // The predicate of a mixfix or infix form supplied by a hypothesis, such
    // as `Le(P, a, b)` for `a ≤ b`, opens to its definition wherever local
    // evidence is consulted.
    if (notation.fixity === "mixfix" || notation.kind === "predicate") {
      registerGuardPredicate(kernel, notation.target, "transparent", notation.module);
    }
  }
}
