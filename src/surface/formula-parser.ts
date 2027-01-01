// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { applicationSyntax, quantifierSyntax, type QuantifierForm } from "./formula-syntax.ts";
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
import type { SurfaceNotationRecord, SurfaceScope } from "./types.ts";
import { surfaceEnvironments, surfaceState } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import { expandScopedArguments, scopedNotationFor } from "./notation.ts";
import { shortName } from "./theorems.ts";
import type { LocalProof, TacticGoal } from "./theorems.ts";
import { parseProofExpression } from "./proof-expressions.ts";
import { notationIsTyped, notationOperandTypes, notationTypeLabel, resolveExisting, resolveOptional, scopeVisibility, visibleInfixNotationGroups } from "./resolution.ts";
import { binderAssumptions, boundedCarrierType, classExpressionFreeVariables, classMembershipFormula, explicitClassExpression, freshSurfaceVariable, parseBinderGroups, parseClassExpression, parseMixfixFormula, resolveBinderTypes, selectInfixPredicateShape, shapeApplication, structureCarrier } from "./binders.ts";
import { QUOTIENT_NAT, elaborateApplicationArguments, harmonizeCoercedEquation, harmonizeProductPairNumerals, harmonizeTypedNumerals, membershipRuleSorter, naturalizeRingNumerals, naturallyPlaced, rejectAnnotatedArguments, rejectAnnotationAgainstOperand, rejectConflictingMembership, requiredTypedNumeral, rereadQuotient, termHasType, termTypeNames, typedNumeral } from "./sorts.ts";
import { annotationLabel, argumentCodomain, argumentDomain, harmonizeStructureNumerals, rejectUnplacedRingComparison } from "./hypothesis-notation.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

export function parseFormula(
  text: string,
  kernel: Kernel,
  variables: ReadonlySet<string>,
  line: number,
  scope: SurfaceScope,
  classParameters: ReadonlySet<string> = new Set(),
): Formula {
  const source = stripOuterParentheses(text.trim());
  // `∀ (a b ∈ obj(C)) (f : a ⟶ b), φ`: binder groups as in a theorem header,
  // each guard in scope for the later binders and for the body.
  const quantified = quantifierSyntax(source);
  const captured = (form: QuantifierForm, ...parts: (string | undefined)[]) => quantified?.form === form
    ? [source, quantified.keyword, ...parts] : null;
  const grouped = captured("groups", quantified?.rest);
  if (grouped) {
    const universal = grouped[1] === "forall" || grouped[1] === "∀";
    const groups = parseBinderGroups(grouped[2]!, line);
    if (!groups.rest.startsWith(",")) throw new SurfaceError(line, "a quantifier over binder groups needs a comma after its binders");
    const binders = resolveBinderTypes(groups.binders, kernel, scope, line, [], variables);
    const nestedVariables = new Set(variables);
    const nestedTypes = new Map(scope.binderTypes ?? []);
    for (const binder of binders) { nestedVariables.add(binder.name); nestedTypes.set(binder.name, binder); }
    const guards = binderAssumptions(binders);
    const body = parseFormula(groups.rest.slice(1), kernel, nestedVariables, line,
      { ...scope, binderTypes: nestedTypes, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...guards] },
      classParameters);
    return binders.reduceRight<Formula>((result, binder) => {
      const guard = binderAssumptions([binder])[0];
      const inner = guard ? (universal ? imp(guard, result) : and(guard, result)) : result;
      return universal ? forall(binder.name, inner) : exists(binder.name, inner);
    }, body);
  }
  // `∃ m n : ℕ, φ` and `∀ f : A → B, φ`: the typed binders of a theorem
  // header without their parentheses, read as the group `(m n : ℕ)`.
  const typedPrefix = captured("typed", quantified?.names.join(" "), quantified?.rest);
  if (typedPrefix) {
    const comma = findTopLevel(typedPrefix[3]!, ",");
    if (comma < 0) throw new SurfaceError(line, "a typed quantifier needs a comma after its type");
    const type = typedPrefix[3]!.slice(0, comma).trim();
    const body = typedPrefix[3]!.slice(comma + 1).trim();
    if (!type || !body) throw new SurfaceError(line, "malformed typed quantifier");
    return parseFormula(`${typedPrefix[1]} (${typedPrefix[2]!.trim()} : ${type}), ${body}`,
      kernel, variables, line, scope, classParameters);
  }
  // `∀ k ≤ n, φ` and `∀ k < n, φ` bind natural numbers below a bound:
  // `∀ k, Nat(k) → k ≤ n → φ`, with Nat(k) in scope for φ.
  const orderedPrefix = captured("ordered", quantified?.names.join(" "), quantified?.relation, quantified?.rest);
  if (orderedPrefix) {
    const names = orderedPrefix[2]!.trim().split(/\s+/);
    const comma = findTopLevel(orderedPrefix[4]!, ",");
    if (comma < 0) throw new SurfaceError(line, "a bounded quantifier needs a comma after its bound");
    const boundSource = orderedPrefix[4]!.slice(0, comma).trim();
    const bodySource = orderedPrefix[4]!.slice(comma + 1).trim();
    if (!boundSource || !bodySource) throw new SurfaceError(line, "malformed bounded quantifier");
    const nestedVariables = new Set(variables);
    const nestedTypes = new Map(scope.binderTypes ?? []);
    for (const name of names) {
      if (variables.has(name)) throw new SurfaceError(line, `${name} is already bound; a bounded quantifier binds a fresh variable`);
      nestedVariables.add(name);
      nestedTypes.set(name, { name, type: "Nat" });
    }
    const sorts = names.map(name => pred("Nat", v(name)));
    const nestedScope: SurfaceScope = { ...scope, binderTypes: nestedTypes, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...sorts] };
    const bounds = names.map(name => parseFormula(`${name} ${orderedPrefix[3]} ${boundSource}`, kernel, nestedVariables, line, nestedScope, classParameters));
    const body = parseFormula(bodySource, kernel, nestedVariables, line,
      { ...nestedScope, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...sorts, ...bounds] }, classParameters);
    const universal = orderedPrefix[1] === "forall" || orderedPrefix[1] === "∀";
    return names.reduceRight<Formula>((result, name, index) => universal
      ? forall(name, imp(sorts[index]!, imp(bounds[index]!, result)))
      : exists(name, and(sorts[index]!, and(bounds[index]!, result))), body);
  }
  // `∀ X Y ⊆ V, φ` binds each variable as a subset of V, in scope for φ:
  // `∀ X, X ⊆ V → φ`, and `∃ X ⊆ V, φ` is `∃ X, X ⊆ V ∧ φ`.
  const subsetPrefix = captured("subset", quantified?.names.join(" "), quantified?.rest);
  if (subsetPrefix) {
    const names = subsetPrefix[2]!.trim().split(/\s+/);
    const comma = findTopLevel(subsetPrefix[3]!, ",");
    if (comma < 0) throw new SurfaceError(line, "a subset-bounded quantifier needs a comma after its bound");
    const boundSource = subsetPrefix[3]!.slice(0, comma).trim();
    const bodySource = subsetPrefix[3]!.slice(comma + 1).trim();
    if (!boundSource || !bodySource) throw new SurfaceError(line, "malformed subset-bounded quantifier");
    const nestedVariables = new Set(variables);
    const nestedTypes = new Map(scope.binderTypes ?? []);
    for (const name of names) {
      if (variables.has(name)) throw new SurfaceError(line, `${name} is already bound; a bounded quantifier binds a fresh variable`);
      nestedVariables.add(name);
      nestedTypes.set(name, { name, type: "Set" });
    }
    const nestedScope: SurfaceScope = { ...scope, binderTypes: nestedTypes };
    const bounds = names.map(name => parseFormula(`${name} ⊆ ${boundSource}`, kernel, nestedVariables, line, nestedScope, classParameters));
    const body = parseFormula(bodySource, kernel, nestedVariables, line,
      { ...nestedScope, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...bounds] }, classParameters);
    const universal = subsetPrefix[1] === "forall" || subsetPrefix[1] === "∀";
    return names.reduceRight<Formula>((result, name, index) => universal
      ? forall(name, imp(bounds[index]!, result))
      : exists(name, and(bounds[index]!, result)), body);
  }
  // `∀ a b ∈ A, φ` binds each variable by membership in A, in scope for φ.
  const boundedPrefix = captured("member", quantified?.names.join(" "), quantified?.rest);
  if (boundedPrefix) {
    const names = boundedPrefix[2]!.trim().split(/\s+/);
    if (names.some(name => !SIMPLE_IDENTIFIER.test(name))) throw new SurfaceError(line, "malformed bounded quantified variable");
    const comma = findTopLevel(boundedPrefix[3]!, ",");
    if (comma < 0) throw new SurfaceError(line, "a bounded quantifier needs a comma after its carrier");
    const boundSource = boundedPrefix[3]!.slice(0, comma).trim();
    const bodySource = boundedPrefix[3]!.slice(comma + 1).trim();
    if (!boundSource || !bodySource) throw new SurfaceError(line, "malformed bounded quantifier");
    const bound = structureCarrier(kernel, scope, parseTerm(boundSource, kernel, variables, line, scope));
    const nestedVariables = new Set(variables);
    const nestedTypes = new Map(scope.binderTypes ?? []);
    for (const name of names) {
      nestedVariables.add(name);
      nestedTypes.set(name, { name, type: boundedCarrierType(kernel, bound) ?? "Set" });
    }
    const memberships = names.map(name => pred("in", v(name), bound));
    const body = parseFormula(bodySource, kernel, nestedVariables, line,
      { ...scope, binderTypes: nestedTypes, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...memberships] },
      classParameters);
    const universal = boundedPrefix[1] === "forall" || boundedPrefix[1] === "∀";
    return names.reduceRight<Formula>((result, name, index) => universal
      ? forall(name, imp(memberships[index]!, result))
      : exists(name, and(memberships[index]!, result)), body);
  }
  const quantifier = captured("plain", quantified?.names[0], quantified?.rest);
  if (quantifier) {
    if (!SIMPLE_IDENTIFIER.test(quantifier[2]!)) throw new SurfaceError(line, "malformed quantified variable");
    const nestedVariables = new Set(variables);
    nestedVariables.add(quantifier[2]!);
    const body = parseFormula(quantifier[3]!, kernel, nestedVariables, line, scope, classParameters);
    return quantifier[1] === "forall" || quantifier[1] === "∀" ? forall(quantifier[2]!, body) : exists(quantifier[2]!, body);
  }
  // A visible mixfix predicate notation, such as `f : A → B` for
  // FunctionBetween(f, A, B): its literal tokens at the top level with a
  // term in every placeholder.
  const mixfixFormula = parseMixfixFormula(source, kernel, variables, line, scope);
  if (mixfixFormula) return mixfixFormula;
  const binary: readonly [string, (left: Formula, right: Formula) => Formula][] = [
    ["<->", iff], ["↔", iff], ["->", imp], ["→", imp],
    [" or ", or], ["∨", or], [" and ", and], ["∧", and],
  ];
  // A quantifier at the top level extends to the end of the formula, so a
  // connective after it belongs to its body: `P ∧ ∀ x, Q → R` is
  // `P ∧ ∀ x, (Q → R)`, and `(∀ x, Q) → R` needs its parentheses. The
  // connectives that split the formula are sought before the quantifier.
  const quantifierAt = findTopLevelQuantifier(source);
  const head = quantifierAt < 0 ? source : source.slice(0, quantifierAt);
  for (const [operator, build] of binary) {
    const index = findTopLevel(head, operator);
    if (index >= 0) {
      const left = parseFormula(source.slice(0, index), kernel, variables, line, scope, classParameters);
      // A conjunction's left side may carry soft-type evidence used by its
      // right side, as in `p ∈ ℝ × ℝ ∧ p = (A ↦ 0)`, and an implication's
      // antecedent may supply the notation of its consequent, as
      // `Category(C) → ∀ (f : a ⟶ b), …` does. This affects only elaboration
      // of notation; the kernel still receives an and or an imp.
      const rightScope = operator === " and " || operator === "∧" || operator === "->" || operator === "→"
        ? { ...scope, localFormulas: () => [...(scope.localFormulas?.() ?? []), left] }
        : scope;
      const right = parseFormula(source.slice(index + operator.length), kernel,
        variables, line, rightScope, classParameters);
      return build(left, right);
    }
  }
  if (source.startsWith("not ")) return not(parseFormula(source.slice(4), kernel, variables, line, scope, classParameters));
  if (source.startsWith("¬")) return not(parseFormula(source.slice(1), kernel, variables, line, scope, classParameters));
  if (source === "false" || source === "False" || source === "⊥") return bottom;
  if (source === "true" || source === "True") return imp(bottom, bottom);
  const classEquality = findTopLevel(source, "=");
  if (classEquality >= 0) {
    const leftSource = source.slice(0, classEquality).trim();
    const rightSource = source.slice(classEquality + 1).trim();
    if (explicitClassExpression(leftSource, kernel, scope, classParameters) ||
        explicitClassExpression(rightSource, kernel, scope, classParameters)) {
      const environment = surfaceEnvironments.get(kernel)!;
      const left = parseClassExpression(leftSource, kernel, variables, line, scope, classParameters);
      const right = parseClassExpression(rightSource, kernel, variables, line, scope, classParameters);
      const forbidden = new Set(variables);
      classExpressionFreeVariables(left, forbidden);
      classExpressionFreeVariables(right, forbidden);
      const element = freshSurfaceVariable("x", forbidden);
      return forall(element, iff(
        classMembershipFormula(left, v(element), kernel, environment),
        classMembershipFormula(right, v(element), kernel, environment),
      ));
    }
  }
  // `x ∉ A` abbreviates `¬(x ∈ A)`, as `≠` abbreviates a negated equality.
  const nonMembership = findTopLevel(source, "∉");
  if (nonMembership >= 0) {
    return not(parseFormula(
      `${source.slice(0, nonMembership)} ∈ ${source.slice(nonMembership + 1)}`,
      kernel, variables, line, scope, classParameters,
    ));
  }
  for (const operator of [" in ", "∈"] as const) {
    const index = findTopLevel(source, operator);
    if (index >= 0) {
      let element = parseTerm(source.slice(0, index), kernel, variables, line, scope);
      const container = source.slice(index + operator.length).trim();
      // A quotient of naturals asserted to lie in ℝ, ℚ, or ℤ is read there.
      const numberSort = ({ "ℝ": "Real", "ℚ": "Rational", "ℤ": "Integer" } as Record<string, string>)[container];
      const sortName = numberSort && containsFunction(element, QUOTIENT_NAT)
        ? resolveOptional(numberSort, scope, candidate => kernel.predicates.get(candidate) === 1) : undefined;
      if (sortName) element = parseTerm(source.slice(0, index), kernel, variables, line, scope, sortName);
      const environment = surfaceEnvironments.get(kernel);
      if (environment && explicitClassExpression(container, kernel, scope, classParameters)) {
        return classMembershipFormula(
          parseClassExpression(container, kernel, variables, line, scope, classParameters), element, kernel, environment);
      }
      return pred("in", element, structureCarrier(kernel, scope, parseTerm(container, kernel, variables, line, scope)));
    }
  }
  // A chained comparison, a ≤ v < b, is the conjunction of its links,
  // a ≤ v ∧ v < b, as on paper.
  const chain = comparisonChain(source);
  if (chain) {
    return and(parseFormula(chain[0], kernel, variables, line, scope), parseFormula(chain[1], kernel, variables, line, scope));
  }
  // a ≥ b is b ≤ a, and a > b is b < a, in every sort: the flipped
  // comparison takes the ≤ or < its operands' sort declares, so a ≥ over ℚ
  // is never read as the ≥ of another sort that happens to be in scope.
  for (const [flipped, plain] of [["≥", "≤"], [">", "<"]] as const) {
    const index = findTopLevel(source, flipped);
    if (index >= 0 && visibleInfixNotationGroups(kernel, scope, line, "predicate").has(plain)) {
      return parseFormula(`${source.slice(index + flipped.length).trim()} ${plain} ${source.slice(0, index).trim()}`,
        kernel, variables, line, scope);
    }
  }
  const relationNotationGroups = [...visibleInfixNotationGroups(kernel, scope, line, "predicate").entries()]
    .sort(([left], [right]) => right.length - left.length || left.localeCompare(right));
  for (const [token, visible] of relationNotationGroups) {
    const index = findTopLevel(source, token);
    if (index >= 0) {
      // The operands of `⊆` and `⊂` are sets of elements, so a structure
      // variable there is its carrier.
      const setRelation = visible.some(item => ["Subset", "ProperSubset"].includes(shortName(item.target)));
      const operand = (text: string): Term => {
        const term = parseTerm(text, kernel, variables, line, scope);
        return setRelation ? structureCarrier(kernel, scope, term) : term;
      };
      let [leftOperand, rightOperand] = [operand(source.slice(0, index)), operand(source.slice(index + token.length))];
      // A quotient of naturals compared with a term of another sort is read
      // in that sort: 1 / n < ε with ε real is 1 / (n:R) < ε.
      [leftOperand, rightOperand] = [
        rereadQuotient(kernel, scope, leftOperand, rightOperand, sort =>
          parseTerm(source.slice(0, index), kernel, variables, line, scope, sort)),
        rereadQuotient(kernel, scope, rightOperand, leftOperand, sort =>
          parseTerm(source.slice(index + token.length), kernel, variables, line, scope, sort)),
      ];
      const [left, right] = naturalizeRingNumerals(kernel, scope, leftOperand, rightOperand);
      rejectUnplacedRingComparison(kernel, scope, left, right, token, line);
      rejectAnnotationAgainstOperand(kernel, scope, line, left, right, token);
      rejectConflictingMembership(kernel, scope, line, left);
      rejectConflictingMembership(kernel, scope, line, right);
      // A predicate supplied by a hypothesis in scope, `a ≤ b` under an
      // order, when an operand lies in its carrier; otherwise the typed
      // declarations of the token decide as they do with no hypothesis.
      const supplied = visible.filter(item => item.hypothesis?.fixed);
      const candidates = visible.filter(item => !item.hypothesis);
      if (supplied.length) {
        const shape = selectInfixPredicateShape(kernel, scope, supplied, candidates, [left, right], line);
        if (shape) return shapeApplication(shape, [left, right]);
      }
      const leftTypes = termTypeNames(kernel, left, scope);
      const rightTypes = termTypeNames(kernel, right, scope);
      // `Set` is the ambient kernel sort.  A term declared as Set may still
      // acquire its mathematical carrier
      // from the other operand (or from a typed numeral).
      const informativeLeft = new Set([...leftTypes].filter(type => type !== "Set"));
      const informativeRight = new Set([...rightTypes].filter(type => type !== "Set"));
      const exactTyped = candidates.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        return leftType && rightType && leftTypes.has(leftType) && rightTypes.has(rightType);
      });
      const compatibleTyped = candidates.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        return leftType && rightType &&
          (informativeLeft.size === 0 || informativeLeft.has(leftType) || typedNumeral(kernel, scope, line, left, leftType) !== undefined) &&
          (informativeRight.size === 0 || informativeRight.has(rightType) || typedNumeral(kernel, scope, line, right, rightType) !== undefined) &&
          (leftTypes.has(leftType) || rightTypes.has(rightType) ||
            typedNumeral(kernel, scope, line, left, leftType) !== undefined || typedNumeral(kernel, scope, line, right, rightType) !== undefined);
      });
      // When one operand says nothing about its carrier, the other operand's
      // own type decides between otherwise compatible candidates: `0 < t`
      // with `t` untyped is the natural order, not a reinterpretation of
      // the numeral in another carrier.
      const sidedTyped = (informativeLeft.size === 0) !== (informativeRight.size === 0)
        ? compatibleTyped.filter(item => {
          const [leftType, rightType] = notationOperandTypes(item);
          return (leftType !== undefined && leftTypes.has(leftType)) || (rightType !== undefined && rightTypes.has(rightType));
        })
        : [];
      const fallback = candidates.filter(item => !notationIsTyped(item));
      // With no carrier information on either side, the natural order is
      // read between variables, or when an operand is placed in ℕ, by a
      // fact, a result sort, or a typing rule, or is a plain numeral; an
      // application placed nowhere is an error.
      const evidenced = candidates.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        return (leftType !== undefined && informativeLeft.has(leftType)) ||
          (rightType !== undefined && informativeRight.has(rightType));
      });
      const natDefault = evidenced.length === 0
        ? candidates.filter(item => {
          const [leftType, rightType] = notationOperandTypes(item);
          return leftType === "Nat" && rightType === "Nat";
        })
        : [];
      // An operand typed by a refinement (Prime(p) for a natural p) selects
      // the carrier its refinement proves, through the same search that
      // discharges soft-type guards.
      const refinedTyped = exactTyped.length === 0 && compatibleTyped.length !== 1 && sidedTyped.length !== 1
        ? candidates.filter(item => {
          const [leftType, rightType] = notationOperandTypes(item);
          if (!leftType || !rightType) return false;
          const leftFits = informativeLeft.size === 0 || leftTypes.has(leftType) ||
            typedNumeral(kernel, scope, line, left, leftType) !== undefined || termHasType(kernel, left, leftType, scope);
          const rightFits = leftFits && (informativeRight.size === 0 || rightTypes.has(rightType) ||
            typedNumeral(kernel, scope, line, right, rightType) !== undefined || termHasType(kernel, right, rightType, scope));
          const evidence = rightFits && (
            (informativeLeft.size > 0 && (leftTypes.has(leftType) || termHasType(kernel, left, leftType, scope))) ||
            (informativeRight.size > 0 && (rightTypes.has(rightType) || termHasType(kernel, right, rightType, scope))));
          return leftFits && rightFits && evidence;
        })
        : [];
      // One operand of a declared sort and the other of a sort coerced to
      // it, n < X for realNat(n) < X.
      const coercions = [...visibleInfixNotationGroups(kernel, scope, line, "function", "coercion").values()].flat();
      const coerced = (term: Term, types: ReadonlySet<string>, type: string): Term | undefined => {
        if (naturalValue(term) !== undefined || types.has(type)) return undefined;
        const coercion = coercions.find(item => item.resultType === type && item.operandType !== undefined && types.has(item.operandType));
        return coercion ? app(coercion.target, term) : undefined;
      };
      const coercible = exactTyped.length === 0 && coercions.length ? candidates.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        if (!leftType || !rightType) return false;
        const leftFits = leftTypes.has(leftType);
        const rightFits = rightTypes.has(rightType);
        return leftFits !== rightFits && (leftFits ? coerced(right, rightTypes, rightType) : coerced(left, leftTypes, leftType)) !== undefined;
      }) : [];
      // Neither operand's sort is known, but one is the value of a function
      // whose typing theorems give it a carrier: rationalCut(p) <
      // rationalCut(q) is the real order by rationalCut.real, not the
      // natural fallback, and a numeral beside such a value is read in the
      // value's sort. A value typed in several carriers needs an annotation.
      const numeral = (term: Term): boolean => naturalValue(term) !== undefined;
      const sortsUnknown = (informativeLeft.size === 0 || numeral(left)) &&
        (informativeRight.size === 0 || numeral(right));
      const typedSorts = [...new Set(candidates.flatMap(item =>
        notationOperandTypes(item).filter((type): type is string => type !== undefined)))];
      const valueSorts = (term: Term): ReadonlySet<string> =>
        sortsUnknown && exactTyped.length === 0 && term.tag === "app" && term.args.length > 0 && !numeral(term)
          ? new Set(functionValueSorts(kernel, term, typedSorts, scopeVisibility(kernel, scope), scope.localFormulas?.() ?? [],
            membershipRuleSorter(kernel, scope, term)))
          : new Set();
      const leftValueSorts = valueSorts(left);
      const rightValueSorts = valueSorts(right);
      const valueTyped = leftValueSorts.size || rightValueSorts.size ? candidates.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        if (!leftType || !rightType) return false;
        return (leftValueSorts.size === 0 || leftValueSorts.has(leftType)) &&
          (rightValueSorts.size === 0 || rightValueSorts.has(rightType)) &&
          (leftValueSorts.has(leftType) || rightValueSorts.has(rightType));
      }) : [];
      if (valueTyped.length > 1) {
        const orList = (items: readonly string[]): string =>
          items.length < 3 ? items.join(" or ") : `${items.slice(0, -1).join(", ")}, or ${items.at(-1)}`;
        const sorts = [...new Set(valueTyped.map(notationTypeLabel))];
        const valued = leftValueSorts.size ? left : right;
        throw new SurfaceError(line,
          `cannot resolve notation ${token} between ${formatTerm(left)} and ${formatTerm(right)}: ` +
          `${formatTerm(valued)} could be ${orList(sorts.map(sort => `the ${sort} one`))}; annotate it, as in ` +
          orList(sorts.map(sort => `(${formatTerm(valued)}:${annotationLabel(sort)})`)));
      }
      // A lone declaration is taken unless an operand's known sort
      // contradicts it: with only the natural ≤ in scope, a ≤ b between
      // reals is an error naming the missing order, never the natural one.
      const contradicts = (item: SurfaceNotationRecord): boolean => {
        const [leftType, rightType] = notationOperandTypes(item);
        const against = (types: ReadonlySet<string>, term: Term, type: string | undefined): boolean =>
          type !== undefined && types.size > 0 && !types.has(type) && naturalValue(term) === undefined &&
          typedNumeral(kernel, scope, line, term, type) === undefined && !termHasType(kernel, term, type, scope);
        return against(informativeLeft, left, leftType) || against(informativeRight, right, rightType);
      };
      if (candidates.length === 1 && exactTyped.length === 0 && coercible.length === 0 && contradicts(candidates[0]!)) {
        const symbol = (sort: string): string => ({ R: "ℝ", Q: "ℚ", Z: "ℤ", N: "ℕ", C: "ℂ" } as Record<string, string>)[annotationLabel(sort)] ?? sort;
        const sorts = [...new Set([...informativeLeft, ...informativeRight])].map(symbol).join(" and ");
        throw new SurfaceError(line, `no notation for ${token} on ${sorts} is in scope here; the only ${token} in scope is ` +
          `the one on ${symbol(notationTypeLabel(candidates[0]!))}; import the module that declares ${token} for ${sorts}`);
      }
      const notation = candidates.length === 1 ? candidates[0]
        : exactTyped.length === 1 ? exactTyped[0]
        : valueTyped.length === 1 ? valueTyped[0]
        : exactTyped.length === 0 && coercible.length === 1 ? coercible[0]
        : exactTyped.length === 0 && compatibleTyped.length === 1 ? compatibleTyped[0]
        : exactTyped.length === 0 && sidedTyped.length === 1 ? sidedTyped[0]
        : refinedTyped.length === 1 ? refinedTyped[0]
        : compatibleTyped.length === 0 && fallback.length === 1 ? fallback[0]
        : compatibleTyped.length === 0 && fallback.length === 0 && natDefault.length === 1 &&
            naturallyPlaced(kernel, scope, left, right, notationOperandTypes(natDefault[0]!)[0]!) ? natDefault[0]
        : undefined;
      if (!notation && compatibleTyped.length === 0 && fallback.length === 0 && natDefault.length === 1) {
        // Neither operand is placed in a sort the token orders: no syntax,
        // fact, result sort, or typing rule says which order is meant, and
        // the natural one is not guessed.
        const sorts = [...new Set(candidates.map(notationOperandTypes)
          .flatMap(([leftType, rightType]) => leftType && leftType === rightType ? [leftType] : []))];
        const orList = (items: readonly string[]): string =>
          items.length < 3 ? items.join(" or ") : `${items.slice(0, -1).join(", ")}, or ${items.at(-1)}`;
        const operand = left.tag === "app" && naturalValue(left) === undefined ? left : right;
        throw new SurfaceError(line,
          `cannot read ${formatTerm(left)} ${token} ${formatTerm(right)}: ${formatTerm(left)} and ${formatTerm(right)} ` +
          `are placed in no ordered sort, so the ${token} of ${orList(sorts.map(sort => sort.split(".").at(-1)!))} is not chosen; ` +
          `annotate an operand, as in ${orList(sorts.map(sort => `(${formatTerm(operand)}:${annotationLabel(sort)})`))}, ` +
          "or place it by a fact, a result sort, or a typing rule");
      }
      if (!notation) {
        const display = (types: ReadonlySet<string>): string =>
          [...types].map(item => item.split(".").at(-1)!).join("|") || "?";
        throw new SurfaceError(line,
          `cannot resolve notation ${token} for operand types ${display(leftTypes)}, ${display(rightTypes)}; candidates are ${candidates.map(notationTypeLabel).join("; ")}`);
      }
      const [leftType, rightType] = notationOperandTypes(notation);
      const typedLeft = leftType ? typedNumeral(kernel, scope, line, left, leftType) ?? coerced(left, leftTypes, leftType) ??
        requiredTypedNumeral(kernel, scope, line, left, leftType) ?? left : left;
      const typedRight = rightType ? typedNumeral(kernel, scope, line, right, rightType) ?? coerced(right, rightTypes, rightType) ??
        requiredTypedNumeral(kernel, scope, line, right, rightType) ?? right : right;
      return pred(notation.target, ...(notation.leadingArguments ?? []),
        ...(notation.reversed ? [typedRight, typedLeft] : [typedLeft, typedRight]));
    }
  }
  const equality = findTopLevel(source, "=");
  if (equality >= 0) {
    const left = parseTerm(source.slice(0, equality), kernel, variables, line, scope);
    // A quotient of naturals beside a term of another sort is read in that
    // sort, as on paper: x = 1 / n with x real is x = 1 / (n:R), not the
    // natural quotient rounded and then cast.
    const right = rereadQuotient(kernel, scope, parseTerm(source.slice(equality + 1), kernel, variables, line, scope), left,
      sort => parseTerm(source.slice(equality + 1), kernel, variables, line, scope, sort));
    rejectAnnotationAgainstOperand(kernel, scope, line, left, right, "=");
    let operands = harmonizeTypedNumerals(kernel, scope, line, ...naturalizeRingNumerals(kernel, scope, left, right));
    operands = [
      harmonizeProductPairNumerals(kernel, scope, line, operands[0], operands[1]),
      harmonizeProductPairNumerals(kernel, scope, line, operands[1], operands[0]),
    ];
    operands = harmonizeCoercedEquation(kernel, scope, line, operands[0], operands[1]);
    operands = harmonizeStructureNumerals(kernel, scope, line, operands[0], operands[1]);
    return eq(operands[0], operands[1]);
  }
  const inequality = findTopLevel(source, "≠");
  if (inequality >= 0) {
    const left = parseTerm(source.slice(0, inequality), kernel, variables, line, scope);
    const right = parseTerm(source.slice(inequality + 1), kernel, variables, line, scope);
    rejectAnnotationAgainstOperand(kernel, scope, line, left, right, "≠");
    const typed = harmonizeTypedNumerals(kernel, scope, line, ...naturalizeRingNumerals(kernel, scope, left, right));
    const operands = harmonizeStructureNumerals(kernel, scope, line, typed[0], typed[1]);
    return not(eq(operands[0], operands[1]));
  }
  // Mathematical prose often leaves a space before an application, as in
  // `Finite (ω)`. Whitespace must not degrade that into "malformed formula".
  const application = applicationSyntax(source);
  const predicate = application ? [source, application.name, application.implicit, application.args] : null;
  const predicateName = predicate ? resolveOptional(surfaceSymbol(predicate[1]!), scope, candidate => {
    if (!kernel.predicates.has(candidate)) return false;
    const signature = surfaceEnvironments.get(kernel)?.signatures.get(candidate);
    const supplied = splitArguments(predicate[3]!).length;
    const dropped = scope.sectionDefinitions?.get(candidate)?.length ?? 0;
    return !signature || supplied === signature.parameters.length ||
      supplied === signature.parameters.filter(item => !item.implicit).length ||
      (dropped > 0 && supplied + dropped === signature.parameters.length);
  }) : undefined;
  // Ordinary declarations take precedence. Shorthand is available only for
  // the exact established predicate, never a matching basename; an argument
  // that names an active ring scope, as `CommRing(R)` under
  // `notation ring R := …`, is the shorthand even where a bundled predicate
  // of the same name and arity is in scope.
  const namesRingScope = (text: string): boolean => Boolean(scope.rings?.length) && (text.trim() ? splitTopLevel(text, ",") : [])
    .some(item => (scope.ringAliases ?? scope.rings)!.some(ring => ring.name === item.trim()));
  if (predicate && (!predicateName || namesRingScope(predicate[3]!)) && !predicate[2] && scope.rings?.length) {
    const supplied = predicate[3]!.trim() ? splitTopLevel(predicate[3]!, ",") : [];
    const record = scopedNotationFor(kernel, scope, line, "predicate", predicate[1]!, supplied.length);
    if (record) {
      const target = resolveOptional(predicate[1]!, scope, name => kernel.predicates.get(name) === record.expansion!.length);
      if (!target || target === record.target) {
        return pred(record.target, ...expandScopedArguments(record, supplied,
          index => parseTerm(supplied[index]!, kernel, variables, line, scope), scope, line, predicate[1]!));
      }
      if (namesRingScope(predicate[3]!)) {
        throw new SurfaceError(line, `unknown predicate ${predicate[1]}; the scoped form expands to ${record.target}, which is shadowed or unavailable`);
      }
    }
  }
  if (predicate && QUALIFIED_IDENTIFIER.test(predicate[1]!) && predicateName) {
    // A bundled predicate of the same name as a scoped shorthand, applied to
    // the carrier variable of an active scope, is the shorthand misspelled:
    // `Ideal(A, M)` under `notation ring R := (A, …)` wants `Ideal(R, M)`.
    if (scope.rings?.length) {
      const supplied = predicate[3]!.trim() ? splitTopLevel(predicate[3]!, ",") : [];
      const record = scopedNotationFor(kernel, scope, line, "predicate", predicate[1]!, supplied.length);
      record?.parameters!.forEach((parameter, i) => {
        if (!record.expansion!.some(argument => argument.parameter === parameter && argument.piece && argument.piece !== "carrier")) return;
        const name = supplied[i]!.trim();
        const carrierOf = (scope.ringAliases ?? scope.rings)!.find(ring => ring.carrier.tag === "var" && ring.carrier.name === name);
        if (carrierOf) throw new SurfaceError(line, `${predicate[1]} argument ${i + 1} requires a scoped ring name; ${name} is not an active ring notation`);
      });
    }
    const argumentAnnotations: (string | undefined)[] = [];
    const args = splitArguments(predicate[3]!).map((item, position) => {
      // A lambda where the predicate wants a function into a typed carrier,
      // ConvergesTo((n ∈ ℕ ↦ (1 + 1 / n) ^ n), L), reads its body there.
      // and a lambda written without a domain, (n ↦ e), takes the domain the
      // predicate requires.
      const lambda = /^\s*(?:\(\s*[\p{L}_][\p{L}\p{M}\p{N}_']*\s*∈|\(?\s*(?:λ|fun)\s)/u.test(item);
      const codomain = lambda ? argumentCodomain(kernel, predicateName, position) : undefined;
      const domain = lambda ? argumentDomain(kernel, predicateName, position) : undefined;
      // A closed numeral expression at a parameter declared in a number
      // sort is read in that sort: the limit 0 of ConvergesTo(u, 0) is the
      // real 0, since ConvergesTo declares (L : Real).
      const parameterSort = /^[\s\d+*\/()-]+$/u.test(item) && /\d/u.test(item)
        ? surfaceEnvironments.get(kernel)?.signatures.get(predicateName)?.parameters.filter(parameter => !parameter.implicit)[position]?.type
        : undefined;
      const sorted = parameterSort && ["Real", "Rational", "Integer", "Complex"].includes(shortName(parameterSort)) ? parameterSort : undefined;
      const parsed = parseTerm(item, kernel, variables, line, codomain || domain
        ? { ...scope, ...(codomain ? { lambdaCodomain: codomain } : {}), ...(domain ? { lambdaDomain: domain } : {}) } : scope, sorted);
      const argument = sorted && naturalValue(parsed) !== undefined
        ? typedNumeral(kernel, scope, line, parsed, sorted) ?? parsed : parsed;
      argumentAnnotations.push(surfaceState.wholeTermAnnotation);
      return argument;
    });
    const overrides: ImplicitOverride[] = predicate[2]?.trim()
      ? splitTopLevel(predicate[2]!, ",").map(item => {
          const assignment = findTopLevel(item, ":=");
          if (assignment < 0) return { value: parseTerm(item, kernel, variables, line, scope) };
          const name = item.slice(0, assignment).trim();
          if (!SIMPLE_IDENTIFIER.test(name)) throw new SurfaceError(line, `malformed implicit argument name ${name}`);
          return { name, value: parseTerm(item.slice(assignment + 2), kernel, variables, line, scope) };
        }) : [];
    const elaborated = elaborateApplicationArguments(kernel, predicateName, args, overrides, variables, scope, line);
    if (elaborated.length === args.length) rejectAnnotatedArguments(kernel, scope, line, predicateName, elaborated, argumentAnnotations);
    return pred(predicateName, ...elaborated);
  }
  if (predicate && QUALIFIED_IDENTIFIER.test(predicate[1]!)) {
    throw new SurfaceError(line,
      `unknown predicate ${predicate[1]}; it may be unavailable in the current imports`);
  }
  // A relation written at the top level with no notation for it in scope,
  // n < m before the order is imported: say which, and where it is declared.
  const relations = ["≤", "≥", "<", ">", "⊂", "∣", "≡"];
  const visible = new Set(visibleInfixNotationGroups(kernel, scope, line, "predicate").keys());
  const missing = relations.find(token => !visible.has(token) && findTopLevel(source, token) >= 0);
  if (missing) {
    const loaded = [...new Set((surfaceEnvironments.get(kernel)?.notations ?? [])
      .filter(item => item.token === missing && item.module !== undefined).map(item => item.module!))];
    const known: Record<string, string> = {
      "<": "Grace.Core.Nat.Order (ℕ), Grace.Cumulus.Int.Order (ℤ), Grace.Cumulus.Rat.Order (ℚ), Grace.Cumulus.Real.Core (ℝ)",
      "≤": "Grace.Core.Nat.Order (ℕ), Grace.Cumulus.Int.Order (ℤ), Grace.Cumulus.Rat.Order (ℚ), Grace.Cumulus.Real.Core (ℝ)",
      "∣": "Grace.Cumulus.NumberTheory.Divisibility",
    };
    throw new SurfaceError(line, `no notation for ${missing} is in scope here; ` +
      (loaded.length ? `it is declared in ${loaded.slice(0, 4).join(", ")}; import the one you mean`
        : known[missing] ? `import the module that declares it, such as ${known[missing]}` : "import the module that declares it"));
  }
  throw new SurfaceError(line, "malformed formula");
}

export function stripOuterParentheses(text: string): string {
  let result = text;
  while (result.startsWith("(") && result.endsWith(")")) {
    let depth = 0;
    let enclosesAll = true;
    for (let index = 0; index < result.length; index += 1) {
      if (result[index] === "(") depth += 1;
      else if (result[index] === ")") depth -= 1;
      if (depth === 0 && index < result.length - 1) { enclosesAll = false; break; }
    }
    if (!enclosesAll) break;
    result = result.slice(1, -1).trim();
  }
  return result;
}

/** Whether the text is one parenthesized group: its first "(" closes at its last character. */
/**
 * A rule list entry that is a parenthesised application, `(thm with
 * facts)` or `(thm at terms)`, read as the local fact it proves, so that
 * `simp [(thm with h)]` and `rw (thm with h)` need no named `have` first.
 * A name with named arguments, `thm{x := t}`, is an application too.
 * Undefined for a plain name.
 */
export function applicationRule(
  kernel: Kernel, text: string, current: TacticGoal, variables: ReadonlySet<string>, line: number, scope: SurfaceScope,
  target?: Formula,
): LocalProof | undefined {
  if (!outerParenthesized(text.trim()) && !/^[^\s(){}[\]]+\{.*\}$/su.test(text.trim())) return undefined;
  // The goal or fact the rule rewrites fixes the parameters the facts
  // leave open, as it does for `rw thm with facts`.
  const proof = parseProofExpression(kernel, text, current, variables, line, scope,
    target ? { rewriteTarget: { formula: target, reverse: false } } : {});
  return { formula: kernel.checkProof(proof, current.assumptions), proof };
}

export function outerParenthesized(text: string): boolean {
  if (!text.startsWith("(") || !text.endsWith(")")) return false;
  let depth = 0;
  for (let index = 0; index < text.length; index++) {
    const character = text[index]!;
    if ("([{⟨".includes(character)) depth += 1;
    else if (")]}⟩".includes(character)) {
      depth -= 1;
      if (depth === 0) return index === text.length - 1;
      if (depth < 0) return false;
    }
  }
  return false;
}

/** Whether every bracket in the text is closed at depth zero or above. */
export function balanced(text: string): boolean {
  let depth = 0;
  for (const character of text) {
    if ("([{⟨".includes(character)) depth += 1;
    else if (")]}⟩".includes(character)) { depth -= 1; if (depth < 0) return false; }
  }
  return depth === 0;
}

/** Position of a standalone word outside brackets, or -1. */
/** Whether a text reads as a proposition: a connective, a relation, or a quantifier at its top level. */
export function formulaLike(text: string): boolean {
  if (/^[¬∀∃]/u.test(text) || /^(?:not|forall|exists)\s/u.test(text)) return true;
  return ["=", "≠", "∈", "∉", "⊆", "∧", "∨", "↔", "→", "<", "≤", ">", "≥"].some(operator => findTopLevel(text, operator) >= 0);
}

export function findTopLevelWord(text: string, word: string): number {
  let depth = 0;
  for (let index = 0; index < text.length; index++) {
    const character = text[index]!;
    if ("([{⟨".includes(character)) depth += 1;
    else if (")]}⟩".includes(character)) depth -= 1;
    else if (depth === 0 && text.startsWith(word, index) &&
      (index === 0 || /\s/.test(text[index - 1]!)) && /^\s*$/.test(text[index + word.length] ?? "")) return index;
  }
  return -1;
}

/** The last top-level occurrence of a word, outside every bracket. */
export function lastTopLevelWord(text: string, word: string): number {
  let depth = 0, found = -1;
  for (let index = 0; index < text.length; index++) {
    const character = text[index]!;
    if ("([{⟨".includes(character)) depth += 1;
    else if (")]}⟩".includes(character)) depth -= 1;
    else if (depth === 0 && text.startsWith(word, index) &&
      (index === 0 || /\s/.test(text[index - 1]!)) && /^\s*$/.test(text[index + word.length] ?? "")) found = index;
  }
  return found;
}

/**
 * Position of the first quantifier outside every bracket, `∀`, `∃`, or the
 * words `forall` and `exists` standing alone, or -1. Everything after it is
 * the quantifier's body.
 */
export function findTopLevelQuantifier(text: string): number {
  let depth = 0;
  for (let index = 0; index < text.length; index += 1) {
    const character = text[index]!;
    if ("([{⟨".includes(character)) depth += 1;
    else if (")]}⟩".includes(character)) depth -= 1;
    else if (depth === 0) {
      if (character === "∀" || character === "∃") return index;
      if ((character === "f" || character === "e") && (index === 0 || /[\s¬]/u.test(text[index - 1]!))) {
        const word = text.startsWith("forall", index) ? 6 : text.startsWith("exists", index) ? 6 : 0;
        if (word && /^[\s(]/u.test(text[index + word] ?? "")) return index;
      }
    }
  }
  return -1;
}

export function findTopLevel(text: string, operator: string): number {
  let depth = 0;
  for (let index = 0; index <= text.length - operator.length; index += 1) {
    // The `<` in a big-operator header, as in `∑ k < n, uₖ`, bounds the
    // index and is not a comparison of the formula.
    const binderHeader = /^[∑∏⋃⋂]\s*[\p{L}_][\p{L}\p{M}\p{N}_']*\s*(?:<|≤)/u.exec(text.slice(index));
    if (binderHeader) { index += binderHeader[0].length - 1; continue; }
    if (text[index] === "(" || text[index] === "{" || text[index] === "[" || text[index] === "⟨") depth += 1;
    else if (text[index] === ")" || text[index] === "}" || text[index] === "]" || text[index] === "⟩") depth -= 1;
    if (depth === 0 && text.startsWith(operator, index) && !(operator === "=" && text[index - 1] === ":")) return index;
  }
  return -1;
}

export function parsePattern(
  text: string, kernel: Kernel, scope: SurfaceScope, line: number, parameters: ReadonlySet<string> = new Set(),
): Pattern {
  const trimmed = text.trim();
  // A parameter of the header is a variable, whatever constructor shares
  // its name.
  if (parameters.has(trimmed)) return bind(trimmed);
  const consIndex = findTopLevel(trimmed, "::");
  if (consIndex >= 0) {
    const cons = resolveExisting("Grace.Core.Data.List.cons", scope,
      candidate => kernel.functions.get(candidate) === 2, line, "List.cons constructor");
    return ctor(cons, parsePattern(trimmed.slice(0, consIndex), kernel, scope, line, parameters),
      parsePattern(trimmed.slice(consIndex + 2), kernel, scope, line, parameters));
  }
  if (trimmed.startsWith("[") && trimmed.endsWith("]")) {
    const nil = resolveExisting("Grace.Core.Data.List.nil", scope,
      candidate => kernel.functions.get(candidate) === 0, line, "List.nil constructor");
    const cons = resolveExisting("Grace.Core.Data.List.cons", scope,
      candidate => kernel.functions.get(candidate) === 2, line, "List.cons constructor");
    const body = trimmed.slice(1, -1).trim();
    return (body ? splitTopLevel(body, ",") : []).reduceRight<Pattern>(
      (tail, head) => ctor(cons, parsePattern(head, kernel, scope, line, parameters), tail), ctor(nil));
  }
  if (trimmed === "zero" || trimmed === "0") return ctor("zero");
  // `n + 2` is the pattern succ(succ(n)) written as arithmetic.
  const offsetPattern = /^(.+?)\s*\+\s*(\d+)$/u.exec(trimmed);
  if (offsetPattern && !/[()]/u.test(offsetPattern[1]!)) {
    let pattern = parsePattern(offsetPattern[1]!, kernel, scope, line, parameters);
    for (let step = 0; step < Number(offsetPattern[2]); step += 1) pattern = ctor("succ", pattern);
    return pattern;
  }
  const application = /^([^\s(]+)\((.*)\)$/u.exec(trimmed);
  if (application) {
    const name = resolveOptional(surfaceSymbol(application[1]!), scope, candidate =>
      [...kernel.datatypes.values()].some(data => data.constructors.some(item => item.name === candidate)));
    if (!name) throw new SurfaceError(line, `unknown constructor ${application[1]}`);
    const arguments_ = application[2]!.trim() ? splitTopLevel(application[2]!, ",") : [];
    const arity = [...kernel.datatypes.values()].flatMap(data => data.constructors).find(item => item.name === name)!.arity;
    if (arguments_.length !== arity) throw new SurfaceError(line, `constructor ${application[1]} expects ${arity} fields`);
    return ctor(name, ...arguments_.map(item => parsePattern(item, kernel, scope, line, parameters)));
  }
  const nullary = resolveOptional(surfaceSymbol(trimmed), scope, candidate =>
    [...kernel.datatypes.values()].some(data => data.constructors.some(item => item.name === candidate && item.arity === 0)));
  if (nullary) return ctor(nullary);
  if (!SIMPLE_IDENTIFIER.test(trimmed)) throw new SurfaceError(line, `malformed pattern ${trimmed}`);
  return bind(trimmed);
}

export function collectPatternBindings(pattern: Pattern, result: Set<string>): void {
  if (pattern.tag === "bind") result.add(pattern.name);
  else pattern.args.forEach(item => collectPatternBindings(item, result));
}

export interface Token {
  readonly text: string;
  readonly offset: number;
  /** Original identifier before a possible Unicode-subscript expansion. */
  readonly subscriptOriginal?: string;
}

export interface ImplicitOverride { readonly name?: string; readonly value: Term }

export function substituteTerms(term: Term, substitution: ReadonlyMap<string, Term>): Term {
  let result = term;
  for (const [name, value] of substitution) result = substituteTerm(result, name, value);
  return result;
}

const CHAIN_COMPARISONS = ["≤", "≥", "<", ">"];

/**
 * The two links of a chained comparison `a ≤ v < b`: exactly two order
 * comparisons at the top level, and no binder, comma, or other relation
 * there that could own one of them, as ∑ k ≤ n does.
 */
export function comparisonChain(source: string): readonly [string, string] | undefined {
  const found: { readonly index: number; readonly length: number }[] = [];
  let depth = 0;
  for (let index = 0; index < source.length; index += 1) {
    const character = source[index]!;
    if ("([{⟨".includes(character)) { depth += 1; continue; }
    if (")]}⟩".includes(character)) { depth -= 1; continue; }
    if (depth !== 0) continue;
    if (",∑∏∀∃⋃⋂∫↦=≠∈∉⊆:|".includes(character)) return undefined;
    if (!CHAIN_COMPARISONS.includes(character)) continue;
    // Not a piece of a longer operator such as <;> or ->.
    const next = source[index + 1] ?? " ";
    const previous = source[index - 1] ?? " ";
    if (/[;=>\-]/u.test(next) || /[-<]/u.test(previous)) return undefined;
    found.push({ index, length: 1 });
  }
  if (found.length !== 2) return undefined;
  const [first, second] = found as [{ index: number; length: number }, { index: number; length: number }];
  const middle = source.slice(first.index + first.length, second.index).trim();
  if (!middle) return undefined;
  return [source.slice(0, second.index).trim(), `${middle} ${source.slice(second.index).trim()}`];
}

/**
 * The arguments of an application, split at its top-level commas. The comma
 * of λ x, e splits too, but a piece that is only the head λ x (or λ x ∈ A)
 * is never a whole argument, so it is joined with the body after it:
 * ConvergesTo(λ n, 1 / n, 0) has two arguments.
 */
function splitArguments(text: string): string[] {
  const pieces = text.trim() === "" ? [] : splitTopLevel(text, ",");
  for (let index = 0; index < pieces.length - 1; index += 1) {
    if (/^\s*λ\s+[\p{L}_][\p{L}\p{M}\p{N}_']*\s*(?:∈[^]*)?$/u.test(pieces[index]!)) pieces.splice(index, 2, `${pieces[index]},${pieces[index + 1]}`);
  }
  return pieces;
}
