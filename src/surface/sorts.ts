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
import type { SurfaceNotationRecord, SurfaceScope, SurfaceSignature } from "./types.ts";
import { bareRingNumerals, kernelAnnotations, listLiteralCarriers, notationResultTypes, surfaceEnvironments } from "./state.ts";
import type { Binder } from "./syntax.ts";
import { registrationTables } from "./registrations.ts";
import { shortName } from "./theorems.ts";
import { reachableImports, resolveOptional, scopeVisibility, scopeVisibilityKey, surfaceVisibilityCache, visibleInfixNotationGroups } from "./resolution.ts";
import { CARRIER_ARGUMENT_SYMBOLS, binderAssumptions, boundedCarrierType, expandedLocalFormulas, scopedBinders, structureCarrier } from "./binders.ts";
import { substituteTerms } from "./formula-parser.ts";
import type { ImplicitOverride } from "./formula-parser.ts";
import { ANNOTATION_SORTS, annotationLabel, annotationSorts, placedRing, selectRing } from "./hypothesis-notation.ts";
import { parseTerm } from "./term-parser.ts";

export function termTypeDescriptor(kernel: Kernel, term: Term, scope: SurfaceScope): Binder | undefined {
  if (naturalValue(term) !== undefined) return { name: "_", type: "Nat" };
  if (term.tag === "var") return scope.binderTypes?.get(term.name);
  const signature = surfaceEnvironments.get(kernel)?.signatures.get(term.fn);
  if (!signature?.resultType) {
    // A constructor with a field of its own type, x :: xs, has the type of
    // that field: a cons of a List(A) is a List(A).
    for (const data of kernel.datatypes.values()) {
      const constructor = data.constructors.find(item => item.name === term.fn);
      if (constructor) {
        const field = constructor.recursiveFields[0];
        return field === undefined || !term.args[field] ? undefined : termTypeDescriptor(kernel, term.args[field]!, scope);
      }
    }
    // The projection of a field of its own type, List.cons.tail(xs), has the
    // type of the value projected: the tail of a List(A) is a List(A).
    if (term.args.length === 1) {
      for (const data of surfaceEnvironments.get(kernel)?.datatypes.values() ?? []) {
        for (const constructor of data.constructors) {
          if (constructor.fields.some(field => field.type === "self" && `${constructor.name}.${field.name}` === term.fn)) {
            return termTypeDescriptor(kernel, term.args[0]!, scope);
          }
        }
      }
    }
    return undefined;
  }
  const listCarrier = listLiteralCarriers.get(term);
  if (listCarrier) return { name: "_", type: signature.resultType, typeArguments: [listCarrier] };
  const substitution = new Map(signature.parameters.map((parameter, index) => [parameter.name, term.args[index]!]));
  return {
    name: "_", type: signature.resultType,
    typeArguments: signature.resultTypeArguments?.map(argument => substituteTerms(argument, substitution)),
  };
}

/** Recover notation hints structurally after substitution/checkpoint replay.
 * AST identity is not stable across interning eviction. These are elaboration
 * hints only; all refinement certificates remain kernel checked. */
export function notationTypesForTerm(kernel: Kernel, term: Term, scope: SurfaceScope): readonly string[] {
  if (term.tag !== "app") return [];
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return [];
  const cache = surfaceVisibilityCache(kernel, environment);
  const key = scopeVisibilityKey(scope);
  let index = cache.resultTypes.get(key);
  if (!index) {
    const reachable = reachableImports(cache, environment, scope);
    const fresh = new Map<string, SurfaceNotationRecord[]>();
    for (const item of environment.notations) {
      if (item.kind !== "function" || item.fixity === "sequence" ||
          !(item.fixity === "coercion" ? item.resultType : item.operandType) ||
          (item.module !== undefined && item.module !== scope.moduleName && !reachable.has(item.module))) continue;
      const entries = fresh.get(item.target) ?? [];
      entries.push(item);
      fresh.set(item.target, entries);
    }
    index = fresh;
    cache.resultTypes.set(key, index);
  }
  // A coercion's result has the sort it produces, realNat(n) : Real; a
  // postfix form has one operand, two when its token carries an index.
  return (index.get(term.fn) ?? []).filter(item => {
    const leading = item.leadingArguments ?? [];
    const arity = item.fixity === "numeral" ? 0 : item.fixity === "prefix" || item.fixity === "coercion" ? 1
      : item.fixity === "postfix" ? (item.token.includes("_") ? 2 : 1) : 2;
    return term.args.length === leading.length + arity &&
      leading.every((argument, i) => termEquals(argument, term.args[i]!));
  }).map(item => item.fixity === "coercion" ? item.resultType! : item.operandType!);
}

export function termTypeNames(kernel: Kernel, term: Term, scope: SurfaceScope, annotations = true): ReadonlySet<string> {
  const result = new Set<string>();
  const descriptor = termTypeDescriptor(kernel, term, scope);
  if (descriptor) result.add(descriptor.type);
  const notationType = notationResultTypes.get(term);
  if (notationType) result.add(notationType);
  const annotated = annotations ? kernelAnnotations.get(kernel)?.get(termCanonical(term)) : undefined;
  if (annotated) result.add(annotated);
  for (const type of notationTypesForTerm(kernel, term, scope)) result.add(type);
  // The value f(x) of a function `f : A → B` in scope has the sort of B, so
  // that `(f : ℝ → ℝ)` makes f(B) a real for the notation around it, and
  // so does the value of a graph defined with that codomain.
  const application = term.tag === "app" && term.args.length === 2 && shortName(term.fn) === "apply" ? term.args[0]! : undefined;
  if (application?.tag === "app") {
    const graphSort = surfaceEnvironments.get(kernel)?.signatures.get(application.fn)?.valueSort;
    if (graphSort) result.add(graphSort);
  }
  for (const formula of scope.localFormulas?.() ?? []) {
    if (formula.tag === "pred" && formula.args.length === 1 && termEquals(formula.args[0]!, term)) {
      result.add(formula.pred);
    }
    // Membership places a variable as its binder does: under x ∈ ℝ the
    // variable x is a Real, as it is under ∀ x ∈ ℝ.
    if (term.tag === "var" && formula.tag === "pred" && formula.pred === "in" && formula.args.length === 2 &&
        termEquals(formula.args[0]!, term)) {
      const sort = carrierSortName(kernel, scope, formula.args[1]!);
      if (sort) result.add(sort);
      // A member of a set of reals is a real: x ∈ S with S ∈ 𝒫(ℝ) or S ⊆ ℝ
      // in scope, as (S ∈ 𝒫(ℝ)) binds it.
      else {
        const set = formula.args[1]!;
        for (const bound of [...(scope.localFormulas?.() ?? []), ...binderAssumptions([...(scope.binderTypes?.values() ?? [])])]) {
          if (bound.tag !== "pred" || bound.args.length !== 2 || !termEquals(bound.args[0]!, set)) continue;
          const carrier = bound.pred === "in" && bound.args[1]!.tag === "app" && shortName(bound.args[1]!.fn) === "powerset" &&
              bound.args[1]!.args.length === 1 ? bound.args[1]!.args[0]!
            : shortName(bound.pred) === "Subset" ? bound.args[1]! : undefined;
          const placed = carrier && carrierSortName(kernel, scope, carrier);
          if (placed) result.add(placed);
        }
      }
    }
    if (application && formula.tag === "pred" && formula.args.length === 3 && shortName(formula.pred) === "FunctionBetween" &&
        termEquals(formula.args[0]!, application)) {
      const codomain = carrierSortName(kernel, scope, formula.args[2]!);
      if (codomain) result.add(codomain);
    }
  }
  // A registered consequence places the value too: under
  // `register facts ContinuousWithin(f, T) gives f : T → ℝ`, a hypothesis
  // ContinuousWithin(f, S) makes f(x) a real.
  if (application && !result.size && registrationTables(kernel, scope).facts.size) {
    for (const formula of expandedLocalFormulas(kernel, scope)) {
      if (formula.tag !== "pred" || formula.args.length !== 3 || shortName(formula.pred) !== "FunctionBetween" ||
          !termEquals(formula.args[0]!, application)) continue;
      const codomain = carrierSortName(kernel, scope, formula.args[2]!);
      if (codomain) result.add(codomain);
    }
  }
  return result;
}

/**
 * A variable that a membership fact in scope places in one number sort,
 * x ∈ ℝ, while its binder, an annotation, a sort fact, or another membership
 * fact places it in a different one is an error naming both sources: the
 * notation around it never silently chooses between them.
 */
export function rejectConflictingMembership(kernel: Kernel, scope: SurfaceScope, line: number, term: Term): void {
  if (term.tag !== "var") return;
  const facts = scope.localFormulas?.() ?? [];
  const memberships = membershipPlacements(kernel, scope, term, facts);
  const placed = memberships[0];
  if (!placed) return;
  const disagreeing = memberships.find(item => item.sort !== placed.sort);
  if (disagreeing) throw membershipConflict(line, term, placed, disagreeing);
  const binder = scope.binderTypes?.get(term.name)?.type;
  const annotated = kernelAnnotations.get(kernel)?.get(termCanonical(term));
  const others: { readonly sort: string | undefined; readonly source: string }[] = [
    { sort: numberSortName(binder), source: `its binder (${term.name} : ${binder && shortName(binder)})` },
    { sort: numberSortName(annotated), source: `the annotation (${term.name}:${annotated && annotationLabel(annotated)})` },
    ...facts.flatMap(fact => fact.tag === "pred" && fact.args.length === 1 && termEquals(fact.args[0]!, term)
      ? [{ sort: numberSortName(fact.pred), source: `the fact ${formatFormula(fact)}` }] : []),
  ];
  const other = others.find(item => item.sort !== undefined && item.sort !== placed.sort);
  if (other) throw membershipConflict(line, term, placed, { sort: other.sort!, source: other.source });
}

export type Placement = { readonly sort: string; readonly source: string };

/** The short name of a number sort an annotation can name, Real for Grace.Cumulus.Real.Real. */
export function numberSortName(sort: string | undefined): string | undefined {
  const short = sort === undefined ? undefined : shortName(sort);
  return short !== undefined && ANNOTATION_SORTS.has(short) ? short : undefined;
}

/** The number sorts the membership facts in scope place a variable in, each with its fact. */
export function membershipPlacements(
  kernel: Kernel, scope: SurfaceScope, term: Term, facts: readonly Formula[] = scope.localFormulas?.() ?? [],
): Placement[] {
  const result: Placement[] = [];
  if (term.tag !== "var") return result;
  for (const fact of facts) {
    if (fact.tag !== "pred" || fact.pred !== "in" || fact.args.length !== 2 || !termEquals(fact.args[0]!, term)) continue;
    const sort = numberSortName(carrierSortName(kernel, scope, fact.args[1]!));
    if (sort !== undefined) result.push({ sort, source: `the fact ${formatFormula(fact)}` });
  }
  return result;
}

export function membershipConflict(line: number, term: Term, first: Placement, second: Placement): SurfaceError {
  return new SurfaceError(line,
    `${formatTerm(term)} is placed in ${first.sort} by ${first.source} and in ${second.sort} by ${second.source}; ` +
    "a variable is placed in one number sort");
}

/** The unary sort of a carrier set, `Real` for ℝ and `Nat` for ℕ, as the predicate the notation declarations name. */
export function carrierSortName(kernel: Kernel, scope: SurfaceScope, carrier: Term): string | undefined {
  const bounded = boundedCarrierType(kernel, carrier);
  if (bounded) return bounded;
  if (carrier.tag !== "app" || carrier.args.length !== 0) return undefined;
  const sort = ({ reals: "Real", rationals: "Rational", integers: "Integer" } as Readonly<Record<string, string>>)[shortName(carrier.fn)];
  return sort ? resolveOptional(sort, scope, candidate => kernel.predicates.get(candidate) === 1) : undefined;
}

/**
 * The sort a bound written in a definition header names, `Nat` for the
 * `ℕ` of `(m ∈ ℕ)` and `Real` for the `: ℝ` of a graph's codomain, read
 * with the definition's own binders in scope; a bound that is no carrier
 * of a sort, `(x ∈ A)`, names none.
 */
export function boundSortName(
  kernel: Kernel, scope: SurfaceScope, binders: readonly Binder[], bound: string, line: number,
): string | undefined {
  let carrier: Term;
  try {
    carrier = parseTerm(bound, kernel, new Set(binders.map(item => item.name)), line, scopedBinders(scope, binders));
  } catch (error) {
    if (error instanceof SurfaceError) return undefined;
    throw error;
  }
  return carrierSortName(kernel, scope, carrier);
}

/** Decide an overloaded-notation operand type using both syntax and checked refinements. */
export function termHasType(kernel: Kernel, term: Term, type: string, scope: SurfaceScope): boolean {
  if (termTypeNames(kernel, term, scope).has(type)) return true;
  // During recursive-body parsing the signature exists, but the function is
  // not admitted yet. Use its syntax-level type hint; refinement proof search
  // cannot query the kernel about any term containing that pending function.
  if (scope.pendingFunction && containsFunction(term, scope.pendingFunction)) return false;
  return Boolean(proveRefinement(kernel, term, type, [], scope.localFormulas?.() ?? [], [], scopeVisibility(kernel, scope)));
}

export function typedNumeral(
  kernel: Kernel, scope: SurfaceScope, line: number, term: Term, type: string,
): Term | undefined {
  const value = naturalValue(term)?.toString();
  if (value === undefined) return undefined;
  const groups = visibleInfixNotationGroups(kernel, scope, line, "function", "numeral");
  const selected = (groups.get(value) ?? []).find(item => item.operandType === type);
  if (selected) return app(selected.target, ...(selected.leadingArguments ?? []));
  // A numeral template for the type covers every literal.
  const template = (groups.get("_") ?? []).find(item => item.operandType === type);
  return template ? app(template.target, ...(template.leadingArguments ?? []), nat(value)) : undefined;
}

/**
 * A bare literal in a position whose sort has numerals, an operand of a
 * real or an integer operation: the sort's numeral for it, or an error
 * that names the module declaring it. The literal is never left as the
 * natural number, which would silently mean something else.
 */
export function requiredTypedNumeral(
  kernel: Kernel, scope: SurfaceScope, line: number, term: Term, type: string,
): Term | undefined {
  const typed = typedNumeral(kernel, scope, line, term, type);
  if (typed || type === "Nat" || notationResultTypes.has(term)) return typed;
  const value = naturalValue(term);
  if (value === undefined || term.tag !== "nat") return undefined;
  const numeric = (surfaceEnvironments.get(kernel)?.notations ?? [])
    .some(item => item.kind === "function" && item.fixity === "numeral" && item.operandType === type);
  if (!numeric) return undefined;
  const label = type.split(".").at(-1)!;
  throw new SurfaceError(line, `the literal ${value} stands where ${/^[AEIOU]/u.test(label) ? "an" : "a"} ${label} is expected, but ` +
    missingNumeralAdvice(kernel, label, type, value) + `; it is not read as the natural number ${value}`);
}

export const QUOTIENT_NAT = "Grace.Cumulus.Nat.Division.quotientNat";
export const INTEGER_CLASS = "Grace.Cumulus.Int.Core.integerClass";

/**
 * A computed value with each canonical integer, integerClass(n, 0) or
 * integerClass(0, n), shown as the integer n or -n.
 */
export function integerValues(term: Term): Term {
  if (term.tag !== "app") return term;
  if (term.fn === INTEGER_CLASS && term.args.length === 2) {
    const [positive, negative] = term.args.map(naturalValue);
    if (positive !== undefined && negative === 0n) return v(positive.toString());
    if (negative !== undefined && positive === 0n) return v(`-${negative}`);
  }
  return app(term.fn, ...term.args.map(integerValues));
}

/** The kernel datatype a binder type such as Tree(A) or Shape names, if any. */
export function kernelDatatypeOf(kernel: Kernel, scope: SurfaceScope, type: string): DatatypeRecord | undefined {
  const head = /^([\p{L}_][\p{L}\p{M}\p{N}_.']*)(?:\(|$)/u.exec(type.trim())?.[1];
  if (!head) return undefined;
  const predicate = resolveOptional(head, scope, candidate => kernel.predicates.has(candidate));
  return predicate ? [...kernel.datatypes.values()].find(item => item.predicate === predicate) : undefined;
}

/**
 * Whether a definition's registered equation matches its own right side:
 * f(x, y) = … f(…) … with distinct variables on the left, as a definition
 * by well-founded recursion states it.
 */
export function selfMatchingEquation(kernel: Kernel, scope: SurfaceScope, name: string): boolean {
  const rules = registrationTables(kernel, scope).equations.get(name);
  if (!rules) return false;
  return rules.some(rule => {
    let formula: Formula;
    try { formula = kernel.checkProof(rule, []); } catch { return false; }
    while (formula.tag === "forall" || formula.tag === "imp") formula = formula.tag === "forall" ? formula.body : formula.right;
    if (formula.tag !== "eq" || formula.left.tag !== "app" || formula.left.fn !== name) return false;
    const args = formula.left.args;
    const general = args.every(arg => arg.tag === "var") && new Set(args.map(arg => arg.tag === "var" ? arg.name : "")).size === args.length;
    return general && containsFunction(formula.right, name);
  });
}


/**
 * A proof of ⊥ from a proof of an equation between two different
 * constructors of one datatype, Bool.false = Bool.true or x :: xs = [],
 * by the datatype's disjointness law, which quantifies the fields alone.
 */
export function constructorClash(kernel: Kernel, formula: Formula, proof: Proof): Proof | undefined {
  if (formula.tag !== "eq" || formula.left.tag !== "app" || formula.right.tag !== "app") return undefined;
  const [left, right] = [formula.left, formula.right];
  if (left.fn === right.fn) return undefined;
  for (const record of kernel.datatypes.values()) {
    const names = record.constructors.map(item => item.name);
    const [i, j] = [names.indexOf(left.fn), names.indexOf(right.fn)];
    if (i < 0 || j < 0) continue;
    const local = (name: string): string => name.slice(name.lastIndexOf(".") + 1);
    const [first, second] = i < j ? [left, right] : [right, left];
    const property = `disjoint.${local(first.fn)}.${local(second.fn)}`;
    if (!kernel.definitions.get(record.name)?.properties.has(property)) return undefined;
    try {
      const disjoint = at(definition(record.name, property), ...first.args, ...second.args);
      return impElim(disjoint, i < j ? proof : symm(proof));
    } catch { return undefined; }
  }
  return undefined;
}

/**
 * A term holding a quotient of naturals, read again in the one number sort
 * of the term beside it when that sort is not ℕ: the quotient is then the
 * division of that sort with its natural operands cast, as on paper.
 */
export function rereadQuotient(
  kernel: Kernel, scope: SurfaceScope, term: Term, beside: Term, reread: (sort: string) => Term,
): Term {
  if (!containsFunction(term, QUOTIENT_NAT) || containsFunction(beside, QUOTIENT_NAT)) return term;
  const sorts = [...termTypeNames(kernel, beside, scope)].filter(item => item !== "Set" && item !== "Nat");
  return sorts.length === 1 ? reread(sorts[0]!) : term;
}

/**
 * An equation between a term of a sort a coercion reads from and a term of
 * the sort it reads into, k! = X with X real, takes the coercion on the
 * first: realNat(k!) = X. A numeral keeps its typed declaration.
 */
export function harmonizeCoercedEquation(
  kernel: Kernel, scope: SurfaceScope, line: number, left: Term, right: Term,
): readonly [Term, Term] {
  const coercions = [...visibleInfixNotationGroups(kernel, scope, line, "function", "coercion").values()].flat();
  if (!coercions.length) return [left, right];
  const leftTypes = termTypeNames(kernel, left, scope);
  const rightTypes = termTypeNames(kernel, right, scope);
  const coerce = (term: Term, types: ReadonlySet<string>, other: ReadonlySet<string>): Term | undefined => {
    if (naturalValue(term) !== undefined) return undefined;
    const coercion = coercions.find(item => item.operandType !== undefined && item.resultType !== undefined &&
      types.has(item.operandType) && !types.has(item.resultType) && other.has(item.resultType) && !other.has(item.operandType));
    return coercion ? app(coercion.target, term) : undefined;
  };
  return [coerce(left, leftTypes, rightTypes) ?? left, coerce(right, rightTypes, leftTypes) ?? right];
}

/**
 * The sort a datatype's constructor places its values in, `Nat` for
 * `succ(n)` and `zero`, by the datatype record; a constructor of a
 * datatype with parameters places nothing here. Read once per kernel and
 * datatype count.
 */
export const constructorSorts = new WeakMap<Kernel, { readonly count: number; readonly sorts: ReadonlyMap<string, string> }>();
export function constructorSort(kernel: Kernel, fn: string): string | undefined {
  let cached = constructorSorts.get(kernel);
  if (cached?.count !== kernel.datatypes.size) {
    const sorts = new Map<string, string>();
    for (const record of kernel.datatypes.values()) {
      if (record.parameters?.length || kernel.predicates.get(record.predicate) !== 1) continue;
      for (const constructor of record.constructors) sorts.set(constructor.name, record.predicate);
    }
    cached = { count: kernel.datatypes.size, sorts };
    constructorSorts.set(kernel, cached);
  }
  return cached.sorts.get(fn);
}

/**
 * The carrier sorts for the membership rules of the function `term`
 * applies, or none for the value `f(x)` of a graph: a rule about
 * `apply(f, x)` constrains the graph `f` by a premise the placement does
 * not check, and a graph's values are placed by its codomain instead.
 */
export function membershipRuleSorter(kernel: Kernel, scope: SurfaceScope, term: Term): ((carrier: Term) => string | undefined) | undefined {
  return term.tag === "app" && term.args.length === 2 && shortName(term.fn) === "apply" ? undefined : carrierSorter(kernel, scope);
}

/** The sort of a carrier, for a typing rule that concludes membership in it, cached per scope. */
export const carrierSorters = new WeakMap<SurfaceScope, (carrier: Term) => string | undefined>();
export function carrierSorter(kernel: Kernel, scope: SurfaceScope): (carrier: Term) => string | undefined {
  let sorter = carrierSorters.get(scope);
  if (!sorter) {
    const known = new Map<string, string | undefined>();
    sorter = carrier => {
      const key = termCanonical(carrier);
      if (!known.has(key)) known.set(key, carrierSortName(kernel, scope, carrier));
      return known.get(key);
    };
    carrierSorters.set(scope, sorter);
  }
  return sorter;
}

/**
 * The sorts among `sorts` that place `term` with no proof search: its
 * syntactic sorts, a typing rule or instance for the function it applies,
 * a membership fact in a bounded carrier, or a local equation to a term so
 * placed. A plain literal is a natural; a literal read as a ring numeral
 * is placed in no sort, and an annotated one in the sort of its annotation.
 */
export function placementSorts(
  kernel: Kernel, scope: SurfaceScope, term: Term, sorts: readonly string[], throughEquations = true, annotations = true,
  rules = true,
): string[] {
  if (bareRingNumerals.has(term)) return [];
  if (naturalValue(term) !== undefined) {
    const annotated = notationResultTypes.get(term);
    if (annotated !== undefined) return sorts.includes(annotated) ? [annotated] : [];
  }
  const found = new Set<string>();
  const types = termTypeNames(kernel, term, scope, annotations);
  for (const sort of sorts) if (types.has(sort)) found.add(sort);
  if (found.size) return [...found];
  const constructed = term.tag === "app" ? constructorSort(kernel, term.fn) : undefined;
  if (constructed !== undefined && sorts.includes(constructed)) return [constructed];
  const facts = scope.localFormulas?.() ?? [];
  if (rules) {
    for (const sort of functionValueSorts(kernel, term, sorts, scopeVisibility(kernel, scope), facts, membershipRuleSorter(kernel, scope, term))) {
      found.add(sort);
    }
  }
  if (found.size) return [...found];
  for (const fact of facts) {
    if (fact.tag === "pred" && fact.pred === "in" && fact.args.length === 2 && termEquals(fact.args[0]!, term)) {
      const sort = carrierSortName(kernel, scope, fact.args[1]!);
      if (sort && sorts.includes(sort)) found.add(sort);
    } else if (throughEquations && fact.tag === "eq") {
      const other = termEquals(fact.left, term) ? fact.right : termEquals(fact.right, term) ? fact.left : undefined;
      if (other) for (const sort of placementSorts(kernel, scope, other, sorts, false, annotations, rules)) found.add(sort);
    }
  }
  return [...found];
}

/**
 * An annotation checks the sort of the term it is written on, so beside it
 * in an equation, a comparison, or an operation, another operand that its
 * own context places in a different number sort is an error: the
 * annotation does not coerce that operand or read it in the annotated
 * sort. A numeral takes the sort of its position, and an annotated term
 * that its own context already places in the annotated sort leaves the
 * reading to that context.
 */
export function rejectAnnotationAgainstOperand(
  kernel: Kernel, scope: SurfaceScope, line: number, left: Term, right: Term, token: string,
): void {
  const annotations = kernelAnnotations.get(kernel);
  if (!annotations?.size) return;
  for (const [annotated, other] of [[left, right], [right, left]] as const) {
    const sort = annotations.get(termCanonical(annotated));
    if (sort === undefined || naturalValue(other) !== undefined || bareRingNumerals.has(other)) continue;
    const sorts = annotationSorts(kernel, scope);
    if (placementSorts(kernel, scope, annotated, sorts, true, false).includes(sort)) continue;
    const placed = placementSorts(kernel, scope, other, sorts, true, true, false);
    if (placed.length && !placed.includes(sort)) throw new SurfaceError(line,
      `expression ${formatTerm(annotated)} annotated ${annotationLabel(sort)} (${shortName(sort)}) meets ` +
      `${formatTerm(other)} of type ${placed.map(shortName).join(" or ")} in ${formatTerm(left)} ${token} ${formatTerm(right)}; ` +
      "an annotation checks a sort and does not coerce the other operand");
  }
}

/**
 * The number sort each parameter of a declaration places its argument in,
 * by position: the soft type of `(n : Nat)` or `(x : Real)`, or the sort
 * whose carrier bounds `(r ∈ ℝ)` or `(z ∈ complexCarrier)`. A `Set`
 * parameter, a refinement such as NonnegativeReal, and a bound that is no
 * carrier of a number sort place nothing. Read once per signature.
 */
export const signatureParameterSorts = new WeakMap<SurfaceSignature, readonly (string | undefined)[]>();
export function parameterSortsOf(kernel: Kernel, scope: SurfaceScope, signature: SurfaceSignature): readonly (string | undefined)[] {
  let sorts = signatureParameterSorts.get(signature);
  if (sorts) return sorts;
  sorts = signature.parameters.map(parameter => {
    const guard = parameter.guard;
    const sort = guard ? (guard.tag === "pred" && guard.pred === "in" && guard.args.length === 2 &&
        guard.args[0]!.tag === "var" && guard.args[0]!.name === parameter.name ? carrierSortName(kernel, scope, guard.args[1]!) : undefined)
      : parameter.type;
    return sort !== undefined && ANNOTATION_SORTS.has(shortName(sort)) ? sort : undefined;
  });
  signatureParameterSorts.set(signature, sorts);
  return sorts;
}

/**
 * A declaration's signature places its arguments: at an application
 * `f(t)` of a function or predicate declared with `(n : Nat)`, the
 * argument t is a natural, and at `g(t)` for a graph declared over
 * `(x ∈ ℕ)` the index t is. An argument written with an annotation of
 * another number sort, `f((t:R))`, is an error naming the parameter,
 * since an annotation checks a sort and an application inserts no
 * coercion. `annotated` holds, by position, the sort of the annotation
 * written on each argument itself, which the parser knows from the
 * argument's span; an annotation written on the same variable elsewhere
 * in the module does not count, since it may annotate another binder of
 * that name. An annotated numeral selects which numeral is written and is
 * not checked here: a natural (1:N) stays natural in a real position, as
 * a goal prints it. The work is one signature lookup per application and
 * one comparison per annotated argument.
 */
export function rejectAnnotatedArguments(
  kernel: Kernel, scope: SurfaceScope, line: number, fn: string, args: readonly Term[],
  annotated: readonly (string | undefined)[],
): void {
  if (!annotated.some(sort => sort !== undefined)) return;
  const signatures = surfaceEnvironments.get(kernel)?.signatures;
  if (!signatures) return;
  const check = (index: number, sort: string, place: string): void => {
    const written = annotated[index];
    if (written === undefined || written === sort || annotatedNumeral(kernel, scope, line, args[index]!)) return;
    throw new SurfaceError(line,
      `expression ${formatTerm(args[index]!)} annotated ${annotationLabel(written)} (${shortName(written)}) is placed in ` +
      `${shortName(sort)} by ${place}; an annotation checks a sort and does not change it`);
  };
  const graph = args.length === 2 && args[0]!.tag === "app" && shortName(fn) === "apply" ? args[0]!.fn : undefined;
  if (graph !== undefined) {
    const sort = signatures.get(graph)?.indexSort;
    if (sort) check(1, sort, `the domain of ${shortName(graph)}`);
    return;
  }
  const signature = signatures.get(fn);
  if (!signature || signature.kind === "theorem" || signature.parameters.length !== args.length) return;
  const sorts = parameterSortsOf(kernel, scope, signature);
  sorts.forEach((sort, index) => {
    if (sort !== undefined) check(index, sort, `the parameter ${signature.parameters[index]!.name} of ${shortName(fn)}`);
  });
}

/** Whether a term is a typed numeral, the realOne of (1:R). */
export function annotatedNumeral(kernel: Kernel, scope: SurfaceScope, line: number, term: Term): boolean {
  if (naturalValue(term) !== undefined) return true;
  if (term.tag !== "app") return false;
  for (const records of visibleInfixNotationGroups(kernel, scope, line, "function", "numeral").values()) {
    if (records.some(item => item.target === term.fn && (item.leadingArguments ?? []).length === term.args.length &&
        (item.leadingArguments ?? []).every((argument, index) => termEquals(argument, term.args[index]!)))) return true;
  }
  return false;
}

/**
 * Where the sort `sort` of a term comes from, for a message: its binder,
 * the result sort of the function it applies, or the codomain of the
 * graph whose value it is.
 */
export function sortOrigin(kernel: Kernel, scope: SurfaceScope, term: Term, sort: string): string {
  if (term.tag === "var" && scope.binderTypes?.get(term.name)?.type === sort) return `from the binder of ${term.name}`;
  if (term.tag !== "app") return "from its context";
  const signatures = surfaceEnvironments.get(kernel)?.signatures;
  if (signatures?.get(term.fn)?.resultType === sort) return `from the result sort of ${shortName(term.fn)}`;
  const graph = term.args.length === 2 && term.args[0]!.tag === "app" && shortName(term.fn) === "apply" ? term.args[0]!.fn : undefined;
  if (graph && signatures?.get(graph)?.valueSort === sort) return `from the codomain of ${shortName(graph)}`;
  return "from its context";
}

/**
 * Whether a comparison neither of whose operands has a sort by its syntax
 * reads in the natural sort `natural`: when an operand is a plain numeral
 * or a term (a variable included) that a fact, a result sort, a typing
 * rule, or the refinement search places there.
 */
export function naturallyPlaced(kernel: Kernel, scope: SurfaceScope, left: Term, right: Term, natural: string): boolean {
  const numeral = (term: Term): boolean => naturalValue(term) !== undefined && !bareRingNumerals.has(term);
  const operands = [left, right].filter(term => naturalValue(term) === undefined);
  if (numeral(left) || numeral(right) || operands.some(term => placementSorts(kernel, scope, term, [natural]).length > 0)) return true;
  // A term the refinement search types, succ(h) for a natural h, is placed
  // too; the search runs only once every cheaper placement has failed.
  return operands.some(term => termHasType(kernel, term, natural, scope));
}

/**
 * A bare literal read as a ring numeral beside an operand placed in ℕ is
 * the natural literal: `1 ≤ n` under `Nat(n)` and `2 * j` with
 * `j : Nat` are natural inside a ring section, while `x + 1` on a ring
 * element and `2 ≤ 3` keep the ring's numerals.
 */
export function naturalizeRingNumerals(
  kernel: Kernel, scope: SurfaceScope, left: Term, right: Term,
): readonly [Term, Term] {
  if (!scope.rings?.length) return [left, right];
  const leftBare = bareRingNumerals.has(left);
  const rightBare = bareRingNumerals.has(right);
  if (leftBare === rightBare) return [left, right];
  const natural = (term: Term): Term => {
    const literal = Object.freeze({ ...nat(bareRingNumerals.get(term)!) });
    notationResultTypes.set(literal, "Nat");
    return literal;
  };
  if (leftBare) return placementSorts(kernel, scope, right, ["Nat"]).length ? [natural(left), right] : [left, right];
  return placementSorts(kernel, scope, left, ["Nat"]).length ? [left, natural(right)] : [left, right];
}

/**
 * Why an annotated numeral has no notation in its sort: the declaring
 * modules are loaded but not imported here, or none is loaded at all.
 */
/** The modules that declare the numerals of the number systems, for advice when none is loaded. */
export const NUMERAL_MODULES: Readonly<Record<string, string>> = {
  Real: "Grace.Cumulus.Real.Natural", Integer: "Grace.Cumulus.Int.Ring", Rational: "Grace.Cumulus.Rat.Operations",
};

export function missingNumeralAdvice(kernel: Kernel, label: string, type: string, value: bigint): string {
  const declaring = [...new Set((surfaceEnvironments.get(kernel)?.notations ?? [])
    .filter(item => item.kind === "function" && item.fixity === "numeral" && item.operandType === type &&
      (item.token === value.toString() || item.token === "_") && item.module !== undefined)
    .map(item => item.module!))];
  return declaring.length
    ? `no ${label} numeral notation for ${value} is in scope: it is declared in ${declaring.join(" and ")}; ` +
      (declaring.length === 1 ? "import that module" : "import one of them")
    : NUMERAL_MODULES[label]
      ? `no ${label} numeral notation for ${value} is in scope: import ${NUMERAL_MODULES[label]}, which declares the ${label} numerals`
      : `no ${label} numeral notation for ${value} is in scope: no imported module declares one; ` +
        `import the module that declares the ${label} numerals, or declare the notation`;
}

export function harmonizeTypedNumerals(
  kernel: Kernel, scope: SurfaceScope, line: number, left: Term, right: Term,
): readonly [Term, Term] {
  // Explicit numeral annotations survive relation elaboration as well as term
  // parsing. In particular, (0 : Nat) must not become an ambient ring's zero.
  const untypedNumeral = (term: Term): boolean =>
    naturalValue(term) !== undefined && !notationResultTypes.has(term);
  // A numeral beside an operand that no ring in scope places but its
  // sort does, `length(cs) + 1 = 2` among the rings ℂ and ℝ, takes the
  // operand's sort below rather than a ring's. An operand built from
  // numerals alone, `1 + 1`, places nothing.
  const literal = (term: Term): boolean => naturalValue(term) !== undefined ||
    (term.tag === "app" && notationResultTypes.has(term) && term.args.every(literal));
  const outsideRings = (): boolean => {
    const other = untypedNumeral(left) ? right : left;
    return !literal(other) && !placedRing(kernel, scope, [left, right]) &&
      placementSorts(kernel, scope, other, ["Nat"]).length > 0;
  };
  if (scope.rings?.length && (untypedNumeral(left) || untypedNumeral(right)) && !outsideRings()) {
    const ring = selectRing(kernel, scope, [left, right], line,
      () => formatTerm(untypedNumeral(left) ? left : right, { reparse: true }));
    return [untypedNumeral(left) ? ringNumeral(kernel, scope, left, ring, line) : left,
      untypedNumeral(right) ? ringNumeral(kernel, scope, right, ring, line) : right];
  }
  const convertFor = (numeral: Term, other: Term): Term => {
    if (notationResultTypes.has(numeral)) return numeral;
    const known = [...termTypeNames(kernel, other, scope)].filter(type => type !== "Set");
    const conversions = known
      .map(type => typedNumeral(kernel, scope, line, numeral, type))
      .filter((term): term is Term => term !== undefined);
    if (conversions.length === 1) return conversions[0]!;
    if (known.length === 1 && !conversions.length) return requiredTypedNumeral(kernel, scope, line, numeral, known[0]!) ?? numeral;
    if (known.length || conversions.length) return numeral;
    // With no sort on the other side, the certified typing rules decide,
    // so that f′(X) = 0 reads the zero of the carrier f′(X) is proved to
    // lie in; a term the rules place nowhere keeps the natural numeral.
    const groups = visibleInfixNotationGroups(kernel, scope, line, "function", "numeral");
    const types = new Set([...groups.values()].flat().map(item => item.operandType).filter((type): type is string => type !== undefined));
    const proved = [...types].filter(type => type !== "Nat" && termHasType(kernel, other, type, scope))
      .map(type => typedNumeral(kernel, scope, line, numeral, type))
      .filter((term): term is Term => term !== undefined);
    return proved.length === 1 ? proved[0]! : numeral;
  };
  if (naturalValue(left) !== undefined && naturalValue(right) === undefined) {
    left = convertFor(left, right);
  } else if (naturalValue(right) !== undefined && naturalValue(left) === undefined) {
    right = convertFor(right, left);
  }
  return [left, right];
}

/** Use a graph element's product bound to type numerals in an ordered pair.
 *
 * This is the contextual information needed for natural graph notation such
 * as `p ∈ ℝ × ℝ ∧ p = (A ↦ 0)`: maplets may connect different carriers, so
 * guessing the result carrier from `A` would be unsound, while the product
 * bound determines both coordinates exactly.
 */
export function harmonizeProductPairNumerals(
  kernel: Kernel, scope: SurfaceScope, line: number, pair: Term, bounded: Term,
): Term {
  if (pair.tag !== "app" || shortName(pair.fn) !== "orderedPair" || pair.args.length !== 2) return pair;
  for (const formula of scope.localFormulas?.() ?? []) {
    if (formula.tag !== "pred" || formula.pred !== "in" || formula.args.length !== 2 ||
        !termEquals(formula.args[0]!, bounded)) continue;
    const product = formula.args[1]!;
    if (product.tag !== "app" || shortName(product.fn) !== "product" || product.args.length !== 2) continue;
    const leftType = boundedCarrierType(kernel, product.args[0]!);
    const rightType = boundedCarrierType(kernel, product.args[1]!);
    const left = leftType ? typedNumeral(kernel, scope, line, pair.args[0]!, leftType) ?? pair.args[0]! : pair.args[0]!;
    const right = rightType ? typedNumeral(kernel, scope, line, pair.args[1]!, rightType) ?? pair.args[1]! : pair.args[1]!;
    return app(pair.fn, left, right);
  }
  return pair;
}

export function matchImplicitTerm(
  pattern: Term, actual: Term, implicitNames: ReadonlySet<string>, substitution: Map<string, Term>,
): boolean {
  if (pattern.tag === "var" && implicitNames.has(pattern.name)) {
    const previous = substitution.get(pattern.name);
    if (previous) return termEquals(previous, actual);
    substitution.set(pattern.name, actual);
    return true;
  }
  if (pattern.tag !== actual.tag) return false;
  if (pattern.tag === "var" && actual.tag === "var") return pattern.name === actual.name;
  if (pattern.tag === "nat" && actual.tag === "nat") return pattern.value === actual.value;
  return pattern.tag === "app" && actual.tag === "app" && pattern.fn === actual.fn &&
    pattern.args.length === actual.args.length &&
    pattern.args.every((argument, index) => matchImplicitTerm(argument, actual.args[index]!, implicitNames, substitution));
}

export function elaborateApplicationArguments(
  kernel: Kernel, symbol: string, explicitArguments: readonly Term[], overrides: readonly ImplicitOverride[],
  variables: ReadonlySet<string>, scope: SurfaceScope, line: number,
): readonly Term[] {
  const signature = surfaceEnvironments.get(kernel)?.signatures.get(symbol);
  // A definition of the open section is applied without its section
  // variables inside the section; they are put back here.
  const dropped = scope.sectionDefinitions?.get(symbol);
  if (dropped?.length && signature && explicitArguments.length + dropped.length === signature.parameters.length) {
    return [...dropped.map(name => v(name)), ...explicitArguments];
  }
  if (CARRIER_ARGUMENT_SYMBOLS.has(shortName(symbol))) {
    return explicitArguments.map(argument => structureCarrier(kernel, scope, argument));
  }
  if (!signature || !signature.parameters.some(item => item.implicit)) return explicitArguments;
  // Full applications remain accepted as a migration and kernel-facing escape hatch.
  if (overrides.length === 0 && explicitArguments.length === signature.parameters.length) return explicitArguments;
  const implicit = signature.parameters.filter(item => item.implicit);
  const ordinary = signature.parameters.filter(item => !item.implicit);
  if (explicitArguments.length !== ordinary.length) {
    throw new SurfaceError(line, `${shortName(symbol)} expects ${ordinary.length} explicit argument${ordinary.length === 1 ? "" : "s"} and ${implicit.length} implicit argument${implicit.length === 1 ? "" : "s"}`);
  }
  const inferred = new Map<string, Term>();
  let positional = 0;
  for (const override of overrides) {
    const parameter = override.name
      ? implicit.find(item => item.name === override.name)
      : implicit[positional++];
    if (!parameter) throw new SurfaceError(line, override.name
      ? `unknown implicit argument ${override.name} for ${shortName(symbol)}`
      : `too many positional implicit arguments for ${shortName(symbol)}`);
    if (inferred.has(parameter.name)) throw new SurfaceError(line, `implicit argument ${parameter.name} is specified more than once`);
    inferred.set(parameter.name, override.value);
  }
  const implicitNames = new Set(implicit.map(item => item.name));
  const literalDefaults: { pattern: Term; carrier: Term }[] = [];
  ordinary.forEach((parameter, index) => {
    const listCarrier = listLiteralCarriers.get(explicitArguments[index]!);
    if (listCarrier && parameter.typeArguments?.length === 1) {
      literalDefaults.push({ pattern: parameter.typeArguments[0]!, carrier: listCarrier });
      return;
    }
    const actualType = termTypeDescriptor(kernel, explicitArguments[index]!, scope);
    if (!actualType || parameter.type !== actualType.type) return;
    const expected = parameter.typeArguments ?? [];
    const actual = actualType.typeArguments ?? [];
    if (expected.length !== actual.length) return;
    expected.forEach((argument, argumentIndex) => {
      if (!matchImplicitTerm(argument, actual[argumentIndex]!, implicitNames, inferred)) {
        throw new SurfaceError(line, `incompatible soft type for argument ${parameter.name} of ${shortName(symbol)}`);
      }
    });
  });
  // A literal's finite carrier is a fallback, not a constraint: [] inhabits
  // every List(A), and [x] may use a larger carrier selected by another input.
  // Membership obligations are still discharged by checked constructor rules.
  for (const { pattern, carrier } of literalDefaults) {
    if (pattern.tag === "var" && implicitNames.has(pattern.name) && !inferred.has(pattern.name))
      inferred.set(pattern.name, carrier);
  }
  // An implicit the arguments' sorts leave open is fixed by a fact in scope
  // of the parameter's class about the argument: `append(ds, es)` with
  // `List(ℝ, ds)` among the local facts takes `A := ℝ`. A fact of the class
  // about each argument is read in turn; facts that disagree fix nothing.
  if (implicit.some(parameter => !inferred.has(parameter.name)) && scope.localFormulas) {
    const facts = scope.localFormulas().filter(fact => fact.tag === "pred" && fact.args.length > 0);
    ordinary.forEach((parameter, index) => {
      const expected = parameter.typeArguments ?? [];
      if (expected.length === 0 || parameter.type === "Set" || parameter.type === "Class") return;
      if (!expected.some(argument => [...freeTermVariables(argument)].some(name => implicitNames.has(name) && !inferred.has(name)))) return;
      const argument = explicitArguments[index]!;
      let fixed: Map<string, Term> | undefined;
      for (const fact of facts) {
        if (fact.tag !== "pred" || fact.pred !== parameter.type || fact.args.length !== expected.length + 1 ||
            !termEquals(fact.args.at(-1)!, argument)) continue;
        const candidate = new Map(inferred);
        if (!expected.every((pattern, position) => matchImplicitTerm(pattern, fact.args[position]!, implicitNames, candidate))) continue;
        if (fixed && [...candidate].some(([name, value]) => !termEquals(fixed!.get(name) ?? value, value))) { fixed = undefined; break; }
        fixed = candidate;
      }
      if (fixed) for (const [name, value] of fixed) inferred.set(name, value);
    });
  }
  for (const parameter of implicit) {
    if (!inferred.has(parameter.name) && variables.has(parameter.name)) inferred.set(parameter.name, v(parameter.name));
    if (!inferred.has(parameter.name)) {
      throw new SurfaceError(line,
        `cannot infer implicit argument ${parameter.name} for ${shortName(symbol)}; use ${shortName(symbol)}{${parameter.name} := ...}(...)`);
    }
  }
  let explicitIndex = 0;
  return signature.parameters.map(parameter => parameter.implicit
    ? inferred.get(parameter.name)!
    : explicitArguments[explicitIndex++]!);
}

/** The embedding of the naturals into a ring, ringNat(add, zero, one, n), when its module is loaded. */
export function ringNatSymbol(kernel: Kernel, scope: SurfaceScope): string | undefined {
  return resolveOptional("ringNat", scope, candidate => kernel.functions.get(candidate) === 4) ??
    [...kernel.functions.keys()].find(name => name.endsWith(".ringNat") && kernel.functions.get(name) === 4);
}

/** A numeral inside a scoped ring: 0 and 1 are the ring's constants, and k ≥ 2 is ringNat(add, zero, one, k). */
export function ringNumeral(kernel: Kernel, scope: SurfaceScope, term: Term, ring: RingNotation, line: number): Term {
  const n = naturalValue(term);
  if (n === undefined) return term;
  if (n === 0n) return ring.zero;
  if (n === 1n) return ring.one;
  // A concrete carrier with declared numerals, such as ℝ, keeps them: 2 in a
  // real ring scope is the real two, as (2:R) is.
  const carrierType = boundedCarrierType(kernel, ring.carrier);
  if (carrierType && carrierType !== "Nat") {
    const declared = typedNumeral(kernel, scope, line, term, carrierType);
    if (declared) return declared;
  }
  const symbol = ringNatSymbol(kernel, scope);
  if (!symbol) throw new SurfaceError(line,
    `the scoped ring numeral ${n} needs ringNat from Grace.Cumulus.Algebra.Ring.Numeral; import Grace.Cumulus.Algebra.Ring`);
  return app(symbol, ring.add, ring.zero, ring.one, nat(n));
}

/**
 * A bare literal beside an element of a structure a hypothesis supplies,
 * 2 * a under CommRing(R) with a in R.carrier, is the structure's numeral:
 * R.zero, R.one, or R[k], the k-fold sum of one, as in a ring scope. It is
 * never the natural number. An operation whose right operand is a natural,
 * the power a ^ 2, keeps its literal.
 */
export function structureNumeral(
  kernel: Kernel, scope: SurfaceScope, line: number, operation: HypothesisOperation, term: Term,
): Term {
  if (term.tag !== "nat" || naturalValue(term) === undefined || notationResultTypes.has(term)) return term;
  const target = operation.notation.target;
  if (shortName(target) === "pow") return term;
  const op = operation.operation;
  const [structureValue, prefix] = op.tag === "app" && op.args.length === 1
    ? [op.args[0]!, op.fn.slice(0, op.fn.lastIndexOf(".") + 1)]
    : [op, target.slice(0, target.lastIndexOf(".") + 1)];
  const [zero, one, add] = ["zero", "one", "add"].map(field => `${prefix}${field}`);
  if (![zero, one, add].every(name => kernel.functions.get(name!) === 1)) return term;
  const value = naturalValue(term)!;
  if (value === 0n) return app(zero!, structureValue);
  if (value === 1n) return app(one!, structureValue);
  const ringNat = ringNatSymbol(kernel, scope);
  if (!ringNat) throw new SurfaceError(line,
    `the literal ${value} beside an element of ${formatTerm(structureValue)} is its numeral, which needs ringNat; import Grace.Cumulus.Algebra.Ring`);
  return app(ringNat, app(add!, structureValue), app(zero!, structureValue), app(one!, structureValue), nat(value));
}

export interface HypothesisOperation {
  readonly operation: Term;
  readonly carrier: Term;
  readonly notation: SurfaceNotationRecord;
}
