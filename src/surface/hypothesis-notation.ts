// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { NameResolutionIndex, AmbiguousNameError } from "../name-resolution.ts";
import { resolveImportName } from "../module-names.ts";
import { and, app, bottom, canonical, canonicalDigest, clearInternedNodes, containsFunction, eq, exists, forall, foralls, firstDifference, formulaEquals, formulaCanonical, freeFormulaVariables, freeTermVariables, iff, imp, nat, naturalValue, not, or, pred, substituteFormula, substituteTerm, termCanonical, termEquals, v, type Formula, type Term } from "../ast.ts";
import { sha256Hex } from "../hash.ts";
import { bodyAt, domainOf, lambdaContent, lambdaExtensionality, lambdasAvailable, lambdaValueAt, liftedInFormula, liftLambda, proveBoundedTyping, proveLambdaTyping, proveSumMembership, proveSumTyping } from "../lambda.ts";
import { bind, ctor, isLiftedSeparation, isLiftedSymbol, Kernel, KernelError, type ConstructorSpec, type DatatypeRecord, type DefinitionRecord, type EvaluationStats, type KernelAdmissionEvent, type Pattern, type RecursiveEquation } from "../kernel.ts";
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
import { instantiatePattern } from "./types.ts";
import type { HypothesisPattern, SurfaceNotationRecord, SurfaceRegistrationRecord, SurfaceScope } from "./types.ts";
import { bareRingNumerals } from "./state.ts";
import { projectionOf } from "./structures.ts";
import { registeredConsequences, registeredSupersets, registrationTables, setInCarriers } from "./registrations.ts";
import type { RegistrationTables } from "./registrations.ts";
import { shortName } from "./theorems.ts";
import { notationOperandTypes, resolveExisting, resolveOptional, scopeVisibility, scopeVisibilityKey, visibleInfixNotationGroups, visibleInstanceNames } from "./resolution.ts";
import { binderAssumptions, boundedCarrierType, completedCarrier, derivedStructureFacts, expandedLocalFormulas, instanceStructureFacts, statementConclusion, structureCandidate, structureFactsOfTerm, structureValueOf } from "./binders.ts";
import { substituteTerms } from "./formula-parser.ts";
import { carrierSortName, matchImplicitTerm, placementSorts, structureNumeral, termHasType, termTypeNames } from "./sorts.ts";
import type { HypothesisOperation } from "./sorts.ts";
import { parseTerm } from "./term-parser.ts";

/** The operations that hypotheses in scope supply for the given `via hypothesis` notations. */
export function hypothesisOperations(facts: readonly Formula[], notations: readonly SurfaceNotationRecord[]): HypothesisOperation[] {
  const found: HypothesisOperation[] = [];
  for (const notation of notations) {
    const pattern = notation.hypothesis;
    if (!pattern?.output || !pattern.carriers.length) continue;
    for (const fact of facts) {
      if (fact.tag !== "pred" || fact.pred !== pattern.predicate || fact.args.length !== pattern.arity) continue;
      const operation = instantiatePattern(pattern.output, pattern, fact);
      const carrier = instantiatePattern(pattern.carriers[0]!, pattern, fact);
      if (!found.some(item => item.notation.token === notation.token &&
          termEquals(item.operation, operation) && termEquals(item.carrier, carrier))) {
        found.push({ operation, carrier, notation });
      }
    }
  }
  return found;
}

/**
 * The function facts a hypothesis asserts outright: the `FunctionBetween`
 * conjuncts of its predicate's definition, instantiated at its arguments,
 * opening defined conjuncts to a small depth. `Functor(F0, F1, O, M, …)`
 * yields `F1 : M → M2`; the notation uses this to read `F1(f)` as a
 * morphism of the target, with no proof search.
 */
export function definitionFunctionFacts(kernel: Kernel, facts: readonly Formula[], depth = 2): Formula[] {
  return definitionConjuncts(kernel, facts, depth).filter(conjunct =>
    conjunct.tag === "pred" && shortName(conjunct.pred) === "FunctionBetween" && conjunct.args.length === 3);
}

/**
 * The atomic conjuncts of the definitions of the predicate facts given,
 * instantiated at their arguments, opening defined conjuncts to a small
 * depth: from `InversePair(C, f, g)` come `f ∈ mor(C)`, `g ∈ mor(C)`, and
 * the endpoint equations.
 */
export function definitionConjuncts(kernel: Kernel, facts: readonly Formula[], depth = 2): Formula[] {
  const result: Formula[] = [];
  for (const fact of facts) {
    if (fact.tag !== "pred") continue;
    const equation = kernel.definitions.get(fact.pred)?.properties.get("equation");
    if (!equation) continue;
    let formula = equation;
    const parameters: string[] = [];
    while (formula.tag === "forall") { parameters.push(formula.variable); formula = formula.body; }
    if (formula.tag !== "iff" || parameters.length !== fact.args.length) continue;
    // Simultaneous substitution through placeholders, since an argument may
    // be a variable spelled like a later parameter.
    let body = formula.right;
    parameters.forEach((parameter, index) => { body = substituteFormula(body, parameter, v(`$${index}`)); });
    parameters.forEach((_, index) => { body = substituteFormula(body, `$${index}`, fact.args[index]!); });
    // An existential conjunct still asserts the conjuncts about its free
    // terms; its bound variables are renamed so that they match nothing.
    let bound = 0;
    const peel = (current: Formula): Formula => {
      while (current.tag === "exists") { current = substituteFormula(current.body, current.variable, v(`$bound${bound++}`)); }
      return current;
    };
    const conjuncts: Formula[] = [];
    const stack = [peel(body)];
    while (stack.length) {
      const current = peel(stack.pop()!);
      if (current.tag === "and") stack.push(current.left, current.right);
      else conjuncts.push(current);
    }
    for (const conjunct of conjuncts) {
      result.push(conjunct);
      if (conjunct.tag === "pred" && depth > 1 && kernel.definitions.has(conjunct.pred)) {
        result.push(...definitionConjuncts(kernel, [conjunct], depth - 1));
      }
    }
  }
  return result;
}

/**
 * `F(x)` under a `register application` declaration whose predicate has a
 * fact about `F` in scope: `F.obj(x)` when the local facts place `x` among
 * the objects of the source category and `F.map(x)` when among its
 * morphisms, so that both are written as `F` applied, in the manner of a
 * structure's `F.obj` and `F.map`. Undefined when no such fact is in scope;
 * an error when the facts do not place the argument in a kind the
 * registration applies by.
 */
export function registeredApplication(kernel: Kernel, scope: SurfaceScope, base: Term, argument: Term, line: number): Term | undefined {
  const tables = registrationTables(kernel, scope);
  if (tables.applications.size === 0) return undefined;
  const facts = expandedLocalFormulas(kernel, scope);
  let registration: SurfaceRegistrationRecord | undefined;
  let about: Extract<Formula, { readonly tag: "pred" }> | undefined;
  for (const fact of facts) {
    if (fact.tag !== "pred") continue;
    const candidates = tables.applications.get(fact.pred);
    if (!candidates) continue;
    registration = candidates.find(item => item.arity === fact.args.length);
    if (registration && termEquals(fact.args[0]!, base)) { about = fact; break; }
    registration = undefined;
  }
  if (!registration || !about) return undefined;
  const source = about.args[registration.over!]!;
  const kind = registeredArgumentKind(kernel, tables, registration, facts, argument, source);
  const projection = kind === undefined ? undefined : registration.kinds!.find(item => item.name === kind)?.projection;
  if (!projection) {
    const kinds = registration.kinds!;
    const base_ = formatTerm(base);
    const argument_ = formatTerm(argument);
    const named = (name: string): string => `${/^[aeiou]/iu.test(name) ? "an" : "a"} ${name}`;
    const sets = registrationKindSets(kernel, tables, registration, facts, source);
    throw new SurfaceError(line, `${base_} is ${named(shortName(registration.predicate).toLowerCase())}, and ${argument_} is not known to be ${kinds.map(item => named(item.name)).join(" or ")} of ${formatTerm(source)}; add a binder such as ${kinds.map(item => `(${argument_} ∈ ${formatTerm(sets?.get(item.name) ?? app(item.projection, source))})`).join(" or ")}, or write ${kinds.map(item => `${shortName(item.projection)}(${base_})(${argument_}) for ${named(item.name)}`).join(" and ")}`);
  }
  const applySymbol = resolveExisting("apply", scope, candidate => kernel.functions.get(candidate) === 2, line, "function application");
  return app(applySymbol, app(projection, base), argument);
}

/**
 * The sets of each kind of a structure value, from the `register kinds`
 * declaration of the structure that the facts place the value in, or else
 * of the one whose kinds the application names. Undefined when none is in
 * scope.
 */
export function registrationKindSets(
  kernel: Kernel, tables: RegistrationTables, application: SurfaceRegistrationRecord, facts: readonly Formula[], source: Term,
): ReadonlyMap<string, Term> | undefined {
  let kinds: SurfaceRegistrationRecord | undefined;
  for (const fact of facts) {
    if (fact.tag !== "pred" || fact.args.length === 0 || !termEquals(fact.args[0]!, source)) continue;
    kinds = tables.kindsByPredicate.get(fact.pred);
    if (kinds) break;
  }
  kinds ??= tables.kinds.find(item => application.kinds!.every(kind => item.kinds!.some(other => other.name === kind.name)));
  return kinds ? new Map(kinds.kinds!.map(item => [item.name, app(item.projection, source)])) : undefined;
}

/**
 * The kind the facts place a term in among the kinds of a structure value:
 * by a membership in a kind's set, or in a set a `facts` registration
 * places in one; by being the value of a registered application's field,
 * `G.obj(y)` an object; or by being the value of a function or operation
 * into a kind's set, read off the function facts in scope, `C.id(a)` and
 * `g ∘ f` morphisms.
 */
export function registeredArgumentKind(
  kernel: Kernel, tables: RegistrationTables, application: SurfaceRegistrationRecord, facts: readonly Formula[], term: Term, source: Term,
): string | undefined {
  const sets = registrationKindSets(kernel, tables, application, facts, source);
  if (!sets) return undefined;
  const classify = (set: Term): string | undefined => {
    for (const [kind, kindSet] of sets) if (termEquals(set, kindSet)) return kind;
    for (const superset of registeredSupersets(tables, set)) {
      for (const [kind, kindSet] of sets) if (termEquals(superset, kindSet)) return kind;
    }
    return undefined;
  };
  // The conjuncts of the definitions of the facts place terms as the facts
  // themselves do, with the registered consequences of those conjuncts.
  const conjuncts = definitionConjuncts(kernel, facts);
  for (const fact of [...facts, ...conjuncts, ...registeredConsequences(tables, conjuncts)]) {
    if (fact.tag !== "pred" || fact.pred !== "in" || fact.args.length !== 2 || !termEquals(fact.args[0]!, term)) continue;
    const kind = classify(fact.args[1]!);
    if (kind) return kind;
  }
  if (term.tag !== "app") return undefined;
  if (shortName(term.fn) === "apply" && term.args.length === 2) {
    const graph = term.args[0]!;
    if (graph.tag === "app" && graph.args.length === 1) {
      const kind = tables.applicationKinds.get(graph.fn);
      if (kind !== undefined && sets.has(kind)) return kind;
    }
    for (const codomain of hypothesisCodomains(kernel, facts, graph)) {
      const kind = classify(codomain);
      if (kind) return kind;
    }
    return undefined;
  }
  if (shortName(term.fn) === "call2" && term.args.length === 3) {
    for (const codomain of hypothesisCodomains(kernel, facts, term.args[0]!)) {
      const kind = classify(codomain);
      if (kind) return kind;
    }
  }
  return undefined;
}

/**
 * The structure values that facts in scope place under a `register
 * application` declaration, printed applied: `F(x)` for `F.obj(x)` and
 * `F.map(x)` under `Functor(F, C, D)`.
 */
export function displayApplications(kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[]): Term[] {
  const tables = registrationTables(kernel, scope);
  if (tables.applications.size === 0) return [];
  const result: Term[] = [];
  for (const fact of [...facts, ...registeredConsequences(tables, facts)]) {
    if (fact.tag !== "pred") continue;
    const candidates = tables.applications.get(fact.pred);
    if (!candidates?.some(item => item.arity === fact.args.length)) continue;
    const candidate = fact.args[0]!;
    if (!result.some(item => termEquals(item, candidate))) result.push(candidate);
  }
  return result;
}

/**
 * The codomains the context gives a function graph: direct `F : A → B`
 * facts and those its hypotheses assert, among them the facts the `facts`
 * registrations give, as the components of a transformation `η : F ⟹ G`
 * lying in the morphisms of the target of `F`.
 */
export function hypothesisCodomains(kernel: Kernel, facts: readonly Formula[], graph: Term): Term[] {
  const functionFacts = [...facts, ...definitionFunctionFacts(kernel, facts)];
  return functionFacts.flatMap(fact =>
    fact.tag === "pred" && shortName(fact.pred) === "FunctionBetween" && fact.args.length === 3 &&
      termEquals(fact.args[0]!, graph) ? [fact.args[2]!] : []);
}

/**
 * Whether an operand lies in a carrier: by a membership fact, a membership
 * in a set a `facts` registration places in it, being a constant or a
 * composite already read under a hypothesis token on that carrier, or
 * being the value of a function into it.
 */
export function operandInCarrier(
  kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], composites: readonly HypothesisOperation[], term: Term, carrier: Term,
): boolean {
  const tables = registrationTables(kernel, scope);
  if (facts.some(fact => fact.tag === "pred" && fact.pred === "in" && fact.args.length === 2 &&
      termEquals(fact.args[0]!, term) && setInCarriers(tables, fact.args[1]!, [carrier]))) return true;
  // A member of a subset of the carrier, v ∈ S under S ⊆ V.carrier, as a
  // registration such as Submodule(K, V, S) gives it.
  if (facts.some(fact => fact.tag === "pred" && fact.pred === "in" && fact.args.length === 2 && termEquals(fact.args[0]!, term) &&
      facts.some(bound => bound.tag === "pred" && shortName(bound.pred) === "Subset" && bound.args.length === 2 &&
        termEquals(bound.args[0]!, fact.args[1]!) && termEquals(bound.args[1]!, carrier)))) return true;
  if (composites.some(item => item.notation.fixity === "constant" && termEquals(item.operation, term) &&
      termEquals(item.carrier, carrier))) return true;
  if (term.tag !== "app") return false;
  if ((term.args.length === 3 || term.args.length === 2) && composites.some(item => item.notation.target === term.fn &&
      item.notation.fixity !== "constant" && (term.args.length === 3) === !item.notation.fixity &&
      termEquals(item.operation, term.args[0]!) && termEquals(item.carrier, carrier))) return true;
  if (shortName(term.fn) === "apply" && term.args.length === 2) {
    return hypothesisCodomains(kernel, facts, term.args[0]!).some(codomain => termEquals(codomain, carrier));
  }
  return false;
}

/**
 * Whether the typed declarations of a token win over the operations the
 * hypotheses in scope supply for these operands: no operand is placed in a
 * supplying hypothesis' carrier, and an operand carries the sort of a typed
 * declaration, by its syntax, a local fact, or the certified typing rules.
 * So `n * m` and `2 ^ n` are natural arithmetic inside a group section,
 * `a ^ 2` is the group power, and `index(G, H) * cardinality(H)` is the
 * natural product once the index is known to be a natural number.
 */
export function typedOperandsOutsideHypothesis(
  kernel: Kernel, scope: SurfaceScope, supplied: readonly SurfaceNotationRecord[], typed: readonly SurfaceNotationRecord[],
  operands: readonly Term[], line: number,
): boolean {
  const facts = expandedLocalFormulas(kernel, scope);
  let found = hypothesisOperations(facts, supplied);
  // An operation that only a closed instance supplies, CommRing(integerRing)
  // anywhere ℤ's ring is loaded, claims operands it is known to hold and
  // no others: an import never changes how m(i) + n(i) reads.
  const closedOnly = !found.length;
  if (!found.length) found = hypothesisOperations(closedInstanceFacts(kernel, scope), supplied);
  if (!found.length) return false;
  const composites = hypothesisOperations(facts, visibleHypothesisFunctionNotations(kernel, scope, line));
  if (operands.some(term => found.some(item => operandInCarrier(kernel, scope, facts, composites, term, item.carrier)))) return false;
  if (closedOnly) {
    const held = (term: Term): boolean => found.some(item => memberThroughDefinition(kernel, facts, term, item.carrier) ||
      Boolean(proveRefinement(kernel, item.carrier, "in", [term], scope.localFormulas?.() ?? [], [], scopeVisibility(kernel, scope))));
    return !operands.some(held);
  }
  const sorts = [...new Set(typed.flatMap(item => notationOperandTypes(item).filter((type): type is string => type !== undefined)))];
  const sorted = (term: Term): boolean => naturalValue(term) !== undefined ||
    [...termTypeNames(kernel, term, scope)].some(type => sorts.includes(type));
  // An operand without a sort that the certified typing rules place in a
  // carrier keeps the hypothesis: G.one ^ 1 is the group power, since
  // Group.one_mem places the unit in G.carrier.
  // So does an operand the typing rules place in the carrier of a structure
  // an instance supplies: X(R, I, j) ^ 2 is the power of the polynomial
  // ring, placed by X.mem under polynomialRing.comm_ring, as X(R, I, j) * p
  // is its product.
  const assumptions = scope.localFormulas?.() ?? [];
  const placed = (term: Term): boolean => found.some(item => memberThroughDefinition(kernel, facts, term, item.carrier) ||
    Boolean(proveRefinement(kernel, item.carrier, "in", [term], assumptions, [], scopeVisibility(kernel, scope))));
  const unsorted = operands.filter(term => !sorted(term));
  if (unsorted.length < operands.length) {
    if (unsorted.some(placed)) return false;
    // A value the typing rules place in a sort, with a side condition met
    // by a fact in scope, is read in that sort as it is elsewhere.
    const natural = (term: Term): boolean => sorts.some(type => termHasType(kernel, term, type, scope)) ||
      placementSorts(kernel, scope, term, sorts).length > 0;
    if (unsorted.some(natural)) return true;
    // An operand the typing rules place in the carrier of a structure an
    // instance supplies, polynomialConstant(B, 1)(x) in the polynomial ring
    // by polynomialConstant.mem, keeps the hypothesis as well.
    if (unsorted.some(term => instanceCarrierOf(kernel, scope, facts, term, line) !== undefined)) return false;
    // An application that no structure in scope places and that the typing
    // rules do not make a natural number is an error, never a silent
    // reading as natural arithmetic: X(K, 4, 1) ^ 2 with no CommRing(K).
    const stray = unsorted.find(term => term.tag === "app");
    if (stray) throw unplacedOperandError(kernel, scope, facts, found, stray, supplied[0]!.token, sorts, line);
    return true;
  }
  if (unsorted.some(placed)) return false;
  return operands.some(term => sorts.some(type => termHasType(kernel, term, type, scope)) ||
    placementSorts(kernel, scope, term, sorts).length > 0);
}

/**
 * The error for an operand of a token that hypotheses in scope supply which
 * no supplier's carrier is known to hold and the typed declarations cannot
 * take: it names the operand, the structures in scope, and, when a
 * membership instance would place the operand but for its premises, the
 * premises it lacks, `CommRing(K)` for `X(K, 4, 1)` by `X.mem`.
 */
export function unplacedOperandError(
  kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], found: readonly HypothesisOperation[], term: Term,
  token: string, sorts: readonly string[], line: number,
): SurfaceError {
  const carriers = [...new Set(found.map(item => formatTerm(item.carrier)))];
  const kinds = [...new Set(sorts.map(sort => shortName(sort)))];
  const hints = membershipInstanceHints(kernel, scope, facts, term);
  return new SurfaceError(line,
    `cannot place ${formatTerm(term)} for ${token}: the hypotheses in scope supply ${token} on ${carriers.join(" and ")}, ` +
    `no fact or instance puts it there, and it is not a ${kinds.join(" or ") || "typed operand"}` +
    `; ${hints ?? "add the membership fact, or the hypothesis the instance placing it needs"}` +
    (kinds.length === 1 ? `, or annotate it as (${formatTerm(term)}:${annotationLabel(sorts[0]!)}) for the ${kinds[0]} reading` : ""));
}

/**
 * How the visible instances would place a term, and what they lack: for
 * each instance whose conclusion is a membership of the term's shape, the
 * premises that hold neither among the facts nor by the typing rules,
 * `X(K, 4, 1) ∈ polynomialRing(K, 4) by X.mem needs CommRing(K)`.
 */
export function membershipInstanceHints(kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], term: Term): string | undefined {
  const hints: string[] = [];
  const assumptions = scope.localFormulas?.() ?? [];
  const visibility = scopeVisibility(kernel, scope);
  for (const name of visibleInstanceNames(kernel, scope)) {
    const statement = kernel.theorems.get(name);
    if (!statement) continue;
    const variables = new Set<string>();
    for (let body = statement; body.tag === "forall"; body = body.body) variables.add(body.variable);
    const conclusion = statementConclusion(statement);
    if (conclusion.tag !== "pred" || conclusion.pred !== "in" || conclusion.args.length !== 2) continue;
    const substitution = new Map<string, Term>();
    if (!matchImplicitTerm(conclusion.args[0]!, term, variables, substitution)) continue;
    const instantiate = (formula: Formula): Formula => {
      let result = formula;
      for (const [variable, value] of substitution) result = substituteFormula(result, variable, value);
      return result;
    };
    const missing = statementHypotheses(statement).map(instantiate).filter(premise =>
      ![...freeFormulaVariables(premise)].some(variable => variables.has(variable)) &&
      !facts.some(fact => formulaEquals(fact, premise)) &&
      !(premise.tag === "pred" && premise.args.length === 1 &&
        proveRefinement(kernel, premise.args[0]!, premise.pred, [], assumptions, [], visibility)));
    if (missing.length) {
      hints.push(`${formatFormula(instantiate(conclusion))} by ${name.split(".").slice(-2).join(".")} needs ${missing.map(premise => formatFormula(premise)).join(" and ")}`);
    }
  }
  return hints.length ? hints.join("; ") : undefined;
}

/**
 * The form whose left operand is the structure itself that these operands
 * select: `G ⧸ N` is `quotientGroup(G, N)` when the left operand is the
 * structure of a hypothesis in scope, a section hypothesis, an earlier
 * `requires`, a structure-typed binder, a fact in the proof state, or a
 * closed instance such as `CommRing(integerRing)`. With no such hypothesis
 * the token falls back to its other declarations; two forms with different
 * targets for one structure are an error that asks for the function by name.
 */
export function selectStructureOperation(
  kernel: Kernel, scope: SurfaceScope, notations: readonly SurfaceNotationRecord[], left: Term, line: number,
): HypothesisOperation | undefined {
  const constructed = left.tag === "app" && left.args.length > 0 && structureValueOf(kernel, scope, left) !== undefined;
  if (left.tag !== "var" && !(left.tag === "app" && left.args.length === 0) && !constructed) return undefined;
  const local = expandedLocalFormulas(kernel, scope);
  const facts = [...local, ...closedInstanceFacts(kernel, scope),
    ...(constructed ? instanceStructureFacts(kernel, scope, left, local) : [])];
  const found = hypothesisOperations(facts, notations).filter(item => termEquals(item.operation, left));
  const targets = [...new Set(found.map(item => item.notation.target))];
  if (targets.length > 1) {
    throw new SurfaceError(line, `ambiguous notation ${notations[0]!.token}; hypotheses in scope make ${formatTerm(left)} a structure of ${targets.map(target => shortName(target)).join(" and ")}; write the function by name`);
  }
  return found[0];
}

/**
 * The carrier a composite already read under a hypothesis token lies in,
 * read off the composite itself: `Ring.pow(polynomialRing(B, 1), c, 2)` is
 * the power of the ring `polynomialRing(B, 1)`, so it lies in that ring's
 * carrier whether or not a fact in scope names the ring. The operation
 * template of the notation is matched against the composite's operation,
 * and its carrier template instantiated with what the match binds.
 */
export function compositeCarrier(kernel: Kernel, scope: SurfaceScope, term: Term, line: number): Term | undefined {
  if (term.tag !== "app" || (term.args.length !== 3 && term.args.length !== 2)) return undefined;
  for (const notation of visibleHypothesisFunctionNotations(kernel, scope, line)) {
    const pattern = notation.hypothesis!;
    if (notation.target !== term.fn || notation.fixity === "constant" || !pattern.output || !pattern.carriers.length) continue;
    if ((term.args.length === 3) !== !notation.fixity) continue;
    const substitution = new Map<string, Term>();
    if (!matchImplicitTerm(pattern.output, term.args[0]!, new Set(pattern.names), substitution)) continue;
    if (pattern.names.some(name => !substitution.has(name))) continue;
    return substituteTerms(pattern.carriers[0]!, substitution);
  }
  return undefined;
}

/**
 * The body of a plain definition at these arguments, one level deep:
 * `Ring.carrier(Algebra.ring(A))` for `algebraCarrier(A)`. Undefined for a
 * variable, a constant with no definition, or a definition of another kind.
 */
export function unfoldDefinitionOnce(kernel: Kernel, term: Term): Term | undefined {
  if (term.tag !== "app") return undefined;
  const record = kernel.definitions.get(term.fn);
  if (record?.kind !== "function" || record.parameters.length !== term.args.length) return undefined;
  let equation = record.properties.get("equation");
  while (equation?.tag === "forall") equation = equation.body;
  if (equation?.tag !== "eq" || equation.left.tag !== "app" || equation.left.fn !== term.fn) return undefined;
  let result = equation.right;
  record.parameters.forEach((name, index) => { result = substituteTerm(result, name, v(`$unfold${index}`)); });
  record.parameters.forEach((_, index) => { result = substituteTerm(result, `$unfold${index}`, term.args[index]!); });
  return result;
}

/**
 * Whether a membership fact places a term in a carrier through a definition
 * of its container: `p ∈ algebraCarrier(A)` places `p` in
 * `Ring.carrier(Algebra.ring(A))`, the body of `algebraCarrier`.
 */
export function memberThroughDefinition(kernel: Kernel, facts: readonly Formula[], term: Term, carrier: Term): boolean {
  return facts.some(fact => {
    if (fact.tag !== "pred" || fact.pred !== "in" || fact.args.length !== 2 || !termEquals(fact.args[0]!, term)) return false;
    const body = unfoldDefinitionOnce(kernel, fact.args[1]!);
    return body !== undefined && termEquals(body, carrier);
  });
}

/**
 * The carrier an operand lies in by its own shape or by the certified
 * typing rules, when the facts in scope do not place it: a composite's own
 * structure first, then the completion `X(R, I, j) ∈ Ring.carrier(polynomialRing(R, I))`
 * by the instance `X.mem`.
 */
export function instanceCarrierOf(kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], term: Term, line: number): Term | undefined {
  return compositeCarrier(kernel, scope, term, line) ?? completedCarrier(kernel, scope, facts, term);
}

/**
 * Choose the operation a `via hypothesis` token denotes for these operands.
 * One supplied operation is taken as it stands; among several, an operand
 * selects the supplier whose carrier it lies in, by a membership fact, a
 * hom-set membership, being a composite already read in that carrier, or
 * being the value of a function into it, and the operands must agree on one.
 */
/**
 * The addition and zero a sum of `body` adds in: a ring of the section's
 * `notation ring`, or the structure a hypothesis such as CommRing(R)
 * supplies + for, selected as + selects it for the body; its zero is the
 * same structure's zero, R.zero beside R.add.
 */
/**
 * The sort of the values a predicate requires of its argument at a position:
 * Real when its definition says RealSequence(u) or FunctionBetween(u, A, ℝ),
 * directly or through a predicate defined as one of those.
 */
export function argumentCodomain(kernel: Kernel, predicate: string, position: number): string | undefined {
  const carrier = argumentFunctionType(kernel, predicate, position)?.codomain;
  return carrier ? boundedCarrierType(kernel, carrier) : undefined;
}

/** The domain a predicate requires of a function at an argument position: ℕ for RealSequence(u). */
export function argumentDomain(kernel: Kernel, predicate: string, position: number): Term | undefined {
  return argumentFunctionType(kernel, predicate, position)?.domain;
}

/**
 * The function type FunctionBetween(u, A, B) a predicate's definition
 * requires of its argument at a position, directly or through a predicate
 * defined as one: RealSequence(u) := FunctionBetween(u, ℕ, ℝ).
 */
function argumentFunctionType(kernel: Kernel, predicate: string, position: number): { readonly domain: Term; readonly codomain: Term } | undefined {
  const record = kernel.definitions.get(predicate);
  const parameter = record?.parameters[position];
  if (!record?.properties.has("equation") || !parameter) return undefined;
  let equation = record.properties.get("equation")!;
  while (equation.tag === "forall") equation = equation.body;
  if (equation.tag !== "iff") return undefined;
  const codomainOf = (formula: Formula, depth: number): { readonly domain: Term; readonly codomain: Term } | undefined => {
    switch (formula.tag) {
      case "and": case "or": case "iff": case "imp":
        return codomainOf(formula.left, depth) ?? codomainOf(formula.right, depth);
      case "forall": case "exists": return formula.variable === parameter ? undefined : codomainOf(formula.body, depth);
      case "pred": {
        const first = formula.args[0];
        if (!first || first.tag !== "var" || first.name !== parameter) return undefined;
        if (shortName(formula.pred) === "FunctionBetween" && formula.args.length === 3) return { domain: formula.args[1]!, codomain: formula.args[2]! };
        if (depth > 0 || formula.args.length !== 1) return undefined;
        // One level through a definition: RealSequence(u) := FunctionBetween(u, ℕ, ℝ).
        const inner = kernel.definitions.get(formula.pred);
        if (!inner?.properties.has("equation")) return undefined;
        let body = inner.properties.get("equation")!;
        while (body.tag === "forall") body = body.body;
        if (body.tag !== "iff") return undefined;
        const renamed = substituteFormula(body.right, inner.parameters[0]!, v(parameter));
        return codomainOf(renamed, depth + 1);
      }
      default: return undefined;
    }
  };
  return codomainOf(equation.right, 0);
}

export function sumStructure(kernel: Kernel, scope: SurfaceScope, groups: ReadonlyMap<string, readonly SurfaceNotationRecord[]>,
  body: Term, line: number): { readonly add: Term; readonly zero: Term; readonly carrier: Term } | undefined {
  const placed = scope.rings?.length ? placedRing(kernel, scope, [body]) : undefined;
  if (placed) return { add: placed.add, zero: placed.zero, carrier: placed.carrier };
  // A natural body sums in the naturals, under natAddition with 0.
  const natAddition = "Grace.Cumulus.Nat.BigSum.natAddition";
  if (kernel.functions.get(natAddition) === 0 && termHasType(kernel, body, "Nat", scope)) {
    return { add: app(natAddition), zero: nat(0n), carrier: app("omega") };
  }
  const plus = (groups.get("+") ?? []).filter(item => item.hypothesis);
  if (!plus.length) return undefined;
  const operation = selectHypothesisOperation(kernel, scope, plus, [body], line, true);
  if (!operation) return undefined;
  // Only a body known to lie in the carrier: a body of no known sort keeps
  // the declaration of its own sort, as before ring sums.
  const facts = expandedLocalFormulas(kernel, scope);
  const composites = hypothesisOperations(facts, visibleHypothesisFunctionNotations(kernel, scope, line));
  if (!operandInCarrier(kernel, scope, facts, composites, body, operation.carrier)) return undefined;
  // The operation of + is call2(S.add, _, _), so its operation is S.add;
  // S.zero is the projection of the same structure.
  const add = operation.operation;
  if (add.tag !== "app" || add.args.length !== 1 || shortName(add.fn) !== "add") return undefined;
  const zeroSymbol = `${add.fn.slice(0, add.fn.length - "add".length)}zero`;
  if (kernel.functions.get(zeroSymbol) !== 1) return undefined;
  return { add, zero: app(zeroSymbol, add.args[0]!), carrier: operation.carrier };
}

export function selectHypothesisOperation(
  kernel: Kernel, scope: SurfaceScope, notations: readonly SurfaceNotationRecord[], operands: readonly Term[], line: number,
  optional = false,
): HypothesisOperation | undefined {
  let facts = expandedLocalFormulas(kernel, scope);
  let found = hypothesisOperations(facts, notations);
  const token = notations[0]!.token;
  if (found.length === 0) {
    // A closed instance such as CommRing(integerRing) supplies the token where
    // no local hypothesis does.
    const closed = closedInstanceFacts(kernel, scope);
    found = hypothesisOperations(closed, notations);
    if (found.length) facts = [...facts, ...closed];
  }
  if (found.length === 0) {
    // With no supplying hypothesis the token falls back to its other
    // declarations, such as the typed `*` of the naturals, when it has any.
    if (optional) return undefined;
    const shapes = [...new Set(notations.map(item => shortName(item.hypothesis!.predicate)))].join(", ");
    throw new SurfaceError(line, `no hypothesis in scope supplies an operation for ${token}; it needs one of ${shapes}`);
  }
  const distinct = (items: readonly HypothesisOperation[]): HypothesisOperation[] =>
    items.filter((item, index) => items.findIndex(other => termEquals(other.operation, item.operation)) === index);
  let operations = distinct(found);
  // A composite already read under any hypothesis-supplied token, a⁻¹ among
  // them, lies in that token's carrier.
  let composites = hypothesisOperations(facts, visibleHypothesisFunctionNotations(kernel, scope, line));
  const inCarrier = (term: Term, carrier: Term): boolean => operandInCarrier(kernel, scope, facts, composites, term, carrier);
  // An operand the local facts place nowhere may be placed by the certified
  // typing rules in the carrier of a structure value an instance supplies,
  // X(R, I, j) in Ring.carrier(polynomialRing(R, I)) by X.mem: that
  // structure's operations join the candidates.
  // A constant counts as an application here: ambientF in the ambient
  // polynomial ring by its membership instance, as X(R, I, j) by X.mem.
  const unplaced = operands.filter(term => term.tag === "app" &&
    !found.some(item => inCarrier(term, item.carrier)));
  const derived = unplaced.flatMap(term => {
    const carrier = instanceCarrierOf(kernel, scope, facts, term, line);
    const structure = carrier?.tag === "app" && carrier.args.length === 1 && projectionOf(kernel, carrier.fn)
      ? carrier.args[0]! : undefined;
    return carrier && structure && !found.some(item => termEquals(item.carrier, carrier)) && structureCandidate(kernel, scope, structure)
      ? structureFactsOfTerm(kernel, scope, structure, facts).map(fact => ({ fact, term, carrier })) : [];
  });
  if (derived.length) {
    facts = [...facts, ...derived.map(item => item.fact), ...derived.map(item => pred("in", item.term, item.carrier))];
    found = hypothesisOperations(facts, notations);
    operations = distinct(found);
    composites = hypothesisOperations(facts, visibleHypothesisFunctionNotations(kernel, scope, line));
  }
  if (operations.length === 1) {
    // The only supplier still does not take an operand a membership fact
    // places in the carrier of another structure: p ∈ Ring.carrier(S)
    // never reads p * q in R.
    const only = operations[0]!;
    // The structure the operation belongs to, R of Ring.mul(R).
    const owner = only.operation.tag === "app" && only.operation.args.length === 1 ? only.operation.args[0]! : undefined;
    // Only when every operand is placed elsewhere: a scalar r • x takes r
    // from the ring of a module whose smul it is, and an operand with no
    // membership fact, M.zero, does not stand in the way.
    const placedElsewhere = (term: Term): boolean => !inCarrier(term, only.carrier) && facts.some(fact =>
      fact.tag === "pred" && fact.pred === "in" && fact.args.length === 2 && termEquals(fact.args[0]!, term) &&
      isStructureCarrier(kernel, fact.args[1]!) && !termEquals((fact.args[1] as Term & { tag: "app" }).args[0]!, owner!));
    const elsewhere = owner && operands.length > 0 && operands.every(placedElsewhere) ? operands[0] : undefined;
    if (!elsewhere) return only;
    // Not optional even when the token has other declarations: an operand
    // in a structure's carrier is not a natural number either.
    const placed = facts.find(fact => fact.tag === "pred" && fact.pred === "in" && termEquals(fact.args[0]!, elsewhere) &&
      isStructureCarrier(kernel, fact.args[1]!)) as Extract<Formula, { readonly tag: "pred" }>;
    throw new SurfaceError(line, `${token} here is ${formatTerm(only.operation)}, on ${formatTerm(only.carrier)}, but ${formatTerm(elsewhere)} lies in ${formatTerm(placed.args[1]!)}; ` +
      "add the hypothesis that supplies that structure's operations, or write the operation by name");
  }
  // An operand selects a supplier when it lies in its carrier; an operand
  // with no evidence either way does not stand in the way.
  const select = (lies: (term: Term, carrier: Term) => boolean): HypothesisOperation[] => {
    const placed = (term: Term): boolean => found.some(item => lies(term, item.carrier));
    return distinct(found.filter(item =>
      operands.some(term => lies(term, item.carrier)) &&
      operands.every(term => !placed(term) || lies(term, item.carrier))));
  };
  const matching = select(inCarrier);
  if (matching.length === 1) return matching[0];
  // A membership fact whose container is a definition unfolding to a
  // candidate's carrier names that candidate: p ∈ algebraCarrier(A) places
  // p in Ring.carrier(Algebra.ring(A)) among equal rings spelled apart.
  const unfolded = select((term, carrier) => memberThroughDefinition(kernel, facts, term, carrier));
  if (unfolded.length === 1) return unfolded[0];
  // With no syntactic evidence, the certified typing rules decide: unit(G)
  // lies in carrier(G) by the closure instance of the group.
  const typed = select((term, carrier) => inCarrier(term, carrier) ||
    Boolean(proveRefinement(kernel, carrier, "in", [term], scope.localFormulas?.() ?? [], [], scopeVisibility(kernel, scope))));
  if (typed.length === 1) return typed[0];
  if (!operands.length) {
    throw new SurfaceError(line, `ambiguous notation ${token}; hypotheses in scope supply ${operations.map(item => formatTerm(item.operation)).join(" and ")}; write the constant by name`);
  }
  throw new SurfaceError(line, `ambiguous notation ${token}; hypotheses in scope supply ${operations.map(item => formatTerm(item.operation)).join(" and ")}, and the operands ${operands.map(term => formatTerm(term)).join(", ")} do not select one; write the operation by name`);
}

/**
 * The operations a theorem's hypotheses supply, for printing its statement
 * and goals with the declared tokens. Two different operations on the same
 * carrier are left unprinted, since the token alone would not tell them apart.
 */
export function displayOperations(
  kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], conclusions: readonly Formula[] = [],
): OperationNotation[] {
  const notations = visibleHypothesisFunctionNotations(kernel, scope, scope.line ?? 0);
  if (!notations.length) return [];
  // A transparent guard among the hypotheses, such as f : G →* H, supplies
  // the operations of the structures it opens to.
  const expanded = facts.flatMap(formula => [formula,
    ...openGuardFact(kernel, { formula, proof: assume(formula) }, scopeVisibility(kernel, scope)).map(item => item.formula)]);
  const opened = [...expanded, ...derivedStructureFacts(kernel, scope, expanded, [], conclusions)];
  const local = hypothesisOperations(opened, notations);
  const found = [...local, ...hypothesisOperations(closedInstanceFacts(kernel, scope), notations)
    .filter(item => !local.some(other => other.notation.token === item.notation.token))];
  return found.flatMap(item => {
    // The infix and prefix `-` of a ring share the token and the carrier
    // and are told apart by their arity, so only one fixity counts as a rival.
    const rivals = found.filter(other => other.notation.token === item.notation.token &&
      other.notation.fixity === item.notation.fixity &&
      termEquals(other.carrier, item.carrier) && !termEquals(other.operation, item.operation));
    if (rivals.length) return [];
    return [{
      operation: item.operation, token: item.notation.token, precedence: item.notation.precedence,
      associativity: item.notation.associativity, call: item.notation.target,
      ...(item.notation.fixity === "postfix" || item.notation.fixity === "prefix" || item.notation.fixity === "constant"
        ? { fixity: item.notation.fixity } : {}),
      ...(item.notation.hypothesis?.structureOperand ? { structure: true as const } : {}),
    }];
  });
}

/**
 * The term a function form supplied by a hypothesis denotes, `ker(f)` for
 * `ringKernel(f, R.carrier, S.zero)` under `f : R →+* S`, or undefined when
 * no hypothesis in scope supplies the name at this arity, so that a declared
 * function of the name is read instead. A parameter named as a pattern
 * variable must be that argument of the hypothesis; among several
 * hypotheses the free arguments choose by lying in the carrier named by
 * `for`, and otherwise the error asks for the function by name.
 */
export function functionNotationApplication(
  kernel: Kernel, scope: SurfaceScope, name: string, args: readonly Term[], line: number, loose = false,
): Term | undefined {
  const candidates = visibleInfixNotationGroups(kernel, scope, line, "function", "function").get(name)
    ?.filter(item => item.hypothesis?.parameters?.length === args.length);
  if (!candidates?.length) return undefined;
  const local = [...expandedLocalFormulas(kernel, scope), ...binderAssumptions([...(scope.binderTypes?.values() ?? [])])];
  const facts = [...local, ...closedInstanceFacts(kernel, scope)];
  const found: { readonly term: Term; readonly carrier?: Term }[] = [];
  for (const notation of candidates) {
    const pattern = notation.hypothesis!;
    for (const fact of facts) {
      if (fact.tag !== "pred" || fact.pred !== pattern.predicate || fact.args.length !== pattern.arity) continue;
      const instantiated = functionNotationTemplate(pattern, fact, args);
      if (!instantiated) continue;
      const carrier = pattern.carriers[0] ? instantiatePattern(pattern.carriers[0], pattern, fact) : undefined;
      if (!found.some(item => termEquals(item.term, instantiated))) found.push({ term: instantiated, ...(carrier ? { carrier } : {}) });
    }
  }
  // A compound argument, det(A * B), takes the structure from a hypothesis
  // about a term inside it, Matrix(A, R, n, n), as the operation A * B
  // itself does: the other parameters of that hypothesis, R and n, are
  // the argument's.
  if (found.length === 0 && loose) {
    for (const notation of candidates) {
      const pattern = notation.hypothesis!;
      for (const fact of facts) {
        if (fact.tag !== "pred" || fact.pred !== pattern.predicate || fact.args.length !== pattern.arity) continue;
        const instantiated = functionNotationTemplate(pattern, fact, args, true);
        if (!instantiated) continue;
        if (!found.some(item => termEquals(item.term, instantiated))) found.push({ term: instantiated });
      }
    }
    if (found.length !== 1) return undefined;
  }
  if (found.length === 0) return undefined;
  if (found.length === 1) return found[0]!.term;
  const composites = hypothesisOperations(facts, visibleHypothesisFunctionNotations(kernel, scope, line));
  const placed = found.filter(item => item.carrier &&
    args.some(argument => operandInCarrier(kernel, scope, facts, composites, argument, item.carrier!)));
  if (placed.length === 1) return placed[0]!.term;
  throw new SurfaceError(line, `ambiguous notation ${name}(${args.map(argument => formatTerm(argument)).join(", ")}); hypotheses in scope supply ${found.map(item => formatTerm(item.term)).join(" and ")}; write the function by name`);
}

/** Whether `sought` occurs as a proper subterm of `term`. */
export function termOccursIn(term: Term, sought: Term): boolean {
  return term.tag === "app" && term.args.some(argument => termEquals(argument, sought) || termOccursIn(argument, sought));
}

/**
 * The template of a function form at a hypothesis and the written
 * arguments, or undefined when an argument tied to a pattern variable is
 * not that argument of the hypothesis. With no arguments given, the free
 * parameters stay as the holes `$argument0`, `$argument1`, … for printing.
 */
export function functionNotationTemplate(
  pattern: HypothesisPattern, fact: Extract<Formula, { readonly tag: "pred" }>, args?: readonly Term[], inside = false,
): Term | undefined {
  let term = pattern.output!;
  for (const [index, parameter] of pattern.parameters!.entries()) {
    const position = pattern.names.indexOf(parameter);
    if (position >= 0) {
      // Loosely, the hypothesis's term need only occur inside the argument,
      // which then stands in its place.
      if (args && inside && args[index]!.tag === "app" && termOccursIn(args[index]!, fact.args[position]!)) {
        term = substituteTerm(term, parameter, v(`$argument${index}`));
        continue;
      }
      if (args && !termEquals(fact.args[position]!, args[index]!)) return undefined;
    } else term = substituteTerm(term, parameter, v(`$argument${index}`));
  }
  term = instantiatePattern(term, pattern, fact);
  if (args) pattern.parameters!.forEach((_, index) => { term = substituteTerm(term, `$argument${index}`, args[index]!); });
  return term;
}

/**
 * The function forms the hypotheses in scope supply, for printing a
 * statement or goal: the template at each hypothesis with the free
 * parameters as holes, so that `ringKernel(f, R.carrier, S.zero)` prints as
 * `ker(f)` under `f : R →+* S`. Two hypotheses that would print different
 * terms the same way, with no carrier to tell their arguments apart, leave
 * the token unprinted.
 */
export function displayFunctions(kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[]): FunctionNotation[] {
  const notations = [...visibleInfixNotationGroups(kernel, scope, scope.line ?? 0, "function", "function").values()].flat();
  if (!notations.length) return [];
  const opened = facts.flatMap(formula => [formula,
    ...openGuardFact(kernel, { formula, proof: assume(formula) }, scopeVisibility(kernel, scope)).map(item => item.formula)]);
  const all = [...opened, ...closedInstanceFacts(kernel, scope)];
  const found: (FunctionNotation & { readonly carrier?: Term })[] = [];
  for (const notation of notations) {
    const pattern = notation.hypothesis!;
    for (const fact of all) {
      if (fact.tag !== "pred" || fact.pred !== pattern.predicate || fact.args.length !== pattern.arity) continue;
      const template = functionNotationTemplate(pattern, fact)!;
      const holes = pattern.parameters!.map(parameter => {
        const position = pattern.names.indexOf(parameter);
        return position >= 0 ? fact.args[position]! : undefined;
      });
      const carrier = pattern.carriers[0] ? instantiatePattern(pattern.carriers[0], pattern, fact) : undefined;
      if (!found.some(item => item.token === notation.token && termEquals(item.template, template))) {
        found.push({ token: notation.token, template, arguments: holes, ...(carrier ? { carrier } : {}) });
      }
    }
  }
  const sameArguments = (left: FunctionNotation, right: FunctionNotation): boolean =>
    left.arguments.length === right.arguments.length && left.arguments.every((term, index) => {
      const other = right.arguments[index];
      return (term === undefined) === (other === undefined) && (term === undefined || termEquals(term, other!));
    });
  return found.filter(item => item.carrier || !found.some(other => other !== item && other.token === item.token &&
    !other.carrier && sameArguments(item, other))).map(({ token, template, arguments: holes }) => ({ token, template, arguments: holes }));
}

/**
 * The closed facts the visible instances assert outright, `CommRing(integerRing)`
 * for a declared `integerRing : Set := Ring.mk(…)`: a hypothesis notation whose
 * token no local hypothesis supplies falls back to these, so `x + y` on
 * members of `integerRing.carrier` is the addition of that ring.
 */
export function closedInstanceFacts(kernel: Kernel, scope: SurfaceScope): Formula[] {
  // The closed facts change only as instances are admitted, so they are
  // remembered per scope until the kernel grows.
  let cache = closedInstanceFactsCache.get(kernel);
  if (!cache) { cache = new Map(); closedInstanceFactsCache.set(kernel, cache); }
  const key = `${kernel.theorems.size}\u0000${scopeVisibilityKey(scope)}`;
  const cached = cache.get(key);
  if (cached) return cached;
  const result: Formula[] = [];
  for (const name of visibleInstanceNames(kernel, scope)) {
    const statement = kernel.theorems.get(name);
    if (statement?.tag === "pred" && freeFormulaVariables(statement).size === 0) result.push(statement);
  }
  if (cache.size > 64) cache.clear();
  cache.set(key, result);
  return result;
}

export const closedInstanceFactsCache = new WeakMap<Kernel, Map<string, Formula[]>>();

/** The infix, postfix, and prefix function notations in scope that a hypothesis supplies. */
export function visibleHypothesisFunctionNotations(kernel: Kernel, scope: SurfaceScope, line: number): SurfaceNotationRecord[] {
  return (["infix", "postfix", "prefix", "constant"] as const).flatMap(fixity =>
    [...visibleInfixNotationGroups(kernel, scope, line, "function", fixity).values()].flat()
      .filter(item => item.hypothesis?.output));
}

/**
 * The notations in scope whose hypothesis names one carrier: the operations
 * and the infix predicates, `a ≤ b` under an order, so that a binder
 * `(a : P)` reads its carrier off either.
 */
export function visibleHypothesisCarrierNotations(kernel: Kernel, scope: SurfaceScope, line: number): SurfaceNotationRecord[] {
  return [
    // A form whose left operand is the structure itself names no carrier.
    ...visibleHypothesisFunctionNotations(kernel, scope, line).filter(item => !item.hypothesis?.structureOperand),
    ...[...visibleInfixNotationGroups(kernel, scope, line, "predicate").values()].flat()
      .filter(item => item.hypothesis?.fixed),
  ];
}

/** The hypotheses of a closed theorem statement: the antecedents under its quantifier prefix. */
export function statementHypotheses(statement: Formula): Formula[] {
  let formula = statement;
  while (formula.tag === "forall") formula = formula.body;
  const result: Formula[] = [];
  while (formula.tag === "imp") {
    result.push(formula.left);
    formula = formula.right;
  }
  return result;
}

/**
 * Whether a term is placed in a ring's carrier by its shape or a fact: the
 * ring's constants and numerals, the value of one of its operations, the
 * value of a map into the carrier, or a membership fact.
 */
export function ringMember(term: Term, ring: RingNotation, facts: readonly Formula[]): boolean {
  if (termEquals(term, ring.zero) || termEquals(term, ring.one) || ringNumeralValue(term, ring) !== undefined) return true;
  if (term.tag === "app" && ((term.fn === ring.call1 && termEquals(term.args[0]!, ring.neg)) ||
      (term.fn === ring.call2 && (termEquals(term.args[0]!, ring.add) || termEquals(term.args[0]!, ring.mul))))) return true;
  if (term.tag === "app" && term.fn.split(".").at(-1) === "apply" && term.args.length === 2 &&
      facts.some(fact => fact.tag === "pred" &&
        ((fact.pred.endsWith(".IsRingHom") && fact.args.length === 13 && termEquals(fact.args[7]!, ring.carrier)) ||
         (fact.pred.endsWith(".FunctionBetween") && fact.args.length === 3 && termEquals(fact.args[2]!, ring.carrier))) &&
        termEquals(fact.args[0]!, term.args[0]!))) return true;
  return facts.some(fact => fact.tag === "pred" && fact.pred === "in" &&
    termEquals(fact.args[0]!, term) && termEquals(fact.args[1]!, ring.carrier));
}

/**
 * A bare literal read as a ring numeral is rejected as the operand of a
 * comparison whose other operand is placed in no ring and in no sort:
 * `2 ≤ f(x)` with `f(x)` placed nowhere would compare the ring's two with
 * a set under the natural order, and `1 ≤ n` under `Nat(n)` has already
 * taken the natural literal. The error names both readings.
 */
export function rejectUnplacedRingComparison(
  kernel: Kernel, scope: SurfaceScope, left: Term, right: Term, token: string, line: number,
): void {
  const rings = scope.rings ?? [];
  if (!rings.length) return;
  const leftBare = bareRingNumerals.has(left);
  if (leftBare === bareRingNumerals.has(right)) return;
  const numeral = leftBare ? left : right;
  const other = leftBare ? right : left;
  if (naturalValue(other) !== undefined) return;
  const facts = scope.localFormulas?.() ?? [];
  for (const ring of rings) {
    if (ringMember(other, ring, facts)) return;
    const sort = carrierSortName(kernel, scope, ring.carrier);
    if (sort && placementSorts(kernel, scope, other, [sort]).length) return;
  }
  const ring = rings.find(item => ringMember(numeral, item, [])) ?? rings[0]!;
  const value = bareRingNumerals.get(numeral)!.toString();
  const otherText = formatTerm(other, { reparse: true });
  const written = (literal: string): string => leftBare ? `${literal} ${token} ${otherText}` : `${otherText} ${token} ${literal}`;
  throw new SurfaceError(line,
    `cannot read ${written(value)}: ${value} is the numeral of the ring ${ring.name} and ${otherText} is placed in no ring ` +
    `and in no sort; write ${written(`(${value}:N)`)} for the natural order, or ${written(`${ring.name}[${value}]`)} ` +
    `to compare the ring's numeral, or place ${otherText} by a fact, a typing rule, or an instance`);
}

/**
 * The ring among several in scope whose carrier the operands are placed
 * in, as selectRing reads it, or undefined when none or several are. A
 * fact or a ring numeral decides first, then the operands' sorts by their
 * syntax, and only then their placement by a datatype constructor, a
 * typing rule found by the head of the function they apply, a membership
 * fact, or a local equation, so that `complexRe(z) + 1` is the real sum
 * by `complexRe(z) ∈ ℝ` under `z ∈ ℂ`.
 */
export function placedRing(kernel: Kernel, scope: SurfaceScope, operands: readonly Term[]): RingNotation | undefined {
  const rings = scope.rings ?? [];
  if (rings.length === 1) return rings[0]!;
  const facts = scope.localFormulas?.() ?? [];
  const inRing = (term: Term, ring: RingNotation): boolean => ringMember(term, ring, facts);
  const candidates = rings.filter(ring => operands.every(term => naturalValue(term) !== undefined || inRing(term, ring)));
  if (candidates.length === 1) return candidates[0]!;
  if (candidates.length) return undefined;
  const placed = operands.filter(term => naturalValue(term) === undefined);
  if (!placed.length) return undefined;
  const sorts = rings.map(ring => carrierSortName(kernel, scope, ring.carrier));
  const sorted = rings.filter((_, index) => sorts[index] !== undefined &&
    placed.every(term => termTypeNames(kernel, term, scope).has(sorts[index]!)));
  if (sorted.length === 1) return sorted[0]!;
  if (sorted.length) return undefined;
  // A graph's value is placed by its codomain or a fact, never by a rule
  // about apply(f, x), whose premise on the graph is not checked here.
  const graphValue = (term: Term): boolean => term.tag === "app" && term.args.length === 2 && shortName(term.fn) === "apply";
  const ruled = rings.filter((_, index) => sorts[index] !== undefined &&
    placed.every(term => placementSorts(kernel, scope, term, [sorts[index]!], true, true, !graphValue(term)).length > 0));
  return ruled.length === 1 ? ruled[0] : undefined;
}

/**
 * The ring notation an operation reads under: the one in scope, or among
 * several the one whose carrier the operands are placed in by a fact or
 * a numeral, else by their sorts, `-b` under `(b : Real)` being the
 * negation of the ring whose carrier is ℝ. The written expression names
 * the spelling that settles a genuine ambiguity.
 */
export function selectRing(
  kernel: Kernel, scope: SurfaceScope, operands: readonly Term[], line: number, written: () => string,
): RingNotation {
  const ring = placedRing(kernel, scope, operands);
  if (ring) return ring;
  const rings = scope.rings ?? [];
  const text = written();
  throw new SurfaceError(line,
    `ambiguous ring notation in ${text}: the rings ${rings.map(r => r.name).join(" and ")} are in scope and ` +
    `no fact or sort places the operands in one carrier; write ${rings.map(r => `${r.name}[${text}]`).join(" or ")} to select one`);
}


/** A declared function whose short name is within two edits of a misspelt one. */
export function nearestFunctionName(kernel: Kernel, written: string): string | undefined {
  return nearestName(kernel.functions.keys(), written);
}

/** The declared name within edit distance two of a misspelt one, by its last segment. */
export function nearestName(names: Iterable<string>, written_: string): string | undefined {
  const target = written_.split(".").at(-1)!;
  const distance = (a: string, b: string): number => {
    if (Math.abs(a.length - b.length) > 2) return 3;
    let previous = Array.from({ length: b.length + 1 }, (_, i) => i);
    for (let i = 1; i <= a.length; i++) {
      const current = [i];
      for (let j = 1; j <= b.length; j++) {
        current[j] = Math.min(previous[j]! + 1, current[j - 1]! + 1, previous[j - 1]! + (a[i - 1] === b[j - 1] ? 0 : 1));
      }
      previous = current;
    }
    return previous[b.length]!;
  };
  // A misspelling is within edit distance two of the last segment; a wrong
  // choice of words, `mul.right_one` for `mul_one`, is a declared name all
  // of whose words occur in what was written.
  const words = (name: string): string[] => name.split(/[._]/u).filter(Boolean);
  const writtenWords = words(written_);
  const written = new Set(writtenWords);
  let best: { name: string; score: number } | undefined;
  for (const name of names) {
    // A lifted lambda or set-builder, and its laws, are never a suggestion:
    // they are written as the lambda or set-builder itself.
    const head = name.split(".")[0]!;
    if (isLiftedSymbol(head) || isLiftedSeparation(head)) continue;
    const short = name.split(".").at(-1)!;
    const edits = distance(short, target);
    const own = words(short);
    // Among names made of the written words, one that keeps their order
    // (`mul_one` for `mul.right_one`, not `one_mul`) is the likelier.
    const ordered = own.map(word => writtenWords.indexOf(word)).every((position, index, all) => position >= 0 && (index === 0 || position > all[index - 1]!));
    const covered = own.length >= 2 && own.every(word => written.has(word)) ? (ordered ? 2.5 : 3) - own.length / 10 : 9;
    const score = Math.min(edits > 0 && edits <= 2 ? edits : 9, covered);
    if (score < 9 && (!best || score < best.score)) best = { name: short, score };
  }
  return best?.name;
}

/** The sorts an expression annotation names: (2:R), (0:N), (-1:Z), (1:Q), and their full and glyph spellings. */
export const ANNOTATION_TYPE_NAMES: Readonly<Record<string, string>> = Object.freeze({
  R: "Real", Real: "Real", "ℝ": "Real",
  N: "Nat", Nat: "Nat", "ℕ": "Nat",
  Z: "Integer", Integer: "Integer", "ℤ": "Integer",
  Q: "Rational", Rational: "Rational", "ℚ": "Rational",
});

/** The sorts an annotation can name, by short name. */
export const ANNOTATION_SORTS: ReadonlySet<string> = new Set(Object.values(ANNOTATION_TYPE_NAMES));

/** The number sorts an annotation can name that are declared in scope, by full name. */
export function annotationSorts(kernel: Kernel, scope: SurfaceScope): string[] {
  return [...ANNOTATION_SORTS].flatMap(name => {
    const resolved = resolveOptional(name, scope, candidate => kernel.predicates.get(candidate) === 1);
    return resolved ? [resolved] : [];
  });
}

/** The one-letter annotation label of a sort, Z for Integer, or its short name when it has none. */
export function annotationLabel(type: string): string {
  const short = type.split(".").at(-1)!;
  return Object.entries(ANNOTATION_TYPE_NAMES).find(([label, name]) => name === short && label.length === 1)?.[0] ?? short;
}

/**
 * The sort of the annotation that spans the whole text of the term the
 * last call of parseTerm read, `Real` for `(x:R)`, or undefined; read by
 * the caller right after the call returns.
 */

/** A carrier projection of a structure, Ring.carrier(S) or G.carrier. */
function isStructureCarrier(kernel: Kernel, term: Term): boolean {
  return term.tag === "app" && term.args.length === 1 && projectionOf(kernel, term.fn) !== undefined && shortName(term.fn) === "carrier";
}

/**
 * An equation or disequation between a bare numeral and a term placed in
 * the carrier of a structure whose + a hypothesis supplies reads the
 * numeral in that structure, as `x + 0` does: `x ≠ 0` with x : R is
 * x ≠ R.zero, never x ≠ ∅. Operands of any other kind are returned as given.
 */
export function harmonizeStructureNumerals(
  kernel: Kernel, scope: SurfaceScope, line: number, left: Term, right: Term,
): [Term, Term] {
  const numeral = (term: Term): boolean => term.tag === "nat" && naturalValue(term) !== undefined;
  if (numeral(left) === numeral(right)) return [left, right];
  const [term, literal] = numeral(right) ? [left, right] : [right, left];
  if (term.tag === "nat") return [left, right];
  const plus = (visibleInfixNotationGroups(kernel, scope, line, "function").get("+") ?? []).filter(item => item.hypothesis);
  if (!plus.length) return [left, right];
  let operation: HypothesisOperation | undefined;
  try { operation = selectHypothesisOperation(kernel, scope, plus, [term], line, true); }
  catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
  }
  const facts = expandedLocalFormulas(kernel, scope);
  const composites = hypothesisOperations(facts, visibleHypothesisFunctionNotations(kernel, scope, line));
  if (!operation || !operandInCarrier(kernel, scope, facts, composites, term, operation.carrier)) {
    // No fact places the term: the typing rules may, eval(R, p, a) ∈ R by
    // an instance, and the structure of that carrier supplies its +.
    operation = undefined;
    const carrier = term.tag === "app" ? instanceCarrierOf(kernel, scope, facts, term, line) : undefined;
    const structure = carrier?.tag === "app" && carrier.args.length === 1 && projectionOf(kernel, carrier.fn) ? carrier.args[0]! : undefined;
    if (carrier && structure) {
      const supplied = distinctOperations(hypothesisOperations([...facts, ...structureFactsOfTerm(kernel, scope, structure, facts)], plus)
        .filter(item => termEquals(item.carrier, carrier)));
      if (supplied.length === 1) operation = supplied[0];
    }
  }
  if (!operation) return [left, right];
  const read = structureNumeral(kernel, scope, line, operation, literal);
  return numeral(right) ? [left, read] : [read, right];
}

/** The operations of a list, each once. */
function distinctOperations(items: readonly HypothesisOperation[]): HypothesisOperation[] {
  return items.filter((item, index) => items.findIndex(other => termEquals(other.operation, item.operation)) === index);
}
