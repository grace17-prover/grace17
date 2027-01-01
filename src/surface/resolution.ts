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
import { SurfaceError, codedError } from "./errors.ts";
import type { SurfaceEnvironment, SurfaceNotationRecord, SurfaceScope } from "./types.ts";
import { resolutionIndex, surfaceEnvironments, surfaceState, surfaceVisibilityCaches } from "./state.ts";
import type { SurfaceVisibilityCache } from "./state.ts";
import { QUALIFIED_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import { registrationTables } from "./registrations.ts";
import { definitionProperty } from "./proof-expressions.ts";
import { nearestName } from "./hypothesis-notation.ts";

export function resolveRules(kernel: Kernel, names: readonly string[], line: number, scope: SurfaceScope): Proof[] {
  const rules: Proof[] = [];
  for (const rawName of names) {
    const notationTarget = visibleInfixNotations(kernel, scope, line).get(rawName)?.target;
    const name = notationTarget ?? resolveOptional(surfaceSymbol(rawName), scope, candidate =>
      kernel.definitions.has(candidate) || kernel.theorems.has(candidate) || kernel.axioms.has(candidate) ||
      Boolean(definitionProperty(kernel, candidate)), true);
    if (!name) {
      const nearest = nearestName([...kernel.theorems.keys(), ...kernel.definitions.keys()], rawName);
      throw codedError(line, "unknown-rule", `unknown rule ${rawName}${nearest ? `; did you mean ${nearest}?` : ""}`);
    }
    const property = definitionProperty(kernel, name);
    if (!kernel.definitions.has(name) && !kernel.theorems.has(name) && !kernel.axioms.has(name) && property) {
      rules.push(definition(property.definition, property.property));
      continue;
    }
    const record = kernel.definitions.get(name);
    const recursive = record ? registrationTables(kernel, scope).equations.get(name) : undefined;
    if (recursive) {
      rules.push(...recursive);
      continue;
    }
    if (record) {
      const equations = [...record.properties.keys()].filter(key => key.startsWith("equation.")).sort();
      if (equations.length === 0) rules.push(preferredDefinitionProof(name, record));
      else equations.forEach(property => rules.push(definition(name, property)));
    } else if (kernel.theorems.has(name)) {
      rules.push(theorem(name));
    } else if (kernel.axioms.has(name)) {
      rules.push(axiom(name));
    } else {
      throw codedError(line, "unknown-rule", `unknown rule ${name}`);
    }
  }
  return rules;
}

/** Small, predictable mathematical simp prelude; absent library rules are skipped. */
/**
 * Lemmas for ground reasoning: every visible membership characterization
 * (theorems and definition properties named `membership`) and the Subset
 * definition. They are instantiated only where the problem's atoms match.
 */
export interface GroundRuleCache { theoremsScanned: number; definitionsScanned: number; readonly membership: Proof[]; readonly subset: Proof[] }
export const groundRuleCaches = new WeakMap<Kernel, Map<string, GroundRuleCache>>();
export function defaultGroundRules(kernel: Kernel, line: number, scope: SurfaceScope): Proof[] {
  // The scan is incremental per scope: only declarations admitted since the
  // last call are examined, and visibility is resolved only for the
  // membership rules among them.
  const key = `${scope.moduleName ?? ""}:${scope.imports.join(",")}`;
  let cache = groundRuleCaches.get(kernel);
  if (!cache) { cache = new Map(); groundRuleCaches.set(kernel, cache); }
  let entry = cache.get(key);
  if (!entry) {
    const subset: Proof[] = [];
    try { subset.push(...resolveRules(kernel, ["Subset"], line, scope)); }
    catch (error) { if (!(error instanceof SurfaceError)) throw error; }
    entry = { theoremsScanned: 0, definitionsScanned: 0, membership: [], subset };
    cache.set(key, entry);
  }
  if (entry.theoremsScanned < kernel.theorems.size) {
    let index = 0;
    for (const name of kernel.theorems.keys()) {
      if (index++ < entry.theoremsScanned) continue;
      if (name.endsWith(".membership") && visibleDeclaration(name, scope)) entry.membership.push(theorem(name));
    }
    entry.theoremsScanned = kernel.theorems.size;
  }
  if (entry.definitionsScanned < kernel.definitions.size) {
    let index = 0;
    for (const [name, record] of kernel.definitions) {
      if (index++ < entry.definitionsScanned) continue;
      if (record.properties.has("membership") && visibleDeclaration(name, scope)) entry.membership.push(definition(name, "membership"));
    }
    entry.definitionsScanned = kernel.definitions.size;
  }
  return [...entry.membership, ...entry.subset];
}

/** The Subset definition, so a subset goal unfolds to its pointwise form by itself. */
export function defaultSettleRules(kernel: Kernel, line: number, scope: SurfaceScope): Proof[] {
  try { return resolveRules(kernel, ["Subset"], line, scope); }
  catch (error) {
    if (error instanceof SurfaceError && error.code === "unknown-rule") return [];
    throw error;
  }
}

/**
 * The default rewrite set of `simp`: the rules the `register simp`
 * declarations in scope name, the membership laws of the library's set
 * operations among them, indexed once per visibility by `registrationTables`.
 */
export function defaultSimpRules(kernel: Kernel, scope: SurfaceScope, mentioned: readonly Formula[] = []): readonly Proof[] {
  const lambdas = lambdaValueRules(kernel, mentioned);
  return lambdas.length ? [...registrationTables(kernel, scope).simp, ...lambdas] : registrationTables(kernel, scope).simp;
}


/**
 * β for the lambdas the formulas mention: each lifted lambda's value law,
 * t ∈ A → (x ∈ A ↦ e)(t) = e[t], joins the rewrite set only where its
 * lambda occurs, so the set does not grow with the library's lambdas.
 */
export function lambdaValueRules(kernel: Kernel, formulas: readonly Formula[]): Proof[] {
  const names = new Set<string>();
  const separations = new Set<string>();
  const visitTerm = (term: Term): void => {
    if (term.tag !== "app") return;
    if (isLiftedSymbol(term.fn)) names.add(term.fn);
    else if (isLiftedSeparation(term.fn)) separations.add(term.fn);
    term.args.forEach(visitTerm);
  };
  const visit = (formula: Formula): void => {
    switch (formula.tag) {
      case "bottom": return;
      case "eq": visitTerm(formula.left); visitTerm(formula.right); return;
      case "pred": formula.args.forEach(visitTerm); return;
      case "forall": case "exists": visit(formula.body); return;
      default: visit(formula.left); visit(formula.right);
    }
  };
  formulas.forEach(visit);
  // An inline set-builder is notation, not an abstraction the reader
  // named, so its membership law joins too: x ∈ {y ∈ A | P(y)} opens to
  // x ∈ A ∧ P(x). A named definition opens only when simp is given it.
  return [
    ...[...names].filter(name => kernel.theorems.has(`${name}.value`)).map(name => theorem(`${name}.value`)),
    ...[...separations].filter(name => kernel.definitions.get(name)?.properties.has("membership")).map(name => definition(name, "membership")),
  ];
}

export function preferredDefinitionProof(name: string, record: DefinitionRecord): Proof {
  if (record.properties.has("equation")) return definition(name);
  if (record.properties.has("membership")) return definition(name, "membership");
  const property = record.properties.keys().next().value as string | undefined;
  if (!property) throw new Error(`definition ${name} has no properties`);
  return definition(name, property);
}

/**
 * The canonical name of a declaration. A function or predicate declared
 * again in the same module at another arity, `Compact(X)` beside
 * `Compact(X, A)`, lives under the namespace `arityN` of its module, which
 * the name index treats as open wherever the module is, so written names
 * resolve by arity as they do across modules and print as the plain name.
 */
export function qualifyDeclaration(
  name: string, scope: SurfaceScope, overload?: { readonly kernel: Kernel; readonly kind: "function" | "predicate"; readonly arity: number },
): string {
  let qualified = [...scope.namespaces, name].filter(Boolean).join(".");
  if (overload && !name.includes(".")) {
    const declared = overload.kind === "predicate" ? overload.kernel.predicates.get(qualified) : overload.kernel.functions.get(qualified);
    if (declared !== undefined && declared !== overload.arity && scope.resolution?.owners.get(qualified) === scope.moduleName) {
      qualified = [...scope.namespaces, `arity${overload.arity}`, name].filter(Boolean).join(".");
    }
  }
  const owner = scope.resolution?.owners.get(qualified);
  if (owner && owner !== scope.moduleName)
    throw new SurfaceError(scope.line ?? 1, `duplicate declaration ${qualified}; already provided by module ${owner}`);
  scope.resolution?.register(qualified, scope.moduleName);
  return qualified;
}

export function resolutionCandidates(name: string, scope: SurfaceScope): string[] {
  const candidates: string[] = [];
  for (let length = scope.namespaces.length; length > 0; length--)
    candidates.push(`${scope.namespaces.slice(0, length).join(".")}.${name}`);
  candidates.push(...scope.opens.map(opened => `${opened}.${name}`), name);
  return [...new Set(candidates)];
}

/** Every `private` declaration loaded in this process, by name, with its module. */
export const privateDeclarations = new Map<string, string>();

/** Whether a private declaration hides the name from the scope: its module is another. */
export function hiddenPrivate(name: string, moduleName: string | undefined): boolean {
  const owner = privateDeclarations.get(name);
  return owner !== undefined && owner !== moduleName;
}

export function visibleDeclaration(name: string, scope: SurfaceScope): boolean {
  if (hiddenPrivate(name, scope.moduleName)) return false;
  const owner = scope.resolution?.owner(name);
  return !owner || owner === scope.moduleName || Boolean(scope.visibleModules?.has(owner));
}

/** The predicate and function symbols a formula mentions. */
export function formulaSymbols(formula: Formula, into = new Set<string>()): Set<string> {
  const visitTerm = (term: Term): void => {
    if (term.tag !== "app") return;
    into.add(term.fn);
    term.args.forEach(visitTerm);
  };
  switch (formula.tag) {
    case "bottom": return into;
    case "eq": visitTerm(formula.left); visitTerm(formula.right); return into;
    case "pred": into.add(formula.pred); formula.args.forEach(visitTerm); return into;
    case "imp": case "and": case "or": case "iff": formulaSymbols(formula.left, into); return formulaSymbols(formula.right, into);
    case "forall": case "exists": return formulaSymbols(formula.body, into);
  }
}

export function resolveOptional(
  name: string, scope: SurfaceScope, exists: (candidate: string) => boolean, affinity = false,
): string | undefined {
  // `_root_.Grace.Cumulus.Set.Classes.MemberOf.equation` names a declaration
  // by its full name, however the namespaces and imports stand; the search
  // tactics spell a result this way when no shorter name reaches it.
  if (name.startsWith("_root_.")) {
    const absolute = name.slice("_root_.".length);
    return exists(absolute) ? absolute : undefined;
  }
  const index = scope.resolution ?? new NameResolutionIndex();
  try {
    return index.resolve(name, scope.namespaces, scope.opens, exists,
      candidate => visibleDeclaration(candidate, scope));
  } catch (error) {
    if (error instanceof AmbiguousNameError) {
      // Among declarations sharing a short name, as the six-place Ring over
      // separate pieces and the Ring structure's predicate, the one the goal
      // or a local fact mentions is meant: `unfold Ring` on `Ring(P)`.
      const mentioned = new Set<string>();
      const goal = scope.goal?.();
      if (goal) formulaSymbols(goal, mentioned);
      // The goal decides first, so `unfold Compact` on `Compact(X)` means the
      // one-place predicate although a local fact mentions the two-place one.
      const inGoal = error.candidates.filter(candidate => mentioned.has(candidate));
      if (inGoal.length === 1) return inGoal[0];
      for (const formula of scope.localFormulas?.() ?? []) formulaSymbols(formula, mentioned);
      const present = error.candidates.filter(candidate => mentioned.has(candidate));
      if (present.length === 1) return present[0];
      // Failing that, a definition to unfold or rewrite with is the one
      // declared in a module the goal or a local fact already draws on:
      // `simp [MaximalIdeal, ProperIdeal]` under a six-place MaximalIdeal
      // means the six-place ProperIdeal beside it.
      if (affinity) {
        const owners = new Set([...mentioned].map(symbol => index.owner(symbol)).filter(owner => owner !== undefined));
        const neighbours = error.candidates.filter(candidate => owners.has(index.owner(candidate)));
        if (neighbours.length === 1) return neighbours[0];
      }
      const candidates = error.candidates.map(candidate => {
        const owner = index.owner(candidate);
        return owner ? `${candidate} (module ${owner})` : candidate;
      });
      throw codedError(scope.line ?? 1, "ambiguous-name", `ambiguous name ${name}; qualify one of: ${candidates.join(", ")}`);
    }
    throw error;
  }
}

export function visibleInstanceNames(kernel: Kernel, scope: SurfaceScope): ReadonlySet<string> {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return new Set();
  const cache = surfaceVisibilityCache(kernel, environment);
  const key = scopeVisibilityKey(scope);
  const cached = cache.instances.get(key);
  if (cached) return cached;
  const reachable = reachableImports(cache, environment, scope);
  const result = new Set(environment.instances.filter(item =>
    item.module === undefined || item.module === scope.moduleName || reachable.has(item.module)).map(item => item.name));
  cache.instances.set(key, result);
  return result;
}

/**
 * What the refinement prover and the guard registry may consult from a
 * scope: the typing rules of the declarations the scope sees and the guard
 * predicates its visible notations registered, by the rule that governs
 * names and instances. A kernel without a surface environment sees everything.
 */
export function scopeVisibility(kernel: Kernel, scope: SurfaceScope): ScopeVisibility | undefined {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return undefined;
  const cache = surfaceVisibilityCache(kernel, environment);
  const key = scopeVisibilityKey(scope);
  const cached = cache.visibility.get(key);
  if (cached) return cached;
  const reachable = reachableImports(cache, environment, scope);
  const resolution = resolutionIndex(environment);
  const moduleName = scope.moduleName;
  const visibleModule = (module: string | undefined): boolean =>
    module === undefined || module === moduleName || reachable.has(module);
  const declarations = new Map<string, boolean>();
  const result: ScopeVisibility = {
    module: visibleModule,
    declaration: name => {
      let visible = declarations.get(name);
      if (visible === undefined) {
        visible = !hiddenPrivate(name, moduleName) && visibleModule(declarationOwner(resolution, name));
        declarations.set(name, visible);
      }
      return visible;
    },
  };
  cache.visibility.set(key, result);
  return result;
}

export function visibleInfixNotationGroups(
  kernel: Kernel, scope: SurfaceScope, line: number, kind?: "function" | "predicate",
  fixity: "infix" | "prefix" | "postfix" | "numeral" | "alias" | "binder" | "mixfix" | "constant" | "function" | "sequence" | "coercion" | "scoped" = "infix",
): ReadonlyMap<string, readonly SurfaceNotationRecord[]> {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return new Map();
  const cache = surfaceVisibilityCache(kernel, environment);
  const cacheKey = `${scopeVisibilityKey(scope)}\u0000${kind ?? "*"}\u0000${fixity}`;
  const cached = cache.notationGroups.get(cacheKey);
  if (cached) return cached;
  const reachable = reachableImports(cache, environment, scope);
  const visible = environment.notations.filter(item =>
    (!kind || item.kind === kind) &&
    (fixity === "infix" ? item.fixity === undefined : item.fixity === fixity) &&
    (item.module === undefined || item.module === scope.moduleName || reachable.has(item.module)));
  const result = new Map<string, readonly SurfaceNotationRecord[]>();
  for (const token of new Set(visible.map(item => item.token))) {
    const candidates = visible.filter(item => item.token === token);
    const local = candidates.filter(item => item.module !== undefined && item.module === scope.moduleName);
    const imported = candidates.filter(item => item.module !== undefined && reachable.has(item.module));
    const fallback = candidates.filter(item => item.module === undefined);
    let selected = local.length ? local : imported.length ? imported : fallback;
    // Typed overloads and hypothesis shapes of one token accumulate across
    // modules: each declaration names a distinct operand type or hypothesis.
    // A binder is chosen by the sort of its body when the term is read, the
    // real ∑ for a real body and the ring ∑ for a body in a ring's carrier,
    // so binder declarations overload one another.
    const overloadable = (item: SurfaceNotationRecord): boolean =>
      notationIsTyped(item) || item.hypothesis !== undefined || item.fixity === "binder";
    // A form whose left operand is the structure itself, G ⧸ N, never
    // shadows the declarations it falls back to, so the set quotient A ⧸ r
    // keeps its meaning in the module that declares it.
    const shadowing = local.some(item => !item.hypothesis?.structureOperand);
    if (local.length && (!shadowing || (local.every(overloadable) && imported.every(overloadable)))) {
      selected = [...local, ...imported, ...(shadowing ? [] : fallback)];
    }
    const unique = selected.filter((item, index) => selected.findIndex(other =>
      other.precedence === item.precedence && other.associativity === item.associativity && other.kind === item.kind &&
      other.fixity === item.fixity && other.reversed === item.reversed && other.target === item.target &&
      canonical(other.leadingArguments ?? []) === canonical(item.leadingArguments ?? []) &&
      other.operandType === item.operandType && other.leftOperandType === item.leftOperandType &&
      other.rightOperandType === item.rightOperandType &&
      JSON.stringify(other.expansion ?? null) === JSON.stringify(item.expansion ?? null) &&
      JSON.stringify(other.hypothesis ?? null) === JSON.stringify(item.hypothesis ?? null)) === index);
    // A form whose left operand is the structure itself rivals none of the
    // other declarations, which it falls back to.
    const rivals = unique.filter(item => !item.hypothesis?.structureOperand);
    const typedUnique = rivals.filter(notationIsTyped);
    const aligned = unique.every(item => (item.fixity === "binder" || item.precedence === unique[0]!.precedence) &&
      item.associativity === unique[0]!.associativity && item.kind === unique[0]!.kind &&
      item.reversed === unique[0]!.reversed);
    // One plain declaration may stand beside forms a hypothesis supplies,
    // as the composite g ∘ f of functions stands beside the composition of
    // a category: the hypothesis forms apply where their hypothesis is in
    // scope, and the plain one elsewhere.
    const plain = rivals.filter(item => !overloadable(item));
    const besideHypotheses = plain.length === 1 && rivals.filter(overloadable).every(item => item.hypothesis !== undefined);
    const overload = unique.length > 1 && aligned && (rivals.length <= 1 || ((rivals.every(overloadable) || besideHypotheses) &&
      new Set(typedUnique.map(notationTypeKey)).size === typedUnique.length));
    if (unique.length > 1 && !overload) {
      throw new SurfaceError(line, `ambiguous notation ${token}; visible declarations target ${unique.map(item => item.target).join(", ")}`);
    }
    if (unique[0]) result.set(token, unique);
  }
  cache.notationGroups.set(cacheKey, result);
  return result;
}

export function notationOperandTypes(item: SurfaceNotationRecord): readonly [string | undefined, string | undefined] {
  return [item.leftOperandType ?? item.operandType, item.rightOperandType ?? item.operandType];
}

export function notationIsTyped(item: SurfaceNotationRecord): boolean {
  const [left, right] = notationOperandTypes(item);
  return Boolean(left && right);
}

export function notationTypeKey(item: SurfaceNotationRecord): string {
  const [left, right] = notationOperandTypes(item);
  return `${left ?? ""}\u0000${right ?? ""}`;
}

export function notationTypeLabel(item: SurfaceNotationRecord): string {
  const [left, right] = notationOperandTypes(item);
  if (!left || !right) return "untyped";
  const short = (type: string): string => type.split(".").at(-1)!;
  return left === right ? short(left) : `${short(left)}, ${short(right)}`;
}

/** Bumped when a `local register` comes or goes, so the registration tables are rebuilt. */

export function surfaceVisibilityCache(kernel: Kernel, environment: SurfaceEnvironment): SurfaceVisibilityCache {
  const stamp = `${environment.modules.size}:${environment.notations.length}:${environment.registrations.length}:${environment.instances.length}:${surfaceState.registrationEpoch}`;
  const cached = surfaceVisibilityCaches.get(kernel);
  if (cached?.environment === environment && cached.stamp === stamp) return cached;
  const fresh: SurfaceVisibilityCache = {
    environment, stamp, reachable: new Map(), instances: new Map(), notationGroups: new Map(), resultTypes: new Map(),
    registrations: new Map(), visibility: new Map(),
  };
  surfaceVisibilityCaches.set(kernel, fresh);
  return fresh;
}

/**
 * The module that declares a name. The axiom `sorry.T.line.n` admitting a
 * goal of theorem T belongs to T's module, so its typing rules reach only
 * the modules that see T.
 */
export function declarationOwner(resolution: NameResolutionIndex, name: string): string | undefined {
  const owner = resolution.owner(name);
  if (owner !== undefined || !name.startsWith("sorry.")) return owner;
  const admission = /^sorry\.(.+)\.\d+\.\d+$/.exec(name);
  return admission ? resolution.owner(admission[1]!) : undefined;
}

export function scopeVisibilityKey(scope: SurfaceScope): string {
  return `${scope.moduleName ?? ""}\u0000${scope.imports.join("\u0001")}`;
}

export function reachableImports(
  cache: SurfaceVisibilityCache, environment: SurfaceEnvironment, scope: SurfaceScope,
): ReadonlySet<string> {
  const key = scope.imports.join("\u0001");
  const cached = cache.reachable.get(key);
  if (cached) return cached;
  const reachable = new Set(scope.imports);
  const pending = [...reachable];
  while (pending.length) {
    const imported = pending.pop()!;
    for (const dependency of environment.modules.get(imported)?.imports ?? []) {
      if (!reachable.has(dependency)) { reachable.add(dependency); pending.push(dependency); }
    }
  }
  cache.reachable.set(key, reachable);
  return reachable;
}

export function visibleInfixNotations(
  kernel: Kernel, scope: SurfaceScope, line: number, kind?: "function" | "predicate",
): ReadonlyMap<string, SurfaceNotationRecord> {
  const result = new Map<string, SurfaceNotationRecord>();
  for (const [token, candidates] of visibleInfixNotationGroups(kernel, scope, line, kind)) {
    if (candidates.length === 1) result.set(token, candidates[0]!);
  }
  return result;
}

export function resolveExisting(
  name: string,
  scope: SurfaceScope,
  exists: (candidate: string) => boolean,
  line: number,
  kind: string,
): string {
  const resolved = resolveOptional(name, scope, exists);
  if (!resolved) throw new SurfaceError(line, `unknown ${kind} ${name}`);
  return resolved;
}

export function resolveNamespace(name: string, scope: SurfaceScope, environment: SurfaceEnvironment, line: number): string {
  if (!QUALIFIED_IDENTIFIER.test(name)) throw new SurfaceError(line, "malformed namespace name");
  const resolved = resolveOptional(surfaceSymbol(name), scope, candidate => {
    if (!environment.namespaces.has(candidate) && !scope.resolution?.namespaceOwners.has(candidate)) return false;
    const owners = scope.resolution?.namespaceOwners.get(candidate);
    return !owners || [...owners].some(owner => !owner || owner === scope.moduleName || scope.visibleModules?.has(owner));
  });
  if (!resolved) throw new SurfaceError(line, `unknown or unimported namespace ${name}`);
  return resolved;
}
