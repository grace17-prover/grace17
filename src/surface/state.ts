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
import type { SurfaceEnvironment, SurfaceNotationRecord, SurfaceSignature, SurfaceSorry, SurfaceWarning } from "./types.ts";
import type { RegistrationTables } from "./registrations.ts";
import type { LocalProof } from "./theorems.ts";
import { instanceStructureCache } from "./binders.ts";

export const surfaceEnvironments = new WeakMap<Kernel, SurfaceEnvironment>();
/**
 * The elaborator's few module-wide mutable values, in one object so that
 * every part of the elaborator can update them.
 */
export const surfaceState: {
  introPatternNames: number;
  carrierMembershipNames: number;
  libraryDeclarationLocator: ((short: string) => readonly { readonly module: string; readonly name: string }[]) | undefined;
  keptFactsHandoff: ((goal: Formula, locals: ReadonlyMap<string, LocalProof>) => Proof) | undefined;
  registrationEpoch: number;
  wholeTermAnnotation: string | undefined;
} = { introPatternNames: 0, carrierMembershipNames: 0, libraryDeclarationLocator: undefined, keptFactsHandoff: undefined, registrationEpoch: 0, wholeTermAnnotation: undefined };
export const resolutionIndices = new WeakMap<SurfaceEnvironment, NameResolutionIndex>();
export function resolutionIndex(environment: SurfaceEnvironment): NameResolutionIndex {
  let index = resolutionIndices.get(environment);
  if (!index) {
    index = new NameResolutionIndex();
    for (const module of environment.modules.values()) {
      for (const name of [...module.definitions, ...module.theorems]) index.register(name, module.name);
      for (const name of module.namespaces ?? []) index.registerNamespace(name, module.name);
    }
    for (const datatype of environment.datatypes.values()) {
      const owner = index.owner(datatype.name);
      index.register(datatype.predicate, owner);
      for (const constructor of datatype.constructors) index.register(constructor.name, owner);
    }
    for (const tactic of environment.tactics) index.register(tactic.name, tactic.module);
    for (const name of environment.signatures.keys()) index.register(name);
    resolutionIndices.set(environment, index);
  }
  return index;
}
export const surfaceSorries = new WeakMap<Kernel, SurfaceSorry[]>();
export const surfaceLineages = new WeakMap<Kernel, object>();
export interface CachedAuxiliaryTheorem {
  readonly name: string;
  readonly statement: Formula;
  readonly proof: Proof;
}
/**
 * A separation a tactic defined while proving a theorem, such as the family
 * `name.family` of `induction finite`: the proof refers to its membership
 * law, so a reused proof needs it defined again first.
 */
export interface CachedAuxiliarySubset {
  readonly name: string;
  readonly parameters: readonly string[];
  readonly element: string;
  readonly bound: Term;
  readonly condition: Formula;
}
export interface CachedTheoremDeclaration {
  readonly subsets?: readonly CachedAuxiliarySubset[];
  readonly auxiliary?: CachedAuxiliaryTheorem;
  readonly name: string;
  readonly statement: Formula;
  readonly proof: Proof;
  readonly trace?: TacticTrace;
  /** Dependency checks may omit snapshots even when a trace shell exists. */
  readonly capturesTacticTrace: boolean;
  readonly signature: SurfaceSignature;
  readonly instance: boolean;
  /** Expression carrier annotations recorded while elaborating the declaration. */
  readonly annotations: readonly (readonly [string, string])[];
  readonly warnings?: readonly SurfaceWarning[];
}
/**
 * The separations named `defined`, in the order the kernel admitted them, or
 * undefined when one of them was defined otherwise and cannot be replayed.
 */
export function auxiliarySubsets(kernel: Kernel, defined: readonly string[]): CachedAuxiliarySubset[] | undefined {
  const wanted = new Set(defined);
  const events = kernel.admissionEventsSince({ eventCount: 0, environment: "" });
  const found: CachedAuxiliarySubset[] = [];
  for (let index = events.length - 1; index >= 0 && wanted.size; index -= 1) {
    const event: KernelAdmissionEvent = events[index]!;
    const payload = event.payload as Partial<CachedAuxiliarySubset> & { readonly options?: { readonly name?: string } };
    const name = payload.name ?? payload.options?.name;
    if (name === undefined || !wanted.has(name) || event.operation === "addTheorem") continue;
    if (event.operation !== "defineSubset") return undefined;
    wanted.delete(name);
    found.push(payload as CachedAuxiliarySubset);
  }
  return wanted.size ? undefined : found.reverse();
}
export const theoremDeclarationCaches = new WeakMap<object, Map<string, CachedTheoremDeclaration>>();
export const maximumTheoremDeclarations = 2_048;

/**
 * Declarations elaborated in a fork go, by default, to the cache of the
 * lineage the fork shares with its source, and outlive the fork. An editor
 * that rechecks one file in a fresh fork of its dependencies for every edit
 * gives the fork a cache of its own instead, so the versions of that file
 * neither stay in the dependencies' cache nor evict its entries from it.
 */
export interface DeclarationCacheScope {
  /** Cached declarations of the edited file, kept across forks by the editor. */
  readonly cache: Map<string, unknown>;
  /** The keys elaboration in this kernel looked up or stored, for the editor to retire the rest. */
  readonly used: Set<string>;
}
export const declarationCacheScopes = new WeakMap<Kernel, DeclarationCacheScope>();

/**
 * Release the proofs of theorems a batch check is done with
 * (Kernel.releaseTheoremProofs), the cached declarations of the kernel's
 * lineage, which hold proofs and traces for an editor that elaborates the
 * same text again and serve a batch check nothing, and the instance
 * structure answers, which are keyed by the module that asked and serve no
 * later module, and the interned syntax nodes (clearInternedNodes), which
 * would otherwise keep the module's terms.
 */
export function releaseCheckedTheorems(kernel: Kernel, names: Iterable<string>): void {
  kernel.releaseTheoremProofs(names);
  const lineage = surfaceLineages.get(kernel);
  if (lineage) theoremDeclarationCaches.get(lineage)?.clear();
  instanceStructureCache.delete(kernel);
  clearInternedNodes();
}

/** Elaborate in `kernel` against `scope` rather than the cache of its lineage. */
export function setDeclarationCacheScope(kernel: Kernel, scope: DeclarationCacheScope): void {
  declarationCacheScopes.set(kernel, scope);
}
export const listLiteralCarriers = new WeakMap<object, Term>();
export const notationResultTypes = new WeakMap<object, string>();
/**
 * A bare literal read as a ring numeral inside a ring section, by the
 * value it was written as. Such a numeral is a private copy of the ring
 * term, so that an operand placed in ℕ beside it can take it back as the
 * natural literal without touching any other occurrence of the ring term.
 */
export const bareRingNumerals = new WeakMap<object, bigint>();
/**
 * Expression annotations such as (x:R) on a non-numeral term, recorded per
 * kernel. AST nodes are interned process-wide, so an annotation must never be
 * stored on the node itself: that would leak the carrier into every other
 * module and kernel that shares the interned node. An annotation in a
 * theorem's statement or proof lasts for that theorem, one elsewhere in a
 * module for the rest of the module; none reaches an importing module.
 */
export const kernelAnnotations = new WeakMap<Kernel, Map<string, string>>();
export function annotationsFor(kernel: Kernel): Map<string, string> {
  let annotations = kernelAnnotations.get(kernel);
  if (!annotations) { annotations = new Map(); kernelAnnotations.set(kernel, annotations); }
  return annotations;
}
export const ringPrograms = new WeakMap<Kernel, PreparedRewrites>();
export const arithmeticCancellation = new WeakMap<Kernel, { readonly left: Proof; readonly right: Proof }>();
export interface SurfaceVisibilityCache {
  readonly environment: SurfaceEnvironment;
  readonly stamp: string;
  readonly reachable: Map<string, ReadonlySet<string>>;
  readonly instances: Map<string, ReadonlySet<string>>;
  readonly notationGroups: Map<string, ReadonlyMap<string, readonly SurfaceNotationRecord[]>>;
  readonly resultTypes: Map<string, ReadonlyMap<string, readonly SurfaceNotationRecord[]>>;
  readonly registrations: Map<string, RegistrationTables>;
  readonly visibility: Map<string, ScopeVisibility>;
}
export const surfaceVisibilityCaches = new WeakMap<Kernel, SurfaceVisibilityCache>();
export interface LinearArithmeticPresentation {
  readonly carrier: string;
  readonly add: string;
  readonly mul: string;
  readonly successor: string;
  readonly less: string;
  readonly lessEqual: string;
  readonly strictGap: Proof;
  readonly lessEqualReflexive: Proof;
  readonly lessEqualZero: Proof;
  readonly lessEqualAddRight: Proof;
  readonly lessEqualAddLeftCancel: Proof;
  readonly lessEqualAntisymmetric: Proof;
  readonly lessIrreflexive: Proof;
  readonly lessTransitiveLessEqual: Proof;
  readonly lessOfNotLessEqual: Proof;
  readonly lessEqualOfNotLess: Proof;
  readonly addLessLess: Proof;
  readonly addLessLessEqual: Proof;
  readonly addLessEqualLess: Proof;
  readonly addLessEqualLessEqual: Proof;
}
export const linearArithmeticPresentations = new WeakMap<Kernel, LinearArithmeticPresentation>();

/** Copy already-checked surface metadata alongside `Kernel.fork()`. */
export function forkSurfaceEnvironment(source: Kernel, target: Kernel): void {
  const environment = surfaceEnvironments.get(source);
  if (!environment) return;
  const copied: SurfaceEnvironment = {
    modules: new Map(environment.modules),
    namespaces: new Set(environment.namespaces),
    classes: new Map(environment.classes),
    classDefinitions: new Map(environment.classDefinitions),
    notations: [...environment.notations],
    registrations: [...environment.registrations],
    tactics: [...environment.tactics],
    instances: [...environment.instances],
    datatypes: new Map(environment.datatypes),
    signatures: new Map(environment.signatures),
    captureTacticTraces: environment.captureTacticTraces,
  };
  surfaceEnvironments.set(target, copied);
  const names = resolutionIndices.get(environment);
  if (names) resolutionIndices.set(copied, names.fork());
  surfaceSorries.set(target, [...(surfaceSorries.get(source) ?? [])]);
  const lineage = surfaceLineages.get(source);
  if (lineage) surfaceLineages.set(target, lineage);
  // Prepared rule tables are derived from library theorems the fork shares,
  // and a single kernel keeps them across modules in the same way.
  for (const cache of [ringPrograms, linearArithmeticPresentations, arithmeticCancellation] as const) {
    const prepared = (cache as WeakMap<Kernel, unknown>).get(source);
    if (prepared !== undefined && !(cache as WeakMap<Kernel, unknown>).has(target)) (cache as WeakMap<Kernel, unknown>).set(target, prepared);
  }
  forkTypeIndex(source, target);
}

/**
 * Hand the surface metadata of `source` to `target` without copying, for a
 * loader that replaces `source` by `target` and never uses `source` again.
 */
export function moveSurfaceEnvironment(source: Kernel, target: Kernel): void {
  for (const cache of [
    surfaceEnvironments, surfaceSorries, surfaceLineages, kernelAnnotations,
    ringPrograms, linearArithmeticPresentations, arithmeticCancellation,
  ] as readonly WeakMap<Kernel, unknown>[]) {
    const value = cache.get(source);
    if (value === undefined) continue;
    cache.set(target, value);
    cache.delete(source);
  }
  moveTypeIndex(source, target);
}

/** Tactic traces are editor provenance, not trusted kernel data. */
export function setSurfaceTraceCapture(kernel: Kernel, enabled: boolean): void {
  const environment = surfaceEnvironments.get(kernel);
  if (environment) environment.captureTacticTraces = enabled;
  else surfaceEnvironments.set(kernel, {
    modules: new Map(), namespaces: new Set(), classes: new Map(), classDefinitions: new Map(),
    notations: [], registrations: [], tactics: [], instances: [], datatypes: new Map(), signatures: new Map(), captureTacticTraces: enabled,
  });
}
