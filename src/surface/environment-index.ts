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
import type { SurfaceBaseline, SurfaceClassRecord, SurfaceDatatypeRecord, SurfaceEnvironment, SurfaceEnvironmentDelta, SurfaceEnvironmentIndex, SurfaceInstanceRecord, SurfaceModuleRecord, SurfaceNotationRecord, SurfaceRegistrationRecord, SurfaceTacticRecord } from "./types.ts";
import { resolutionIndices, surfaceEnvironments } from "./state.ts";
import { registerStructureNotation } from "./structures.ts";
import { registerNotationGuards } from "./notation.ts";
import { privateDeclarations } from "./resolution.ts";

export function moduleReport(kernel: Kernel): readonly SurfaceModuleRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  return environment ? [...environment.modules.values()].sort((a, b) => a.name.localeCompare(b.name)) : [];
}

export function classReport(kernel: Kernel): readonly SurfaceClassRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  return environment ? [...environment.classes.values()].sort((a, b) => a.name.localeCompare(b.name)) : [];
}

export function notationReport(kernel: Kernel): readonly SurfaceNotationRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  const builtins: SurfaceNotationRecord[] = [];
  if (kernel.predicates.has("in")) builtins.push({
    token: "∈", precedence: 50, associativity: "none", kind: "predicate", reversed: false, target: "in",
  });
  const union = [...kernel.functions].find(([name, arity]) => name.endsWith("union") && arity === 1)?.[0];
  if (union) builtins.push({
    token: "⋃", precedence: 90, associativity: "none", kind: "function", reversed: false, target: union,
  });
  const powerset = [...kernel.functions].find(([name, arity]) =>
    (name === "powerset" || name.endsWith(".powerset")) && arity === 1)?.[0];
  if (powerset) builtins.push({
    token: "𝒫", precedence: 90, associativity: "none", kind: "function", reversed: false, target: powerset,
  });
  for (const [token, target] of [["ℕ", "omega"], ["ℤ", "integers"], ["ℚ", "rationals"], ["ℝ", "reals"], ["ℂ", "complexes"]] as const) {
    const symbol = [...kernel.functions].find(([name, arity]) =>
      (name === target || name.endsWith(`.${target}`)) && arity === 0)?.[0];
    if (symbol) builtins.push({
      token, precedence: 100, associativity: "none", kind: "function", reversed: false, target: symbol,
    });
  }
  return [...builtins, ...(environment?.notations ?? [])].sort((a, b) =>
    a.token.localeCompare(b.token) || a.target.localeCompare(b.target));
}

/** The `register` declarations in the kernel, as `g17 notations` lists them beside the notation table. */
export function registrationReport(kernel: Kernel): readonly SurfaceRegistrationRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  return environment ? [...environment.registrations].sort((a, b) =>
    a.form.localeCompare(b.form) || a.predicate.localeCompare(b.predicate) || (a.module ?? "").localeCompare(b.module ?? "")) : [];
}

/**
 * The projections of the `register application` declarations in the kernel,
 * whose values applied print as the structure applied: `F.obj(x)` as `F(x)`.
 */
export function applicationProjections(kernel: Kernel): ReadonlySet<string> {
  const environment = surfaceEnvironments.get(kernel);
  const result = new Set<string>();
  for (const record of environment?.registrations ?? []) {
    if (record.form === "application") for (const kind of record.kinds ?? []) result.add(kind.projection);
  }
  return result;
}

export function tacticReport(kernel: Kernel): readonly SurfaceTacticRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  return environment ? [...environment.tactics].sort((a, b) => a.name.localeCompare(b.name)) : [];
}

export function instanceReport(kernel: Kernel): readonly SurfaceInstanceRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  return environment ? [...environment.instances].sort((a, b) => a.name.localeCompare(b.name)) : [];
}

export function datatypeReport(kernel: Kernel): readonly SurfaceDatatypeRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  return environment ? [...environment.datatypes.values()].sort((a, b) => a.name.localeCompare(b.name)) : [];
}

/** Export editor/elaborator metadata. This sidecar never carries logical authority. */
export function exportSurfaceEnvironmentIndex(
  kernel: Kernel, module: string, moduleDigest: string,
): SurfaceEnvironmentIndex {
  if (!module || !surfaceIndexDigest(moduleDigest)) throw new KernelError("Malformed surface-index module binding");
  const environment = surfaceEnvironments.get(kernel) ?? emptySurfaceEnvironment();
  const body = {
    format: "grace17.surface-index" as const,
    version: 4 as const,
    module,
    moduleDigest,
    kernelEnvironment: kernel.digest(),
    modules: [...environment.modules.values()].sort((a, b) => a.name.localeCompare(b.name)),
    namespaces: [...environment.namespaces].sort(),
    classes: [...environment.classes.values()].sort((a, b) => a.name.localeCompare(b.name)),
    classDefinitions: [...environment.classDefinitions].map(([name, definition]) => ({ name, ...definition }))
      .sort((a, b) => a.name.localeCompare(b.name)),
    notations: [...environment.notations],
    registrations: [...environment.registrations],
    tactics: [...environment.tactics],
    instances: [...environment.instances],
    datatypes: [...environment.datatypes.values()].sort((a, b) => a.name.localeCompare(b.name)),
    signatures: [...environment.signatures].map(([name, signature]) => ({ name, ...signature }))
      .sort((a, b) => a.name.localeCompare(b.name)),
    // Annotations stay in the module that writes them, so none is exported.
    annotations: [],
  };
  return surfaceIndexFreeze({ ...body, digest: canonicalDigest(body) });
}

export function encodeSurfaceEnvironmentIndex(index: SurfaceEnvironmentIndex): Uint8Array {
  validateSurfaceEnvironmentIndex(index);
  return new TextEncoder().encode(canonical(index));
}

export function decodeSurfaceEnvironmentIndex(bytes: Uint8Array): SurfaceEnvironmentIndex {
  let value: unknown;
  try { value = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(bytes)); }
  catch { throw new KernelError("Malformed surface-index encoding"); }
  validateSurfaceEnvironmentIndex(value);
  return value;
}

/**
 * Install a complete index only beside the exact checked kernel it describes.
 * A forged index can at worst mislead elaboration; subsequent declarations and
 * proofs are still validated by the kernel.
 */
export function installSurfaceEnvironmentIndex(kernel: Kernel, index: SurfaceEnvironmentIndex): void {
  validateSurfaceEnvironmentIndex(index);
  if (kernel.checkedModuleReceipt(index.module) !== index.moduleDigest) {
    throw new KernelError("Surface index is not bound to a checked module receipt");
  }
  if (kernel.digest() !== index.kernelEnvironment) {
    throw new KernelError("Surface index belongs to a different kernel environment");
  }
  registerNotationGuards(kernel, index.notations);
  surfaceEnvironments.set(kernel, {
    modules: new Map(index.modules.map(item => [item.name, item])),
    namespaces: new Set(index.namespaces),
    classes: new Map(index.classes.map(item => [item.name, item])),
    classDefinitions: new Map(index.classDefinitions.map(({ name, ...definition }) => [name, definition])),
    notations: [...index.notations],
    registrations: [...(index.registrations ?? [])],
    tactics: [...index.tactics],
    instances: [...index.instances],
    datatypes: new Map(index.datatypes.map(item => [item.name, item])),
    signatures: new Map(index.signatures.map(({ name, ...signature }) => [name, signature])),
    captureTacticTraces: false,
  });
  for (const item of index.datatypes) registerStructureNotation(item);
}

export function emptySurfaceEnvironment(): SurfaceEnvironment {
  return {
    modules: new Map(), namespaces: new Set(), classes: new Map(), classDefinitions: new Map(),
    notations: [], registrations: [], tactics: [], instances: [], datatypes: new Map(), signatures: new Map(), captureTacticTraces: false,
  };
}

export function captureSurfaceBaseline(kernel: Kernel): SurfaceBaseline {
  const environment = surfaceEnvironments.get(kernel) ?? emptySurfaceEnvironment();
  return {
    modules: new Set(environment.modules.keys()),
    namespaces: new Set(environment.namespaces),
    classes: new Set(environment.classes.keys()),
    classDefinitions: new Set(environment.classDefinitions.keys()),
    notations: environment.notations.length,
    registrations: environment.registrations.length,
    tactics: environment.tactics.length,
    instances: environment.instances.length,
    datatypes: new Set(environment.datatypes.keys()),
    signatures: new Set(environment.signatures.keys()),
  };
}

/** Export the surface metadata added since `baseline`, bound to a checked module receipt. */
export function exportSurfaceEnvironmentDelta(
  kernel: Kernel, baseline: SurfaceBaseline, module: string, moduleDigest: string,
): SurfaceEnvironmentDelta {
  if (!module || !surfaceIndexDigest(moduleDigest)) throw new KernelError("Malformed surface-delta module binding");
  const environment = surfaceEnvironments.get(kernel) ?? emptySurfaceEnvironment();
  const byName = <T extends { readonly name: string }>(a: T, b: T): number => a.name.localeCompare(b.name);
  const body = {
    format: "grace17.surface-delta" as const,
    version: 1 as const,
    module,
    moduleDigest,
    modules: [...environment.modules.values()].filter(item => !baseline.modules.has(item.name)).sort(byName),
    namespaces: [...environment.namespaces].filter(item => !baseline.namespaces.has(item)).sort(),
    classes: [...environment.classes.values()].filter(item => !baseline.classes.has(item.name)).sort(byName),
    classDefinitions: [...environment.classDefinitions].filter(([name]) => !baseline.classDefinitions.has(name))
      .map(([name, definition]) => ({ name, ...definition })).sort(byName),
    notations: environment.notations.slice(baseline.notations),
    registrations: environment.registrations.slice(baseline.registrations),
    tactics: environment.tactics.slice(baseline.tactics),
    instances: environment.instances.slice(baseline.instances),
    datatypes: [...environment.datatypes.values()].filter(item => !baseline.datatypes.has(item.name)).sort(byName),
    signatures: [...environment.signatures].filter(([name]) => !baseline.signatures.has(name))
      .map(([name, signature]) => ({ name, ...signature })).sort(byName),
    annotations: [],
  };
  return surfaceIndexFreeze({ ...body, digest: canonicalDigest(body) });
}

export function encodeSurfaceEnvironmentDelta(delta: SurfaceEnvironmentDelta): Uint8Array {
  validateSurfaceEnvironmentDelta(delta);
  return new TextEncoder().encode(canonical(delta));
}

export function decodeSurfaceEnvironmentDelta(bytes: Uint8Array): SurfaceEnvironmentDelta {
  let value: unknown;
  try { value = JSON.parse(new TextDecoder("utf-8", { fatal: true }).decode(bytes)); }
  catch { throw new KernelError("Malformed surface-delta encoding"); }
  validateSurfaceEnvironmentDelta(value);
  return value;
}

/**
 * Merge one module's surface metadata beside its checked receipt. Deltas are
 * merged in import order, which keeps notation and tactic declaration order
 * consistent with a single-kernel elaboration of the same modules.
 */
export function mergeSurfaceEnvironmentDelta(kernel: Kernel, delta: SurfaceEnvironmentDelta, binding: "receipt" | "foundation" = "receipt"): void {
  validateSurfaceEnvironmentDelta(delta);
  const bound = binding === "foundation" ? kernel.foundationDigest() : kernel.checkedModuleReceipt(delta.module);
  if (bound !== delta.moduleDigest) {
    throw new KernelError(binding === "foundation" ? "Surface delta is not bound to this foundation" : "Surface delta is not bound to a checked module receipt");
  }
  let environment = surfaceEnvironments.get(kernel);
  if (!environment) { environment = emptySurfaceEnvironment(); surfaceEnvironments.set(kernel, environment); }
  if (environment.modules.has(delta.module)) throw new KernelError(`Surface delta for ${delta.module} is already merged`);
  for (const item of delta.modules) {
    environment.modules.set(item.name, item);
    for (const name of item.privateDeclarations ?? []) privateDeclarations.set(name, item.name);
  }
  for (const item of delta.namespaces) environment.namespaces.add(item);
  for (const item of delta.classes) environment.classes.set(item.name, item);
  for (const { name, ...definition } of delta.classDefinitions) environment.classDefinitions.set(name, definition);
  environment.notations.push(...delta.notations);
  registerNotationGuards(kernel, delta.notations);
  environment.registrations.push(...(delta.registrations ?? []));
  environment.tactics.push(...delta.tactics);
  environment.instances.push(...delta.instances);
  // Records are keyed by their refinement predicate, as a declaration keys
  // them, so a merged record never sits beside itself under a second key.
  for (const item of delta.datatypes) {
    environment.datatypes.set(item.predicate, item);
    registerStructureNotation(item);
  }
  for (const { name, ...signature } of delta.signatures) environment.signatures.set(name, signature);
  const names = resolutionIndices.get(environment);
  if (names) {
    for (const module of delta.modules) {
      for (const name of [...module.definitions, ...module.theorems]) names.register(name, module.name);
      for (const name of module.namespaces ?? []) names.registerNamespace(name, module.name);
    }
    for (const datatype of delta.datatypes) {
      const owner = names.owner(datatype.name);
      names.register(datatype.predicate, owner);
      for (const constructor of datatype.constructors) names.register(constructor.name, owner);
    }
    for (const tactic of delta.tactics) names.register(tactic.name, tactic.module);
    for (const { name } of delta.signatures) names.register(name);
  }
}

export function validateSurfaceEnvironmentDelta(value: unknown): asserts value is SurfaceEnvironmentDelta {
  if (!surfaceIndexRecord(value) || value.format !== "grace17.surface-delta" || value.version !== 1 ||
      typeof value.module !== "string" || !value.module || !surfaceIndexDigest(value.moduleDigest) ||
      !surfaceIndexDigest(value.digest) || !Array.isArray(value.annotations) ||
      value.annotations.some(item => !Array.isArray(item) || item.length !== 2 ||
        typeof item[0] !== "string" || typeof item[1] !== "string") ||
      surfaceIndexContentsMalformed(value)) {
    throw new KernelError("Malformed surface-delta envelope");
  }
  const { digest, ...body } = value;
  if (canonicalDigest(body) !== digest) throw new KernelError("Malformed or corrupted surface delta");
  surfaceIndexFreeze(value);
}

/** Shared shape check for the record lists of a complete index and a delta. */
export function surfaceIndexContentsMalformed(value: Record<string, unknown>): boolean {
  if (!Array.isArray(value.modules) || !Array.isArray(value.namespaces) || !Array.isArray(value.classes) ||
      !Array.isArray(value.classDefinitions) || !Array.isArray(value.notations) || !Array.isArray(value.tactics) ||
      !Array.isArray(value.instances) || !Array.isArray(value.datatypes) || !Array.isArray(value.signatures)) return true;
  return value.namespaces.some(item => typeof item !== "string") ||
      value.modules.some(item => !surfaceIndexRecord(item) || typeof item.name !== "string" ||
        [item.imports, item.exportedOpens, item.definitions, item.theorems, item.namespaces ?? [], item.privateDeclarations ?? []].some(
          names => !Array.isArray(names) || names.some(name => typeof name !== "string"))) ||
      value.classes.some(item => !surfaceIndexRecord(item) || typeof item.name !== "string") ||
      value.classDefinitions.some(item => !surfaceIndexRecord(item) || typeof item.name !== "string" || !surfaceIndexRecord(item.body)) ||
      value.notations.some(item => !surfaceIndexRecord(item) || typeof item.token !== "string" || typeof item.target !== "string" ||
        (item.definitionTarget !== undefined && typeof item.definitionTarget !== "string") ||
        (item.leftOperandType !== undefined && typeof item.leftOperandType !== "string") ||
        (item.rightOperandType !== undefined && typeof item.rightOperandType !== "string") ||
        (item.leadingArguments !== undefined && (!Array.isArray(item.leadingArguments) ||
          item.leadingArguments.some(argument => !surfaceIndexTerm(argument)))) ||
        (item.transparent !== undefined && typeof item.transparent !== "boolean") ||
        (item.order !== undefined && (!Array.isArray(item.order) || item.order.some(position => !Number.isSafeInteger(position)))) ||
        (item.resultType !== undefined && typeof item.resultType !== "string") ||
        (item.template !== undefined && !surfaceIndexTerm(item.template)) ||
        (item.index !== undefined && typeof item.index !== "string") ||
        (item.parameters !== undefined && (!Array.isArray(item.parameters) ||
          item.parameters.some(parameter => typeof parameter !== "string"))) ||
        (item.hypothesis !== undefined && (!surfaceIndexRecord(item.hypothesis) ||
          typeof item.hypothesis.predicate !== "string" || !Number.isSafeInteger(item.hypothesis.arity) ||
          !Array.isArray(item.hypothesis.names) || !Array.isArray(item.hypothesis.carriers)))) ||
      (value.registrations !== undefined && (!Array.isArray(value.registrations) ||
        value.registrations.some(item => !surfaceIndexRecord(item) || !["kinds", "application", "facts", "simp", "unfold", "equation", "ring", "largecardinal", "arith"].includes(item.form as string) ||
          (item.label !== undefined && typeof item.label !== "string") ||
          typeof item.predicate !== "string" || !Number.isSafeInteger(item.arity) ||
          (item.kinds !== undefined && (!Array.isArray(item.kinds) || item.kinds.some(kind =>
            !surfaceIndexRecord(kind) || typeof kind.name !== "string" || typeof kind.projection !== "string"))) ||
          (item.names !== undefined && (!Array.isArray(item.names) || item.names.some(name => typeof name !== "string"))) ||
          (item.variables !== undefined && (!Array.isArray(item.variables) || item.variables.some(name => typeof name !== "string"))) ||
          (item.over !== undefined && !Number.isSafeInteger(item.over)) ||
          (item.pattern !== undefined && !surfaceIndexRecord(item.pattern)) ||
          (item.with !== undefined && (!Array.isArray(item.with) || item.with.some(formula => !surfaceIndexRecord(formula)))) ||
          (item.gives !== undefined && (!Array.isArray(item.gives) || item.gives.some(formula => !surfaceIndexRecord(formula)))) ||
          (item.rules !== undefined && (!Array.isArray(item.rules) || item.rules.some(rule =>
            !surfaceIndexRecord(rule) || typeof rule.rule !== "string" || typeof rule.name !== "string"))) ||
          (item.terms !== undefined && (!Array.isArray(item.terms) || item.terms.some(term => !surfaceIndexTerm(term))))))) ||
      value.tactics.some(item => !surfaceIndexRecord(item) || typeof item.name !== "string" || typeof item.body !== "string") ||
      value.instances.some(item => !surfaceIndexRecord(item) || typeof item.name !== "string") ||
      value.datatypes.some(item => !surfaceIndexRecord(item) || typeof item.name !== "string") ||
      value.signatures.some(item => !surfaceIndexRecord(item) || typeof item.name !== "string" || !Array.isArray(item.parameters) ||
        (item.requirementCount !== undefined && (item.kind !== "theorem" ||
          !Number.isSafeInteger(item.requirementCount) || (item.requirementCount as number) < 0)));
}

export function validateSurfaceEnvironmentIndex(value: unknown): asserts value is SurfaceEnvironmentIndex {
  if (!surfaceIndexRecord(value) || value.format !== "grace17.surface-index" || value.version !== 4 ||
      typeof value.module !== "string" || !value.module || !surfaceIndexDigest(value.moduleDigest) ||
      !surfaceIndexDigest(value.kernelEnvironment) || !surfaceIndexDigest(value.digest) ||
      !Array.isArray(value.annotations) || value.annotations.some(item => !Array.isArray(item) || item.length !== 2 ||
        typeof item[0] !== "string" || !Array.isArray(item[1]) || item[1].some(pair => !Array.isArray(pair) ||
          pair.length !== 2 || typeof pair[0] !== "string" || typeof pair[1] !== "string"))) {
    throw new KernelError("Malformed surface-index envelope");
  }
  if (surfaceIndexContentsMalformed(value)) throw new KernelError("Malformed surface-index contents");
  const { digest, ...body } = value;
  if (canonicalDigest(body) !== digest) throw new KernelError("Malformed or corrupted surface index");
  surfaceIndexFreeze(value);
}

export function surfaceIndexRecord(value: unknown): value is Record<string, unknown> {
  return value !== null && typeof value === "object" && !Array.isArray(value);
}

export function surfaceIndexDigest(value: unknown): value is string {
  return typeof value === "string" && /^[0-9a-f]{64}$/.test(value);
}

export function surfaceIndexTerm(value: unknown): value is Term {
  if (!surfaceIndexRecord(value) || typeof value.tag !== "string") return false;
  if (value.tag === "var") return typeof value.name === "string";
  if (value.tag === "nat") return typeof value.value === "string";
  return value.tag === "app" && typeof value.fn === "string" && Array.isArray(value.args) &&
    value.args.every(surfaceIndexTerm);
}

export function surfaceIndexFreeze<T>(value: T, seen = new WeakSet<object>()): T {
  if (value === null || typeof value !== "object" || seen.has(value as object)) return value;
  seen.add(value as object);
  for (const child of Object.values(value as Record<string, unknown>)) surfaceIndexFreeze(child, seen);
  return Object.freeze(value);
}
