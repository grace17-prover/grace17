// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { pred, app, canonical, eq, formulaCanonical, formulaEquals, freeFormulaVariables, freeTermVariables, nat, naturalValue, substituteFormula, termCanonical, v, type Formula, type Term } from "./ast.ts";
import { KernelError, type Kernel } from "./kernel.ts";
import { eqElim, forallElim, forallIntro,
  andElimLeft, andElimRight, andIntro, assume, at, axiom, definition, iffElimLeft, iffElimRight, impElim, impIntro, symm, theorem,
  type Proof,
} from "./proof.ts";

interface TypePremise {
  readonly predicate: string;
  readonly arguments: readonly Term[];
}

/** Numerals up to this value are typed by their successor chain; larger ones by halving. */
const NUMERAL_CHAIN_LIMIT = 64n;
const NUMERAL_RULE_FUEL = 4_096;

/** Successor, then arithmetic operations, then anything else. */
function numeralRulePriority(rule: TypeRule): number {
  const head = rule.arguments[0];
  if (rule.arguments.length !== 1 || head?.tag !== "app") return 0;
  if (head.fn === "succ") return 3;
  return /(^|\.)(add|mul|plus|times)$/.test(head.fn) ? 2 : 1;
}

interface TypeRule {
  readonly name: string;
  readonly variables: readonly string[];
  readonly conditions: readonly Formula[];
  readonly premises: readonly TypePremise[];
  /**
   * The positions in `conditions` of the premises that are not predicate
   * atoms, `x ≠ 0` for `Real(x⁻¹)`: such a premise is relieved only by a
   * fact in scope that states it, never by search, and is tried before any
   * predicate premise since it costs one lookup.
   */
  readonly sideConditions?: readonly number[];
  readonly predicate: string;
  readonly arguments: readonly Term[];
  readonly proof: Proof;
  readonly transform?: "iffRight" | "iffLeft";
  /**
   * The conjunct of a conjunctive conclusion the rule proves, as the path
   * of projections taken once the premises are relieved: a selection law
   * `0 ≤ X → realSqrt(X) ∈ ℝ ∧ …` types `realSqrt(X)` by its first conjunct.
   */
  readonly projection?: readonly ("left" | "right")[];
  /** The kernel declaration the rule comes from; a local rule has none. */
  readonly origin?: string;
}

/**
 * What a scope sees of the kernel: a typing rule is consulted only when
 * the declaration it comes from is visible there, and a guard predicate
 * only when a visible module registered it. Without one, the whole kernel
 * is visible, as it is to a file that stands outside the module system.
 */
export interface ScopeVisibility {
  readonly declaration: (name: string) => boolean;
  readonly module: (module: string | undefined) => boolean;
}

function ruleVisible(rule: TypeRule, visibility: ScopeVisibility | undefined): boolean {
  return visibility === undefined || rule.origin === undefined || visibility.declaration(rule.origin);
}

// Rules are immutable once indexed. Reuse their pattern-variable sets and
// rigid-argument counts across candidate matching and refinement contexts.
const ruleVariableSets = new WeakMap<TypeRule, ReadonlySet<string>>();
const ruleRigidity = new WeakMap<TypeRule, number>();
function rigidArguments(rule: TypeRule): number {
  let rigid = ruleRigidity.get(rule);
  if (rigid === undefined) { rigid = rule.arguments.filter(argument => argument.tag !== "var").length; ruleRigidity.set(rule, rigid); }
  return rigid;
}
function ruleVariables(rule: TypeRule): ReadonlySet<string> {
  let variables = ruleVariableSets.get(rule);
  if (!variables) { variables = new Set(rule.variables); ruleVariableSets.set(rule, variables); }
  return variables;
}

interface TypeIndex {
  stamp: string;
  theoremCount: number;
  axiomCount: number;
  definitionCount: number;
  propertyCount: number;
  readonly processed: Set<string>;
  readonly byPredicate: Map<string, readonly TypeRule[]>;
  readonly byName: Map<string, TypeRule>;
  /** Rules by predicate and argument head, kept in step with `byPredicate`; `null` once a predicate's rules disagree on arity. */
  readonly heads: Map<string, readonly HeadIndexPosition[] | null>;
  /**
   * Rules with a side condition, by `predicate|function` of a conclusion
   * `P(f(x…))`: they read the notation around a value and never enter the
   * refinement search, so a proof's structure does not depend on them.
   */
  readonly sided: Map<string, readonly TypeRule[]>;
}

export interface SoftTypeResult {
  readonly predicate: string;
  readonly proof: Proof;
}

export interface SoftTypeDiagnostic {
  readonly term: Term;
  readonly expected: string;
  readonly inferred: readonly string[];
  readonly candidateRules: readonly string[];
}

export interface SoftTypeRuleReport {
  readonly name: string;
  readonly variables: readonly string[];
  readonly premises: readonly { readonly predicate: string; readonly arguments: readonly string[] }[];
  readonly conclusion: { readonly predicate: string; readonly arguments: readonly string[] };
}

export interface RefinementProver {
  /** The scope the prover answers for, carried to the guards opened beside it. */
  readonly visibility?: ScopeVisibility;
  prove(term: Term, predicate: string, parameters?: readonly Term[]): Proof | undefined;
  /**
   * Find the arguments at the holes of a predicate from the local facts and
   * the certified rules, with the first completion found; the proof is
   * checked by the kernel like any other.
   */
  complete(predicate: string, arguments_: readonly (Term | undefined)[]): InstanceSynthesisResult | undefined;
  /** Up to `limit` completions, the first found first. */
  completions(predicate: string, arguments_: readonly (Term | undefined)[], limit?: number): InstanceSynthesisResult[];
}

export interface InstanceResolutionStats {
  readonly goalsVisited: number;
  readonly memoHits: number;
  readonly rulesConsidered: number;
  readonly successfulCandidates: number;
  readonly maximumDepth: number;
}

export interface InstanceResolutionLimits {
  readonly maximumDepth?: number;
  readonly maximumGoals?: number;
  readonly maximumRuleAttempts?: number;
}

export interface InstanceProver extends RefinementProver {
  /**
   * Resolve a class head with explicit output holes. Known arguments constrain
   * search; every hole is returned as a concrete term from the unique checked
   * instance. The kernel checks the resulting proof like any other.
   */
  resolve(predicate: string, arguments_: readonly (Term | undefined)[]): InstanceSynthesisResult | undefined;
  stats(): InstanceResolutionStats;
}

export interface InstanceSynthesisResult {
  readonly arguments: readonly Term[];
  readonly proof: Proof;
  readonly instance: string;
}

export interface InstanceResolutionDiagnostic {
  readonly predicate: string;
  readonly arguments: readonly Term[];
  readonly candidates: readonly string[];
}

export class InstanceResolutionError extends Error {
  readonly diagnostic: InstanceResolutionDiagnostic;

  constructor(diagnostic: InstanceResolutionDiagnostic) {
    super(`ambiguous instance for ${diagnostic.predicate}(${diagnostic.arguments.map(canonical).join(", ")}): ${diagnostic.candidates.join(", ")}`);
    this.name = "InstanceResolutionError";
    this.diagnostic = diagnostic;
  }
}

export class InstanceResolutionLimitError extends Error {
  readonly limit: keyof Required<InstanceResolutionLimits>;
  readonly value: number;

  constructor(limit: keyof Required<InstanceResolutionLimits>, value: number) {
    super(`instance resolution exceeded ${limit} (${value})`);
    this.name = "InstanceResolutionLimitError";
    this.limit = limit;
    this.value = value;
  }
}

export class SoftTypeError extends Error {
  readonly diagnostic: SoftTypeDiagnostic;

  constructor(diagnostic: SoftTypeDiagnostic) {
    super(`expected ${diagnostic.expected}(${canonical(diagnostic.term)}); inferred ${diagnostic.inferred.join(", ") || "no soft type"}`);
    this.name = "SoftTypeError";
    this.diagnostic = diagnostic;
  }
}

const indices = new WeakMap<Kernel, TypeIndex>();

/**
 * Elaboration metadata about predicates that notation declarations single
 * out. A transparent predicate is a typed guard such as `Morphism(M, dom,
 * cod, f, a, b)`: a local fact of it is opened to its definitional conjuncts
 * (`f ∈ M`, `dom(f) = a`, `cod(f) = b`) wherever local evidence is consulted.
 * A binding predicate is the shape of a structure hypothesis, such as
 * `Category(O, M, dom, cod, comp, id)`, or a transparent guard: a rule
 * variable that its conclusion leaves unbound may be bound by matching such
 * a premise against a local fact, as `b` in `(f : a ⟶ b) → (g : b ⟶ c) →
 * …` is. Each role records the modules whose notations registered it, so
 * that a scope consults a guard only through its imports; a registration
 * made outside any module holds everywhere. Neither set reaches the kernel;
 * every use produces a checked proof.
 */
interface GuardRegistration { readonly transparent: Set<string | undefined>; readonly binding: Set<string | undefined> }
type GuardPredicates = Map<string, GuardRegistration>;
const guardPredicates = new WeakMap<Kernel, GuardPredicates>();

function guardRegistry(kernel: Kernel): GuardPredicates {
  let registry = guardPredicates.get(kernel);
  if (!registry) { registry = new Map(); guardPredicates.set(kernel, registry); }
  return registry;
}

export function registerGuardPredicate(
  kernel: Kernel, predicate: string, role: "transparent" | "binding", module?: string,
): void {
  const registry = guardRegistry(kernel);
  let registration = registry.get(predicate);
  if (!registration) { registration = { transparent: new Set(), binding: new Set() }; registry.set(predicate, registration); }
  registration.binding.add(module);
  if (role === "transparent") registration.transparent.add(module);
}

function guardVisible(modules: ReadonlySet<string | undefined> | undefined, visibility: ScopeVisibility | undefined): boolean {
  if (!modules?.size) return false;
  if (!visibility) return true;
  for (const module of modules) if (visibility.module(module)) return true;
  return false;
}

export function isTransparentPredicate(kernel: Kernel, predicate: string, visibility?: ScopeVisibility): boolean {
  return guardVisible(guardPredicates.get(kernel)?.get(predicate)?.transparent, visibility);
}

export function isBindingPredicate(kernel: Kernel, predicate: string, visibility?: ScopeVisibility): boolean {
  return guardVisible(guardPredicates.get(kernel)?.get(predicate)?.binding, visibility);
}

/**
 * Whether a side condition of a rewrite rule is relieved by the Tau search:
 * a unary soft type, a membership, or a guard or hypothesis shape. Other
 * parameterized refinements are relieved only by direct evidence, so that
 * rewriting stays predictable.
 */
export function tauRelievable(kernel: Kernel, formula: Formula, visibility?: ScopeVisibility): boolean {
  return formula.tag === "pred" && formula.args.length >= 1 &&
    (formula.args.length === 1 || formula.pred === "in" || isBindingPredicate(kernel, formula.pred, visibility) ||
      datatypePredicate(kernel, formula.pred));
}

/** A datatype's typing predicate, List(A, xs): a premise of it is a typing, which typecheck proves. */
function datatypePredicate(kernel: Kernel, name: string): boolean {
  for (const data of kernel.datatypes.values()) if ((data as { readonly predicate?: string }).predicate === name) return true;
  return false;
}

export interface GuardFact { readonly formula: Formula; readonly proof: Proof }

/**
 * The definitional conjuncts of a local fact of a transparent predicate,
 * each with a kernel proof through the predicate's equation; empty for any
 * other fact. Nested conjunctions are split; nested transparent facts are
 * opened in turn.
 */
export function openGuardFact(kernel: Kernel, fact: GuardFact, visibility?: ScopeVisibility, depth = 2): GuardFact[] {
  if (fact.formula.tag !== "pred" || depth <= 0 || !isTransparentPredicate(kernel, fact.formula.pred, visibility)) return [];
  const record = kernel.definitions.get(fact.formula.pred);
  if (!record?.properties.has("equation") || record.parameters.length !== fact.formula.args.length) return [];
  let equivalence: Formula;
  const instantiated = at(definition(fact.formula.pred, "equation"), ...fact.formula.args);
  try { equivalence = kernel.checkProof(instantiated); } catch { return []; }
  if (equivalence.tag !== "iff") return [];
  const result: GuardFact[] = [];
  const add = (item: GuardFact): void => {
    result.push(item);
    if (item.formula.tag === "and") {
      add({ formula: item.formula.left, proof: andElimLeft(item.proof) });
      add({ formula: item.formula.right, proof: andElimRight(item.proof) });
    } else {
      result.push(...openGuardFact(kernel, item, visibility, depth - 1));
    }
  };
  add({ formula: equivalence.right, proof: impElim(iffElimLeft(instantiated), fact.proof) });
  return result;
}

/**
 * Carry the untrusted type index and prepared instance rules of a kernel to
 * its fork, which holds the same declarations and extends them. Both caches
 * are keyed by declaration counts or by the instance registry, so the fork
 * continues incrementally instead of recompiling every rule.
 */
/** Re-key the type index and prepared rules from `source` to `target`. */
export function moveTypeIndex(source: Kernel, target: Kernel): void {
  const index = indices.get(source);
  if (index) { indices.set(target, index); indices.delete(source); }
  const prepared = preparedInstanceRules.get(source);
  if (prepared) { preparedInstanceRules.set(target, prepared); preparedInstanceRules.delete(source); }
  const guards = guardPredicates.get(source);
  if (guards) { guardPredicates.set(target, guards); guardPredicates.delete(source); }
}

export function forkTypeIndex(source: Kernel, target: Kernel): void {
  const index = indices.get(source);
  if (index && !indices.has(target)) {
    indices.set(target, {
      stamp: index.stamp, theoremCount: index.theoremCount, axiomCount: index.axiomCount,
      definitionCount: index.definitionCount, propertyCount: index.propertyCount,
      processed: new Set(index.processed), byName: new Map(index.byName),
      // Buckets and head tables are extended in place, so a fork takes its own copies.
      byPredicate: new Map([...index.byPredicate].map(([predicate, rules]) => [predicate, [...rules]])),
      sided: new Map(index.sided),
      heads: new Map([...index.heads].map(([predicate, positions]) => [predicate, positions === null ? null :
        positions.map(slot => ({ byHead: new Map([...slot.byHead].map(([head, rules]) => [head, new Set(rules)])), wildcard: new Set(slot.wildcard) }))])),
    });
  }
  const prepared = preparedInstanceRules.get(source);
  if (prepared && !preparedInstanceRules.has(target)) preparedInstanceRules.set(target, new Map(prepared));
  const guards = guardPredicates.get(source);
  if (guards && !guardPredicates.has(target)) {
    guardPredicates.set(target, new Map([...guards].map(([predicate, registration]) =>
      [predicate, { transparent: new Set(registration.transparent), binding: new Set(registration.binding) }])));
  }
}

/**
 * Produce a kernel proof of a unary predicate on a term using certified
 * subtype and function-signature rules.  The index and search are untrusted;
 * callers may pass the returned proof straight back to Kernel.checkProof.
 */
export function proveSoftType(
  kernel: Kernel,
  term: Term,
  predicate: string,
  assumptions: readonly Formula[] = [],
  facts: readonly Proof[] = [],
  visibility?: ScopeVisibility,
): Proof | undefined {
  return proveRefinement(kernel, term, predicate, [], assumptions, facts, visibility);
}

/**
 * Prove a parameterized refinement `predicate(parameters..., term)`.
 * With no parameters this is the ACL2-style Tau query used by `typecheck` for
 * unary soft types.  It is not type-class or mathematical-class resolution.
 */
export function proveRefinement(
  kernel: Kernel,
  term: Term,
  predicate: string,
  parameters: readonly Term[] = [],
  assumptions: readonly Formula[] = [],
  facts: readonly Proof[] = [],
  visibility?: ScopeVisibility,
): Proof | undefined {
  return prepareRefinementProver(kernel, assumptions, facts, visibility).prove(term, predicate, parameters);
}

/**
 * Index one proof context once when a tactic needs several related type
 * queries. The rule index is shared by every scope; `visibility` selects
 * the rules of the declarations the scope sees.
 */
export function prepareRefinementProver(
  kernel: Kernel,
  assumptions: readonly Formula[] = [],
  facts: readonly Proof[] = [],
  visibility?: ScopeVisibility,
): RefinementProver {
  const index = typeIndex(kernel);
  // The parser asks about every operand of an overloaded notation, and a
  // tactic about every guard, in one unchanging context. A prover prepared
  // for that context, with the proofs it has found, answers them all; the
  // provers are forgotten when the environment gains declarations.
  let cache = preparedRefinementProvers.get(kernel);
  if (!cache || cache.stamp !== index.stamp) {
    cache = { stamp: index.stamp, entries: new Map() };
    preparedRefinementProvers.set(kernel, cache);
  }
  const key = `${visibility ? identityOf(visibilityIdentities, visibility) : ""}|${facts.map(fact => identityOf(factIdentities, fact)).join(",")}|${assumptions.map(formulaCanonical).join("\n")}`;
  let prover = cache.entries.get(key);
  if (prover) {
    cache.entries.delete(key);
    cache.entries.set(key, prover);
    return prover;
  }
  prover = prepareRuleProver(kernel, index.byPredicate, assumptions, facts, false, {}, headIndexedCandidates(index), visibility) as RefinementProver;
  cache.entries.set(key, prover);
  while (cache.entries.size > maximumPreparedRefinementProvers) cache.entries.delete(cache.entries.keys().next().value!);
  return prover;
}

const maximumPreparedRefinementProvers = 64;
const preparedRefinementProvers = new WeakMap<Kernel, { readonly stamp: string; readonly entries: Map<string, RefinementProver> }>();
const factIdentities = new WeakMap<Proof, number>();
const visibilityIdentities = new WeakMap<ScopeVisibility, number>();
let nextIdentity = 0;
function identityOf<T extends object>(identities: WeakMap<T, number>, value: T): number {
  let identity = identities.get(value);
  if (identity === undefined) { identity = ++nextIdentity; identities.set(value, identity); }
  return identity;
}

/**
 * Rules of one predicate by the head of one argument: a function symbol with
 * its arity, a numeral, or a free name; a pattern variable, or a successor
 * pattern a numeral can match, is a wildcard that every head admits.
 */
interface HeadIndexPosition {
  readonly byHead: Map<string, Set<TypeRule>>;
  readonly wildcard: Set<TypeRule>;
}

function headToken(term: Term, variables: ReadonlySet<string>): string | undefined {
  if (term.tag === "var") return variables.has(term.name) ? undefined : `var:${term.name}`;
  const value = naturalValue(term);
  if (value !== undefined) return `nat:${value}`;
  return `fn:${term.fn}/${term.args.length}`;
}

const noVariables: ReadonlySet<string> = new Set();

/** Candidate rules for a refinement goal from the index's head table, every rule when a predicate is unindexed. */
function headIndexedCandidates(index: TypeIndex): RuleCandidates {
  return (predicate, arguments_) => {
    const all = index.byPredicate.get(predicate) ?? [];
    const positions = index.heads.get(predicate);
    if (!positions || positions.length !== arguments_.length) return all;
    // The most selective known position decides; `byPredicate` is sorted by
    // name, and the candidates keep that order.
    let best: { readonly exact: Set<TypeRule> | undefined; readonly wildcard: Set<TypeRule> } | undefined;
    for (let position = 0; position < positions.length; position += 1) {
      const argument = arguments_[position];
      if (!argument) continue;
      const slot = positions[position]!;
      const exact = slot.byHead.get(headToken(argument, noVariables)!);
      const size = (exact?.size ?? 0) + slot.wildcard.size;
      if (!best || size < (best.exact?.size ?? 0) + best.wildcard.size) best = { exact, wildcard: slot.wildcard };
    }
    if (!best) return all;
    if (!best.exact && best.wildcard.size === 0) return [];
    if ((best.exact?.size ?? 0) + best.wildcard.size === all.length) return all;
    // A head's rules are filtered from the bucket once; the head sets grow
    // only with the bucket, so the selection stands while the bucket is unchanged.
    let byExact = headSelections.get(best.wildcard);
    if (!byExact) { byExact = new Map(); headSelections.set(best.wildcard, byExact); }
    const cached = byExact.get(best.exact);
    if (cached && cached.bucket === all && cached.length === all.length) return cached.rules;
    const { exact, wildcard } = best;
    const rules = all.filter(rule => wildcard.has(rule) || exact?.has(rule) === true);
    byExact.set(exact, { bucket: all, length: all.length, rules });
    return rules;
  };
}

const headSelections = new WeakMap<ReadonlySet<TypeRule>, Map<ReadonlySet<TypeRule> | undefined,
  { readonly bucket: readonly TypeRule[]; readonly length: number; readonly rules: readonly TypeRule[] }>>();

function indexRuleHeads(heads: Map<string, readonly HeadIndexPosition[] | null>, rule: TypeRule): void {
  const existing = heads.get(rule.predicate);
  if (existing === null) return;
  if (existing && existing.length !== rule.arguments.length) { heads.set(rule.predicate, null); return; }
  const positions = existing ?? Array.from({ length: rule.arguments.length }, (): HeadIndexPosition => ({ byHead: new Map(), wildcard: new Set() }));
  const variables = ruleVariables(rule);
  positions.forEach((slot, position) => {
    const argument = rule.arguments[position]!;
    const token = flexibleNaturalPattern(argument, variables) ? undefined : headToken(argument, variables);
    if (token === undefined) { slot.wildcard.add(rule); return; }
    let rules = slot.byHead.get(token);
    if (!rules) { rules = new Set(); slot.byHead.set(token, rules); }
    rules.add(rule);
  });
  if (!existing) heads.set(rule.predicate, positions);
}

function insertRuleHeads(positions: readonly DiscriminationNode[], rule: TypeRule): void {
  const variables = ruleVariables(rule);
  positions.forEach((root, position) => {
    const argument = rule.arguments[position]!;
    const tokens = flexibleNaturalPattern(argument, variables)
      ? [DISCRIMINATION_WILDCARD]
      : discriminationTokens(argument, variables);
    insertDiscriminationRule(root, tokens, rule);
  });
}

/** The rules whose patterns can match the given arguments at every known position; undefined when none is known. */
function retrieveCandidates(positions: readonly DiscriminationNode[], arguments_: readonly (Term | undefined)[]): Set<TypeRule> | undefined {
  let candidates: Set<TypeRule> | undefined;
  for (let position = 0; position < positions.length; position += 1) {
    const argument = arguments_[position];
    if (!argument) continue;
    const matching = retrieveDiscriminationRules(positions[position]!, discriminationTokens(argument));
    candidates = candidates === undefined
      ? matching
      : new Set([...candidates].filter(rule => matching.has(rule)));
    if (candidates.size === 0) break;
  }
  return candidates;
}

interface PreparedInstanceRules {
  readonly selected: ReadonlyMap<string, readonly TypeRule[]>;
  readonly candidates: RuleCandidates;
}

// A module normally performs many instance queries against the same imported
// registry.  Selecting those declarations and constructing their rigid-head
// index is independent of the changing local proof context, so retain that
// immutable work until the kernel environment stamp changes.
const preparedInstanceRules = new WeakMap<Kernel, Map<string, PreparedInstanceRules>>();

/**
 * The class predicates the named instances supply. A requirement of that
 * shape, such as CommRing(S), is discharged by the instance search once S
 * is known, so parameter inference lets every other requirement fix S
 * before a lone local fact of that shape does.
 */
export function instancePredicates(kernel: Kernel, instanceNames: ReadonlySet<string>): ReadonlySet<string> {
  const index = typeIndex(kernel);
  // The names of a scope are one cached set; its predicates are kept with
  // it and recomputed when the index has grown since, as when an instance
  // declared later in the module is admitted.
  const cached = instancePredicateCache.get(instanceNames);
  if (cached && cached.stamp === index.stamp) return cached.predicates;
  const predicates = new Set<string>();
  for (const name of instanceNames) {
    const rule = index.byName.get(name);
    if (rule) predicates.add(rule.predicate);
  }
  instancePredicateCache.set(instanceNames, { stamp: index.stamp, predicates });
  return predicates;
}
const instancePredicateCache = new WeakMap<ReadonlySet<string>, { readonly stamp: string; readonly predicates: ReadonlySet<string> }>();

/**
 * Resolve evidence using only registered instance declarations.
 *
 * Search is first-order and indexed by the requested conclusion predicate.
 * Exact local evidence wins; global ambiguity is rejected. Per-context
 * tabling, active-goal cycle detection, and explicit limits prevent the
 * unbounded recursive behavior that can make type-class search unpredictable.
 */
export function prepareInstanceProver(
  kernel: Kernel,
  instanceNames: ReadonlySet<string>,
  assumptions: readonly Formula[] = [],
  facts: readonly Proof[] = [],
  limits: InstanceResolutionLimits = {},
  visibility?: ScopeVisibility,
): InstanceProver {
  const index = typeIndex(kernel);
  const registryKey = [...instanceNames].sort().join("\n");
  const kernelCache = preparedInstanceRules.get(kernel) ?? new Map<string, PreparedInstanceRules>();
  if (!preparedInstanceRules.has(kernel)) preparedInstanceRules.set(kernel, kernelCache);
  let prepared = kernelCache.get(registryKey);
  if (!prepared) {
    const mutable = new Map<string, TypeRule[]>();
    for (const name of instanceNames) {
      const rule = index.byName.get(name);
      if (!rule) continue;
      const bucket = mutable.get(rule.predicate) ?? [];
      bucket.push(rule);
      mutable.set(rule.predicate, bucket);
    }
    const selected = new Map([...mutable].map(([predicate, rules]) =>
      [predicate, Object.freeze(rules.sort((left, right) => left.name.localeCompare(right.name)))] as const));
    prepared = Object.freeze({ selected, candidates: prepareInstanceCandidateIndex(selected) });
    kernelCache.set(registryKey, prepared);
  }
  return prepareRuleProver(kernel, prepared.selected, assumptions, facts, true, limits,
    prepared.candidates, visibility) as InstanceProver;
}

type RuleCandidates = (predicate: string, arguments_: readonly (Term | undefined)[]) => readonly TypeRule[];

interface DiscriminationNode {
  readonly edges: Map<string, DiscriminationNode>;
  readonly rules: Set<TypeRule>;
}

const DISCRIMINATION_WILDCARD = "*";
const DISCRIMINATION_END = ")";

/**
 * Refine the conclusion-predicate index by rigid argument heads.  For each
 * query we select the most discriminating argument position, while retaining
 * every variable-headed rule as a wildcard.  This is an
 * elaborator optimization only: the resulting proof is still checked by Kernel.
 */
function prepareInstanceCandidateIndex(
  rulesByPredicate: ReadonlyMap<string, readonly TypeRule[]>,
): RuleCandidates {
  const indices = new Map<string, readonly DiscriminationNode[]>();
  for (const [predicate, rules] of rulesByPredicate) {
    const arity = rules[0]?.arguments.length ?? 0;
    const positions = Array.from({ length: arity }, discriminationNode);
    for (const rule of rules) insertRuleHeads(positions, rule);
    indices.set(predicate, Object.freeze(positions));
  }
  return (predicate, arguments_) => {
    const all = rulesByPredicate.get(predicate) ?? [];
    const positions = indices.get(predicate);
    if (!positions || positions.length !== arguments_.length) return all;
    const candidates = retrieveCandidates(positions, arguments_);
    return [...(candidates ?? new Set(all))].sort((left, right) => left.name.localeCompare(right.name));
  };
}

function discriminationNode(): DiscriminationNode {
  return { edges: new Map(), rules: new Set() };
}

function discriminationTokens(term: Term, variables: ReadonlySet<string> = new Set()): string[] {
  if (term.tag === "var" && variables.has(term.name)) return [DISCRIMINATION_WILDCARD];
  const value = naturalValue(term);
  if (value !== undefined) return [`nat:${value}`, DISCRIMINATION_END];
  if (term.tag === "var") return [`var:${term.name}`, DISCRIMINATION_END];
  return [`fn:${term.fn}/${term.args.length}`,
    ...term.args.flatMap(argument => discriminationTokens(argument, variables)), DISCRIMINATION_END];
}

function flexibleNaturalPattern(term: Term, variables: ReadonlySet<string>): boolean {
  if (term.tag !== "app") return false;
  return (term.fn === "succ" && naturalValue(term) === undefined &&
    [...freeTermVariables(term)].some(variable => variables.has(variable))) ||
    term.args.some(argument => flexibleNaturalPattern(argument, variables));
}

function insertDiscriminationRule(root: DiscriminationNode, tokens: readonly string[], rule: TypeRule): void {
  let node = root;
  for (const token of tokens) {
    let child = node.edges.get(token);
    if (!child) { child = discriminationNode(); node.edges.set(token, child); }
    node = child;
  }
  node.rules.add(rule);
}

function retrieveDiscriminationRules(root: DiscriminationNode, tokens: readonly string[]): Set<TypeRule> {
  const result = new Set<TypeRule>();
  const skipTerm = (position: number): number => {
    let depth = 0;
    for (let index = position; index < tokens.length; index += 1) {
      if (tokens[index] === DISCRIMINATION_END) {
        if (depth <= 1) return index + 1;
        depth -= 1;
      } else {
        // Variables and numerals have closing tokens too. Counting only
        // function heads cuts a compound target short at its first atom.
        depth += 1;
      }
    }
    return tokens.length;
  };
  const visit = (node: DiscriminationNode, position: number): void => {
    if (position === tokens.length) node.rules.forEach(rule => result.add(rule));
    const exact = node.edges.get(tokens[position] ?? "");
    if (exact) visit(exact, position + 1);
    const wildcard = node.edges.get(DISCRIMINATION_WILDCARD);
    if (wildcard && position < tokens.length) visit(wildcard, skipTerm(position));
  };
  visit(root, 0);
  return result;
}

/**
 * Provers for goals about terms the rules cannot take apart: a sum
 * bigSum(…) and a lifted lambda λ…(…), registered by lambda.ts. Each returns
 * a checked proof or nothing; the search treats it as a direct fact.
 */
export const refinementHooks: ((kernel: Kernel, predicate: string, args: readonly Term[], assumptions: readonly Formula[],
  facts: readonly Proof[], visibility?: ScopeVisibility) => Proof | undefined)[] = [];

const hookedHead = (term: Term): boolean => term.tag === "app" && (term.fn.startsWith("λ") || term.fn.endsWith(".bigSum"));

function prepareRuleProver(
  kernel: Kernel,
  rulesByPredicate: ReadonlyMap<string, readonly TypeRule[]>,
  assumptions: readonly Formula[],
  facts: readonly Proof[],
  rejectAmbiguity: boolean,
  configuredLimits: InstanceResolutionLimits = {},
  candidateRules?: RuleCandidates,
  visibility?: ScopeVisibility,
): RefinementProver | InstanceProver {
  const available = expandFacts(kernel, assumptions, facts, visibility);
  const naturality = rejectAmbiguity ? undefined : naturalMembershipRules(kernel, visibility);
  // Instances are selected by name before they reach this prover; the
  // certified type rules are selected here, by the declarations the scope sees.
  const selectRules = (rules: readonly TypeRule[]): readonly TypeRule[] =>
    rejectAmbiguity || visibility === undefined ? rules : rules.filter(rule => ruleVisible(rule, visibility));
  // Generalized induction hypotheses are local certified refinement rules.
  const localRules = new Map<string, TypeRule[]>();
  if (!rejectAmbiguity) for (const [index, item] of available.entries()) {
    if (item.formula.tag !== "forall") continue;
    for (const rule of compileTypeRules(kernel, `local_${index}`, item.proof, assumptions)) {
      if (rule.sideConditions) continue;
      localRules.set(rule.predicate, [...(localRules.get(rule.predicate) ?? []), rule]);
    }
  }
  const directFacts = new GoalTable<Proof>();
  const localPredicates = new Map<string, Map<string, AvailableFact>>();
  for (const item of available) {
    if (item.formula.tag !== "pred") continue;
    const key = refinementKey(item.formula.pred, item.formula.args);
    directFacts.set(goalKeys(item.formula.pred, item.formula.args), item.proof);
    // Repeated proofs of one local proposition are not distinct instance
    // choices. Index complete argument tuples, retaining ambiguity
    // when a partially specified request matches different tuples.
    const bucket = localPredicates.get(item.formula.pred) ?? new Map<string, AvailableFact>();
    bucket.set(key, item);
    localPredicates.set(item.formula.pred, bucket);
  }
  /**
   * The substitutions that complete a head match. A rule whose conclusion
   * binds every variable yields the match itself. Otherwise each remaining
   * variable must occur in a premise whose predicate is a binding predicate,
   * and the premise, most constrained first, is matched against the local
   * facts of that predicate, first-order and without inventing terms; at
   * most a bounded number of completions is enumerated, and a rule none of
   * whose premises can bind a variable yields nothing, as before.
   */
  const bindRuleVariables = (
    rule: TypeRule, matched: ReadonlyMap<string, Term>, variables: ReadonlySet<string>, depth = 0,
  ): Map<string, Term>[] => {
    if (rule.variables.every(variable => matched.has(variable))) return [new Map(matched)];
    const results: Map<string, Term>[] = [];
    let attempts = 0;
    const extend = (current: Map<string, Term>): void => {
      if (results.length >= 16 || attempts > 256) return;
      if (rule.variables.every(variable => current.has(variable))) { results.push(current); return; }
      const open = (term: Term): boolean => [...freeTermVariables(term)].some(name => variables.has(name) && !current.has(name));
      // A binding-predicate premise first, since only those bind; among them
      // the most constrained, the one sharing the most already-bound
      // variables. So Subgroup(H, G) binds H for a rule whose premise h ∈ H
      // comes earlier.
      const bound = (item: TypePremise): number => item.arguments.reduce((total, argument) =>
        total + [...freeTermVariables(argument)].filter(name => variables.has(name) && current.has(name)).length, 0);
      const binding = (item: TypePremise): number => isBindingPredicate(kernel, item.predicate, visibility) ? 1 : 0;
      const premise = rule.premises.filter(item => item.arguments.some(open))
        .sort((left, right) => binding(right) - binding(left) || bound(right) - bound(left))[0];
      if (!premise || !isBindingPredicate(kernel, premise.predicate, visibility)) return;
      const before = results.length;
      for (const fact of localPredicates.get(premise.predicate)?.values() ?? []) {
        if (fact.formula.tag !== "pred" || fact.formula.args.length !== premise.arguments.length) continue;
        attempts += 1;
        if (attempts > 256) return;
        const next = new Map(current);
        if (premise.arguments.every((argument, index) => matchTerm(argument, fact.formula.args[index]!, variables, next))) extend(next);
      }
      // No local fact has the premise's shape: the rules may still determine
      // its open arguments, as the guards of two factors determine the
      // endpoints of their composite. The completion is bounded in depth and
      // guarded against cycles.
      if (results.length === before && depth < 8) {
        const request = premise.arguments.map(argument => open(argument) ? undefined : instantiateRuleTerm(argument, current));
        if (request.every(argument => argument === undefined)) return;
        attempts += 1;
        const completed = resolve(premise.predicate, request, depth + 1);
        if (!completed) return;
        const next = new Map(current);
        if (premise.arguments.every((argument, index) => matchTerm(argument, completed.arguments[index]!, variables, next))) extend(next);
      }
    };
    extend(new Map(matched));
    return results;
  };
  const activeCompletions = new Set<string>();
  const memo = new GoalTable<Proof | false>();
  // A shared refinement prover keeps the proofs it found and the goals that
  // failed; a goal that failed while a query's search budget was exhausted
  // is remembered only within that query, since the failure may be the
  // budget's rather than the goal's.
  let negatives = new GoalTable<true>();
  let exhausted = false;
  // The goals of whole queries that ran out of budget, with the stamp of the
  // rules they searched. Asked again of the same rules, such a goal fails at
  // once instead of spending another budget from where the memo left it, so
  // the answer does not depend on how often it was asked; overload
  // resolution asks one goal for every expression that mentions its term.
  const exhaustedQueries = new GoalTable<string>();
  const outputMemo = new Map<string, InstanceSynthesisResult | false>();
  const active = new GoalTable<true>();
  // A registered-instance search counts every candidate it scans; a
  // refinement search counts only the rules whose conclusion matches a goal,
  // a few per goal, so its attempts are fewer and its default smaller.
  const limits = {
    maximumDepth: configuredLimits.maximumDepth ?? 64,
    maximumGoals: configuredLimits.maximumGoals ?? 4096,
    maximumRuleAttempts: configuredLimits.maximumRuleAttempts ?? (rejectAmbiguity ? 100_000 : 8192),
  };
  const counters = {
    goalsVisited: 0, memoHits: 0, rulesConsidered: 0,
    successfulCandidates: 0, maximumDepth: 0,
  };

  const enforce = (name: keyof typeof limits, value: number): void => {
    if (!rejectAmbiguity || value <= limits[name]) return;
    throw new InstanceResolutionLimitError(name, limits[name]);
  };

  // Tau also follows certified parameterized predicate rules. Unlike registered
  // instances, it previously had no search limits: a missing relational premise
  // could repeatedly grow its terms until canonical memo keys exhausted memory.
  // Bound automatic refinement search before constructing those keys. Returning
  // no evidence is safe; callers can supply an explicit checked proof instead.
  const refinementTermsFit = (arguments_: readonly Term[]): boolean => {
    const pending = [...arguments_];
    let visited = 0;
    while (pending.length) {
      if (++visited > 4096) return false;
      const term = pending.pop()!;
      if (term.tag === "app") pending.push(...term.args);
    }
    return true;
  };
  // Rules whose conclusion names the shape of the term, `f(x) ∈ B` for an
  // application, come before rules concluding about a bare variable, `x ∈ ℝ`
  // from a premise about x: a specific rule closes the goal at once, while
  // the general ones open premise searches of their own, and with enough
  // such rules visible those searches spend the budget before the specific
  // rule is reached. The order is a property of the rule set, not of the
  // declarations loaded, so a proof found alone is found in any larger
  // environment too.
  const bySpecificity = (rules: readonly TypeRule[]): readonly TypeRule[] => {
    if (rules.length < 2) return rules;
    let mixed = false;
    const first = rigidArguments(rules[0]!);
    for (let index = 1; index < rules.length && !mixed; index += 1) mixed = rigidArguments(rules[index]!) !== first;
    if (!mixed) return rules;
    return rules.map((rule, index) => ({ rule, index, rigid: rigidArguments(rule) }))
      .sort((left, right) => right.rigid - left.rigid || left.index - right.index).map(item => item.rule);
  };
  // The visible candidates of a rule list in specificity order, kept per
  // list and scope while the list is unchanged; a bucket grows in place, so
  // its length is part of the key.
  const orderedCandidates = (rules: readonly TypeRule[]): readonly TypeRule[] => {
    if (rejectAmbiguity) return bySpecificity(rules);
    const scope = visibility ?? everyScope;
    let byScope = orderedCandidateLists.get(rules);
    if (!byScope) { byScope = new WeakMap(); orderedCandidateLists.set(rules, byScope); }
    const cached = byScope.get(scope);
    if (cached && cached.length === rules.length) return cached.rules;
    const ordered = bySpecificity(selectRules(rules));
    byScope.set(scope, { length: rules.length, rules: ordered });
    return ordered;
  };
  // A member of S is a member of C under S ⊆ C, as a last resort for a
  // membership the rules do not place: v ∈ V.carrier from v ∈ S and a
  // registered Submodule(K, V, S). Never in the ambiguity-checked search.
  const subsets = rejectAmbiguity ? [] : subsetRules(kernel, available);
  const subsetsActive = new Set<string>();
  const solve = (wantedArguments: readonly Term[], wantedPredicate: string, depth = 0): Proof | undefined => {
    const found = solveCore(wantedArguments, wantedPredicate, depth);
    if (!found && wantedArguments.length === 2) {
      const separated = separationInclusion(kernel, pred(wantedPredicate, ...wantedArguments), assumptions);
      if (separated) return separated;
    }
    if (found || !subsets.length || wantedPredicate !== "in" || wantedArguments.length !== 2 || depth > 8) return found;
    // Only into the carrier of a structure, V.carrier: number sets such as
    // ℚ keep their own typing, so a cut A ⊆ ℚ adds no readings.
    const carrier = wantedArguments[1]!;
    if (carrier.tag !== "app" || carrier.fn.split(".").at(-1) !== "carrier") return found;
    const key = goalKeys(wantedPredicate, wantedArguments);
    if (subsetsActive.has(key)) return undefined;
    subsetsActive.add(key);
    try {
      for (const rule of subsets) {
        const statement = rule.formula;
        if (statement.tag !== "forall" || statement.body.tag !== "imp") continue;
        const conclusion = substituteFormula(statement.body.right, statement.variable, wantedArguments[0]!);
        if (conclusion.tag !== "pred" || conclusion.pred !== "in" || !sameTerms(conclusion.args, wantedArguments)) continue;
        const premise = substituteFormula(statement.body.left, statement.variable, wantedArguments[0]!);
        if (premise.tag !== "pred") continue;
        const evidence = solve(premise.args, premise.pred, depth + 1);
        if (!evidence) continue;
        const proof = impElim(forallElim(rule.proof, wantedArguments[0]!), evidence);
        memo.set(key, proof);
        return proof;
      }
    } finally { subsetsActive.delete(key); }
    return undefined;
  };
  const solveCore = (wantedArguments: readonly Term[], wantedPredicate: string, depth = 0): Proof | undefined => {
    const key = goalKeys(wantedPredicate, wantedArguments);
    const cached = memo.get(key);
    if (cached) { counters.memoHits += 1; return cached; }
    if (cached === false || negatives.get(key)) { counters.memoHits += 1; return undefined; }
    const direct = directFacts.get(key);
    if (direct) { memo.set(key, direct); return direct; }
    if (!rejectAmbiguity && refinementHooks.length && wantedArguments.some(hookedHead) && !active.get(key)) {
      active.set(key, true);
      try {
        for (const hook of refinementHooks) {
          const proof = hook(kernel, wantedPredicate, wantedArguments, assumptions, facts, visibility);
          if (proof) { memo.set(key, proof); return proof; }
        }
      } finally { active.delete(key); }
    }
    // `n ∈ ℕ` from `Nat(n)` by the library's `nat.omega`: a guard stated
    // either way is met by a fact stated the other way.
    if (!rejectAmbiguity && naturality?.omega && wantedPredicate === naturality.membership && wantedArguments.length === 2 &&
        termCanonical(wantedArguments[1]!) === termCanonical(naturality.omega.carrier)) {
      const natural = solve([wantedArguments[0]!], naturality.natural, depth + 1);
      if (natural) {
        const proof = impElim(iffElimLeft(at(theorem(naturality.omega.name), wantedArguments[0]!)), natural);
        memo.set(key, proof);
        return proof;
      }
    }
    if (!rejectAmbiguity && !refinementTermsFit(wantedArguments)) { exhausted = true; return undefined; }
    if (!rejectAmbiguity && (depth > 256 || counters.goalsVisited >= limits.maximumGoals ||
      counters.rulesConsidered >= limits.maximumRuleAttempts)) { exhausted = true; return undefined; }
    if (active.get(key)) return undefined;
    counters.goalsVisited += 1;
    counters.maximumDepth = Math.max(counters.maximumDepth, depth);
    enforce("maximumGoals", counters.goalsVisited);
    enforce("maximumDepth", depth);
    active.set(key, true);
    try {
      // A large numeral is typed in logarithmic depth without entering the
      // general rule loop, whose other rules can send a numeral down a
      // descent by ones. An even k is f(2, k/2) for a closure rule f whose
      // value the kernel recomputes; an odd k is succ(k - 1) by a successor
      // rule. Small numerals keep the successor chain other code expects.
      // The chain descends to a smaller numeral at every step, so it is
      // not charged against the search depth. Above 128 binary digits the
      // numeral is split in two halves instead, k = q * 2^h + r with q, 2^h,
      // and r of about half the digits, so the certificate's nesting grows
      // with the logarithm of the digit count and a literal of any length
      // is typed by these rules alone.
      const numeral = wantedArguments.length === 1 ? naturalValue(wantedArguments[0]!) : undefined;
      // A literal in a fixed carrier, `k ∈ ℕ`, goes through the rule that
      // reads membership off the literal's soft type, `Nat(n) → n ∈ ω`.
      const member = wantedArguments.length === 2 && wantedPredicate === "in" ? naturalValue(wantedArguments[0]!) : undefined;
      if (member !== undefined && member > NUMERAL_CHAIN_LIMIT) {
        for (const rule of selectRules(rulesByPredicate.get(wantedPredicate) ?? [])) {
          const subject = rule.arguments[0];
          const condition = rule.conditions[0];
          if (rule.arguments.length !== 2 || subject?.tag !== "var" || rule.conditions.length !== 1 ||
            rule.variables.length !== 1 || rule.variables[0] !== subject.name ||
            !sameTerms([rule.arguments[1]!], [wantedArguments[1]!]) ||
            condition?.tag !== "pred" || condition.args.length !== 1 ||
            condition.args[0]!.tag !== "var" || condition.args[0]!.name !== subject.name) continue;
          const evidence = solve([wantedArguments[0]!], condition.pred, depth);
          if (!evidence) continue;
          let proof = at(rule.proof, wantedArguments[0]!);
          if (rule.transform === "iffRight") proof = iffElimRight(proof);
          if (rule.transform === "iffLeft") proof = iffElimLeft(proof);
          proof = projectRuleConclusion(impElim(proof, evidence), rule);
          let conclusion: Formula;
          try { conclusion = kernel.checkProof(proof, assumptions); } catch { continue; }
          if (conclusion.tag !== "pred" || conclusion.pred !== wantedPredicate || !sameTerms(conclusion.args, wantedArguments)) continue;
          memo.set(key, proof);
          return proof;
        }
      }
      if (numeral !== undefined && numeral > NUMERAL_CHAIN_LIMIT) {
        const digits = numeral.toString(2).length;
        let pair: readonly [bigint, bigint] | undefined;
        let single: bigint | undefined;
        if (digits <= 128) {
          if (numeral % 2n === 0n) pair = [2n, numeral / 2n]; else single = numeral - 1n;
        } else {
          const half = BigInt(Math.ceil(digits / 2));
          const block = 1n << half;
          const low = numeral % block;
          pair = low === 0n ? [numeral / block, block] : [numeral - low, low];
        }
        const placeholder = "__numeral";
        const applyRule = (rule: TypeRule, candidate: Term, bindings: ReadonlyMap<string, Term>): Proof | undefined => {
          let equation: Proof;
          // Native successor, addition, and multiplication need a handful of
          // steps; a bounded budget stops an unrelated closure function such
          // as a binomial coefficient from being evaluated as a candidate.
          try { equation = kernel.proveComputation(candidate, wantedArguments[0]!, NUMERAL_RULE_FUEL); } catch { return undefined; }
          const evidence: Proof[] = [];
          for (const condition of rule.conditions) {
            if (condition.tag !== "pred" || condition.args[0]!.tag !== "var") return undefined;
            const found = solve([bindings.get(condition.args[0]!.name)!], wantedPredicate, depth);
            if (!found) return undefined;
            evidence.push(found);
          }
          let proof = at(rule.proof, ...rule.variables.map(variable => bindings.get(variable)!));
          for (const premise of evidence) proof = impElim(proof, premise);
          const conclusion = kernel.checkProof(proof, assumptions);
          if (conclusion.tag !== "pred" || conclusion.pred !== wantedPredicate || !sameTerms(conclusion.args, [candidate])) return undefined;
          return eqElim(equation, placeholder, pred(wantedPredicate, v(placeholder)), proof);
        };
        const numeralRules = [...selectRules(rulesByPredicate.get(wantedPredicate) ?? [])]
          .sort((left, right) => Number(numeralRulePriority(right)) - Number(numeralRulePriority(left)));
        for (const rule of numeralRules) {
          const head = rule.arguments[0];
          if (rule.arguments.length !== 1 || head?.tag !== "app") continue;
          if (!rule.conditions.every(condition => condition.tag === "pred" && condition.pred === wantedPredicate &&
            condition.args.length === 1 && condition.args[0]!.tag === "var")) continue;
          if (!head.args.every(argument => argument.tag === "var")) continue;
          const variables = head.args.map(argument => (argument as { name: string }).name);
          if (new Set(variables).size !== variables.length || rule.variables.some(variable => !variables.includes(variable))) continue;
          let proof: Proof | undefined;
          if (pair && head.args.length === 2 && rule.conditions.length === 2) {
            proof = applyRule(rule, app(head.fn, nat(pair[0]), nat(pair[1])),
              new Map([[variables[0]!, nat(pair[0])], [variables[1]!, nat(pair[1])]]));
          } else if (single !== undefined && head.args.length === 1 && rule.conditions.length === 1) {
            proof = applyRule(rule, app(head.fn, nat(single)), new Map([[variables[0]!, nat(single)]]));
          }
          if (!proof) continue;
          memo.set(key, proof);
          return proof;
        }
      }
      const solutions: { readonly name: string; readonly proof: Proof }[] = [];
      const candidates = orderedCandidates(candidateRules?.(wantedPredicate, wantedArguments) ??
        rulesByPredicate.get(wantedPredicate) ?? []);
      // A refinement goal is charged only for the rules whose conclusion
      // matches it: the rules the head index leaves out, and those it admits
      // whose conclusion has another shape, are rejected without a search
      // and cost nothing. So the point at which a search gives up depends on
      // the rules that could prove its goals, and not on how many unrelated
      // rules the scope's imports bring.
      for (const rule of [...(localRules.get(wantedPredicate) ?? []), ...candidates]) {
        if (!rejectAmbiguity && counters.rulesConsidered >= limits.maximumRuleAttempts) { exhausted = true; return undefined; }
        if (rejectAmbiguity) {
          counters.rulesConsidered += 1;
          enforce("maximumRuleAttempts", counters.rulesConsidered);
        }
        const matched = new Map<string, Term>();
        const variables = ruleVariables(rule);
        if (rule.arguments.length !== wantedArguments.length ||
            !rule.arguments.every((argument, index) =>
              matchTerm(argument, wantedArguments[index]!, variables, matched))) continue;
        if (!rejectAmbiguity) counters.rulesConsidered += 1;
        let found = false;
        for (const substitution of bindRuleVariables(rule, matched, variables, depth)) {
          // Relieve premises before allocating losing candidates' certificates.
          // Every completed application is still checked by the kernel below.
          const evidence: Proof[] = [];
          for (const condition of rule.conditions) {
            const premise = proveInstantiatedCondition(condition, substitution,
              (arguments_, predicate) => solve(arguments_, predicate, depth + 1));
            if (!premise) break;
            evidence.push(premise);
          }
          if (evidence.length !== rule.conditions.length) continue;
          let proof = at(rule.proof, ...rule.variables.map(variable => substitution.get(variable)!));
          if (rule.transform === "iffRight") proof = iffElimRight(proof);
          if (rule.transform === "iffLeft") proof = iffElimLeft(proof);
          for (const premise of evidence) proof = impElim(proof, premise);
          proof = projectRuleConclusion(proof, rule);
          const conclusion = kernel.checkProof(proof, assumptions);
          if (conclusion.tag === "pred" && conclusion.pred === wantedPredicate &&
            sameTerms(conclusion.args, wantedArguments)) {
            counters.successfulCandidates += 1;
            solutions.push({ name: rule.name, proof });
            found = true;
            break;
          }
        }
        // The goal is fully specified, so every candidate that succeeds
        // proves the same proposition: `CommRing(complexRing)` by its own
        // instance and by the field-to-ring bridge is one fact, not two
        // choices. The first candidate in specificity order is taken; the
        // rules are the same in every scope that sees them, so the choice is
        // deterministic. A request with open arguments, which different
        // instances may complete differently, keeps its ambiguity check in
        // `complete` below.
        if (found) break;
      }
      if (solutions[0]) {
        memo.set(key, solutions[0].proof);
        return solutions[0].proof;
      }
      // A membership premise of an instance that no instance proves is left
      // to the certified type rules, as `with *` leaves it: the objects
      // F(a) ∈ obj(D) of a functor's image are typed this way. Sort premises
      // keep their registry-only discipline, so that instances distinguished
      // by a sort premise stay distinct.
      if (rejectAmbiguity && depth > 0 && wantedPredicate === "in") {
        const fallback = typeRuleProver().prove(wantedArguments.at(-1)!, wantedPredicate, wantedArguments.slice(0, -1));
        if (fallback) { memo.set(key, fallback); return fallback; }
      }
    } finally {
      active.delete(key);
    }
    if (rejectAmbiguity || !exhausted) memo.set(key, false); else negatives.set(key, true);
    return undefined;
  };
  let typeRules: RefinementProver | undefined;
  const typeRuleProver = (): RefinementProver => typeRules ??=
    prepareRuleProver(kernel, typeIndex(kernel).byPredicate, assumptions, facts, false, {}, undefined, visibility) as RefinementProver;
  const resolve = (
    wantedPredicate: string, wantedArguments: readonly (Term | undefined)[], depth = 0,
  ): InstanceSynthesisResult | undefined => {
    if (!wantedArguments.some(argument => argument === undefined)) {
      const concrete = wantedArguments as readonly Term[];
      const proof = solve(concrete, wantedPredicate, depth);
      return proof ? { arguments: concrete, proof, instance: "exact" } : undefined;
    }

    const outputKey = `${wantedPredicate}:${wantedArguments.map(argument =>
      argument === undefined ? "_" : termCanonical(argument)).join("|")}`;
    const cached = outputMemo.get(outputKey);
    if (cached !== undefined) { counters.memoHits += 1; return cached || undefined; }
    if (activeCompletions.has(outputKey)) return undefined;
    activeCompletions.add(outputKey);
    try {
      return complete(wantedPredicate, wantedArguments, outputKey, depth)[0];
    } finally {
      activeCompletions.delete(outputKey);
    }
  };
  const complete = (
    wantedPredicate: string, wantedArguments: readonly (Term | undefined)[], outputKey: string, depth: number,
    limit = 1,
  ): InstanceSynthesisResult[] => {
    counters.goalsVisited += 1;
    enforce("maximumGoals", counters.goalsVisited);

    if (!rejectAmbiguity && (counters.goalsVisited >= limits.maximumGoals ||
      counters.rulesConsidered >= limits.maximumRuleAttempts)) return [];
    const direct = [...(localPredicates.get(wantedPredicate)?.values() ?? [])].filter(item => item.formula.tag === "pred" &&
      item.formula.args.length === wantedArguments.length &&
      wantedArguments.every((argument, index) => argument === undefined ||
        sameTerms([argument], [item.formula.tag === "pred" ? item.formula.args[index]! : argument])));
    if (direct.length > 1 && rejectAmbiguity) throw new InstanceResolutionError({
      predicate: wantedPredicate,
      arguments: direct[0]!.formula.tag === "pred" ? direct[0]!.formula.args : [],
      candidates: direct.map((_, index) => `local evidence ${index + 1}`),
    });
    if (direct[0]?.formula.tag === "pred") {
      const result = { arguments: direct[0].formula.args, proof: direct[0].proof, instance: "local evidence" };
      outputMemo.set(outputKey, result);
      return [result];
    }

    const solutions: InstanceSynthesisResult[] = [];
    for (const rule of selectRules(candidateRules?.(wantedPredicate, wantedArguments) ??
      rulesByPredicate.get(wantedPredicate) ?? [])) {
      if (rejectAmbiguity) {
        counters.rulesConsidered += 1;
        enforce("maximumRuleAttempts", counters.rulesConsidered);
      }
      if (rule.arguments.length !== wantedArguments.length) continue;
      const matched = new Map<string, Term>();
      const variables = ruleVariables(rule);
      if (!wantedArguments.every((argument, index) => argument === undefined ||
        matchTerm(rule.arguments[index]!, argument, variables, matched))) continue;
      if (!rejectAmbiguity) counters.rulesConsidered += 1;
      for (const substitution of bindRuleVariables(rule, matched, variables, depth)) {
        const concrete = rule.arguments.map(argument => instantiateRuleTerm(argument, substitution));
        if (concrete.some(argument => argument === undefined)) continue;
        const evidence: Proof[] = [];
        for (const condition of rule.conditions) {
          const found = proveInstantiatedCondition(condition, substitution,
            (arguments_, predicate) => solve(arguments_, predicate, depth + 1));
          if (!found) break;
          evidence.push(found);
        }
        if (evidence.length !== rule.conditions.length) continue;
        let proof = at(rule.proof, ...rule.variables.map(variable => substitution.get(variable)!));
        if (rule.transform === "iffRight") proof = iffElimRight(proof);
        if (rule.transform === "iffLeft") proof = iffElimLeft(proof);
        for (const premise of evidence) proof = impElim(proof, premise);
        proof = projectRuleConclusion(proof, rule);
        const conclusion = kernel.checkProof(proof, assumptions);
        const concreteArguments = concrete as readonly Term[];
        if (conclusion.tag === "pred" && conclusion.pred === wantedPredicate &&
          sameTerms(conclusion.args, concreteArguments)) {
          counters.successfulCandidates += 1;
          solutions.push({ arguments: concreteArguments, proof, instance: rule.name });
          break;
        }
      }
      if (!rejectAmbiguity && solutions.length >= limit) break;
    }
    // Two instances that complete the open arguments the same way prove one
    // proposition, and the first in specificity order stands for it; the
    // request is ambiguous only when they complete it differently.
    const distinct = solutions.filter((item, index) =>
      solutions.findIndex(other => sameTerms(other.arguments, item.arguments)) === index);
    if (distinct.length > 1 && rejectAmbiguity) throw new InstanceResolutionError({
      predicate: wantedPredicate,
      arguments: solutions[0]!.arguments,
      candidates: distinct.map(item => item.instance),
    });
    outputMemo.set(outputKey, solutions[0] ?? false);
    return rejectAmbiguity ? distinct : solutions;
  };
  const prover = {
    visibility,
    // A prepared refinement prover answers many queries for one tactic; the
    // search budget is per query, while the memo of solved goals is shared.
    prove: (term: Term, predicate: string, parameters: readonly Term[] = []) => {
      const goal = [...parameters, term];
      if (rejectAmbiguity) return solve(goal, predicate);
      counters.goalsVisited = 0; counters.rulesConsidered = 0; negatives = new GoalTable<true>(); exhausted = false;
      const key = goalKeys(predicate, goal);
      const stamp = indices.get(kernel)?.stamp;
      if (stamp !== undefined && exhaustedQueries.get(key) === stamp) { counters.memoHits += 1; return undefined; }
      const proof = solve(goal, predicate);
      if (!proof && exhausted && stamp !== undefined && indices.get(kernel)?.stamp === stamp) exhaustedQueries.set(key, stamp);
      return proof;
    },
    complete: (predicate: string, arguments_: readonly (Term | undefined)[]) => {
      if (!rejectAmbiguity) { counters.goalsVisited = 0; counters.rulesConsidered = 0; negatives = new GoalTable<true>(); exhausted = false; }
      return resolve(predicate, arguments_);
    },
    // Several completions, for a caller that must try alternatives: the
    // endpoints of one guard may be completed in more than one way, and only
    // one of them may let a later guard complete.
    completions: (predicate: string, arguments_: readonly (Term | undefined)[], limit = 8): InstanceSynthesisResult[] => {
      if (!rejectAmbiguity) { counters.goalsVisited = 0; counters.rulesConsidered = 0; negatives = new GoalTable<true>(); exhausted = false; }
      if (!arguments_.some(argument => argument === undefined)) {
        const single = resolve(predicate, arguments_);
        return single ? [single] : [];
      }
      const outputKey = `${predicate}:${limit}:${arguments_.map(argument =>
        argument === undefined ? "_" : termCanonical(argument)).join("|")}`;
      if (activeCompletions.has(outputKey)) return [];
      activeCompletions.add(outputKey);
      try {
        return complete(predicate, arguments_, outputKey, 0, limit);
      } finally {
        activeCompletions.delete(outputKey);
      }
    },
    ...(rejectAmbiguity ? {
      resolve,
      stats: (): InstanceResolutionStats => Object.freeze({ ...counters }),
    } : {}),
  };
  return Object.freeze(prover) as RefinementProver | InstanceProver;
}

const everyScope: object = {};
const orderedCandidateLists = new WeakMap<readonly TypeRule[], WeakMap<object, { readonly length: number; readonly rules: readonly TypeRule[] }>>();

function instantiateRuleTerm(term: Term, substitution: ReadonlyMap<string, Term>): Term | undefined {
  // Simultaneous substitution: caller variables inside a replacement must
  // not be substituted again as if they were the instance's pattern binders.
  if (term.tag === "var") return substitution.get(term.name);
  if (term.tag === "nat") return term;
  const args: Term[] = [];
  for (const argument of term.args) {
    const instantiated = instantiateRuleTerm(argument, substitution);
    if (!instantiated) return undefined;
    args.push(instantiated);
  }
  return args.every((argument, index) => argument === term.args[index]) ? term : app(term.fn, ...args);
}

/**
 * A refinement goal as the solver's tables key it: the predicate and, per
 * argument, a numeral's value or the term's canonical form. Canonical forms
 * are cached per node, so the strings carry their hashes, and a table keyed
 * level by level on them looks a goal up without building a composite key.
 */
type GoalKeys = readonly string[];
function goalKeys(predicate: string, arguments_: readonly Term[]): GoalKeys {
  const keys: string[] = [predicate];
  for (const term of arguments_) {
    const value = naturalValue(term);
    keys.push(value === undefined ? termCanonical(term) : `#nat:${value}`);
  }
  return keys;
}

interface GoalNode<V> { value?: V; children?: Map<string, GoalNode<V>> }
class GoalTable<V> {
  private readonly root: GoalNode<V> = {};
  get(keys: GoalKeys): V | undefined {
    let node: GoalNode<V> | undefined = this.root;
    for (const key of keys) {
      node = node.children?.get(key);
      if (!node) return undefined;
    }
    return node.value;
  }
  set(keys: GoalKeys, value: V): void {
    let node = this.root;
    for (const key of keys) {
      if (!node.children) node.children = new Map();
      let next = node.children.get(key);
      if (!next) { next = {}; node.children.set(key, next); }
      node = next;
    }
    node.value = value;
  }
  delete(keys: GoalKeys): void {
    let node: GoalNode<V> | undefined = this.root;
    for (const key of keys) {
      node = node.children?.get(key);
      if (!node) return;
    }
    node.value = undefined;
  }
}

function refinementKey(predicate: string, arguments_: readonly Term[]): string {
  return `${predicate}:${arguments_.map(term => {
    const value = naturalValue(term);
    return value === undefined ? termCanonical(term) : `#nat:${value}`;
  }).join("|")}`;
}

export function inferSoftTypes(
  kernel: Kernel,
  term: Term,
  assumptions: readonly Formula[] = [],
  facts: readonly Proof[] = [],
  visibility?: ScopeVisibility,
): readonly SoftTypeResult[] {
  const prover = prepareRefinementProver(kernel, assumptions, facts, visibility);
  return [...typeIndex(kernel).byPredicate.keys()].sort().flatMap(predicate => {
    const proof = prover.prove(term, predicate);
    return proof ? [{ predicate, proof }] : [];
  });
}

/**
 * The sorts among `predicates` that a visible typing rule gives every
 * value of the function applied in `term`: a rule `∀ x…, P₁(…) → … →
 * S(fn(x…))` over distinct variable arguments whose premises are facts
 * about those variables alone, each premise argument a variable of the
 * rule or a closed term, as `rationalCut.real` gives `Real(rationalCut(q))`
 * from `Rational(q)` and `cardinality.nat` gives `Nat(cardinality(A))`
 * from `Finite(A)`. The rule's premises are not checked here; the sort is
 * a reading of the notation around the value, and its evidence is a proof
 * obligation. The rules are found by the head index of the predicate, so a
 * lookup costs the rules of that one function, not of the sort. A rule
 * with a side condition, `leading ≠ 0` before `Nat(sturmLength(leading,
 * cs))`, counts only where the condition at the term's arguments is among
 * `facts`, the facts in scope. With `carrierSort`, a rule concluding
 * membership in a carrier, `z ∈ ℂ → complexRe(z) ∈ ℝ`, gives the sort
 * that `carrierSort` names for its carrier, found by the head index of
 * membership the same way.
 */
export function functionValueSorts(
  kernel: Kernel, term: Term, predicates: readonly string[], visibility?: ScopeVisibility,
  facts: readonly Formula[] = [], carrierSort?: (carrier: Term) => string | undefined,
): string[] {
  if (term.tag !== "app" || term.args.length === 0) return [];
  const index = typeIndex(kernel);
  const fn = term.fn;
  const closed = (argument: Term, variables: readonly string[]): boolean =>
    argument.tag === "var" ? !variables.includes(argument.name)
      : argument.tag !== "app" || argument.args.every(item => closed(item, variables));
  let stated: Set<string> | undefined;
  const typesValue = (rule: TypeRule, arity = 1): boolean => {
    const [head] = rule.arguments;
    if (!ruleVisible(rule, visibility) || rule.arguments.length !== arity || head?.tag !== "app" ||
        head.fn !== fn || head.args.length === 0) return false;
    const seen = new Set<string>();
    for (const argument of head.args) {
      if (argument.tag !== "var" || !rule.variables.includes(argument.name) || seen.has(argument.name)) return false;
      seen.add(argument.name);
    }
    if (!rule.premises.every(premise => premise.arguments.every(argument =>
      (argument.tag === "var" && rule.variables.includes(argument.name)) || closed(argument, rule.variables)))) return false;
    if (!rule.sideConditions) return true;
    stated ??= new Set(facts.map(formulaCanonical));
    const substitution = new Map(head.args.map((argument, position) => [(argument as { name: string }).name, term.args[position]!]));
    return rule.sideConditions.every(position => {
      const condition = rule.conditions[position]!;
      if (![...freeFormulaVariables(condition)].every(name => seen.has(name) || !rule.variables.includes(name))) return false;
      const instance = instantiateFormula(condition, substitution);
      // A fact in scope states it, or it is a disequality of distinct
      // numerals, 1 ≠ 0, which the kernel proves outright.
      return instance !== undefined &&
        (stated!.has(formulaCanonical(instance)) || proveLiteralDistinctnessGoal(kernel, instance) !== undefined);
    });
  };
  const token = headToken(term, noVariables)!;
  const candidates = (predicate: string): Iterable<TypeRule> => {
    const positions = index.heads.get(predicate);
    if (positions === undefined) return [];
    if (positions === null || positions.length !== 1) return index.byPredicate.get(predicate) ?? [];
    return positions[0]!.byHead.get(token) ?? [];
  };
  const found = predicates.filter(predicate => [...candidates(predicate)].some(rule => typesValue(rule)) ||
    (index.sided.get(`${predicate}|${fn}`) ?? []).some(rule => typesValue(rule)));
  if (!carrierSort || found.length === predicates.length) return found;
  const membership = index.heads.get("in");
  const rules = membership && membership.length === 2 ? membership[0]!.byHead.get(token) : undefined;
  if (!rules) return found;
  for (const rule of rules) {
    const carrier = rule.arguments[1];
    if (rule.predicate !== "in" || !carrier || !closed(carrier, rule.variables)) continue;
    const sort = carrierSort(carrier);
    if (sort === undefined || !predicates.includes(sort) || found.includes(sort) || !typesValue(rule, 2)) continue;
    found.push(sort);
  }
  return found;
}

export function softTypeReport(kernel: Kernel): readonly SoftTypeRuleReport[] {
  return [...typeIndex(kernel).byPredicate.values()].flat().map(rule => ({
    name: rule.name,
    variables: [...rule.variables],
    premises: rule.premises.map(item => ({ predicate: item.predicate, arguments: item.arguments.map(canonical) })),
    conclusion: { predicate: rule.predicate, arguments: rule.arguments.map(canonical) },
  })).sort((left, right) => left.name.localeCompare(right.name));
}

export function checkSoftType(
  kernel: Kernel,
  term: Term,
  predicate: string,
  assumptions: readonly Formula[] = [],
  facts: readonly Proof[] = [],
  visibility?: ScopeVisibility,
): Proof {
  const proof = proveSoftType(kernel, term, predicate, assumptions, facts, visibility);
  if (proof) return proof;
  const index = typeIndex(kernel);
  throw new SoftTypeError({
    term,
    expected: predicate,
    inferred: inferSoftTypes(kernel, term, assumptions, facts, visibility).map(item => item.predicate),
    candidateRules: (index.byPredicate.get(predicate) ?? []).filter(rule => ruleVisible(rule, visibility)).map(rule => rule.name),
  });
}

function typeIndex(kernel: Kernel): TypeIndex {
  // A definition's properties are fixed when it is made, so the counts of
  // theorems, axioms, and definitions identify the environment, and a
  // refresh examines only the declarations admitted since the last one.
  const stamp = `${kernel.theorems.size}:${kernel.axioms.size}:${kernel.definitions.size}`;
  let index = indices.get(kernel);
  if (index?.stamp === stamp) return index;
  if (!index || kernel.theorems.size < index.theoremCount || kernel.axioms.size < index.axiomCount ||
      kernel.definitions.size < index.definitionCount) {
    index = {
      stamp: "", theoremCount: 0, axiomCount: 0, definitionCount: 0, propertyCount: 0,
      processed: new Set(), byPredicate: new Map(), byName: new Map(), heads: new Map(), sided: new Map(),
    };
    indices.set(kernel, index);
  }
  const addRule = (rule: TypeRule): void => {
    if (rule.sideConditions) {
      const [head] = rule.arguments;
      if (rule.arguments.length !== 1 || head?.tag !== "app") return;
      const key = `${rule.predicate}|${head.fn}`;
      index!.sided.set(key, [...(index!.sided.get(key) ?? []), rule]);
      return;
    }
    index!.byName.set(rule.name, rule);
    // Insert at the sorted position.
    let bucket = index!.byPredicate.get(rule.predicate) as TypeRule[] | undefined;
    if (!bucket) { bucket = []; index!.byPredicate.set(rule.predicate, bucket); }
    let low = 0;
    let high = bucket.length;
    while (low < high) {
      const middle = (low + high) >> 1;
      if (bucket[middle]!.name.localeCompare(rule.name) < 0) low = middle + 1; else high = middle;
    }
    bucket.splice(low, 0, rule);
    indexRuleHeads(index!.heads, rule);
  };
  const add = (name: string, proof: Proof, origin: string): void => {
    if (index!.processed.has(name)) return;
    index!.processed.add(name);
    const rules = compileTypeRules(kernel, name, proof);
    if (rules.length) { for (const rule of rules) addRule({ ...rule, origin }); return; }
    // Atomic equivalences include the foundational Nat ↔ membership-in-ω
    // bridge needed by parameterized datatype constructors.
    let formula = kernel.checkProof(proof);
    const variables: string[] = [];
    while (formula.tag === "forall") { variables.push(formula.variable); formula = formula.body; }
    if (formula.tag !== "iff" || formula.left.tag !== "pred" || formula.right.tag !== "pred") return;
    // A direction whose conclusion is bare, `x ∈ A` or `A ⊆ B` over the
    // quantified variables alone, answers every goal of its predicate; when
    // its premise is a membership too, or has the same predicate, as in
    // `{x} ⊆ A ↔ x ∈ A` and `𝒫(A) ⊆ 𝒫(B) ↔ A ⊆ B`, the rule only climbs to
    // an ever larger goal. Such a direction is not a rule; `n ∈ ω → Nat(n)`
    // and its like still are.
    const bare = (side: Formula): boolean => side.tag === "pred" &&
      side.args.every(term => term.tag === "var" && variables.includes(term.name));
    const climbs = (premise: Formula, conclusion: Formula): boolean => bare(conclusion) &&
      conclusion.tag === "pred" && premise.tag === "pred" && (conclusion.pred === "in" || conclusion.pred === premise.pred);
    for (const [premise, conclusion, transform, suffix] of [
      [formula.left, formula.right, "iffLeft", "forward"],
      [formula.right, formula.left, "iffRight", "backward"],
    ] as const) if (!climbs(premise, conclusion)) addRule({ name: `${name}.${suffix}`, variables,
      conditions: [premise], premises: [{ predicate: premise.pred, arguments: premise.args }],
      predicate: conclusion.pred, arguments: conclusion.args, proof, transform, origin });
  };
  let theoremIndex = 0;
  for (const name of kernel.theorems.keys()) { if (theoremIndex++ >= index.theoremCount) add(name, theorem(name), name); }
  let axiomIndex = 0;
  for (const name of kernel.axioms.keys()) { if (axiomIndex++ >= index.axiomCount) add(name, axiom(name), name); }
  let definitionIndex = 0;
  for (const [name, record] of kernel.definitions) {
    if (definitionIndex++ < index.definitionCount) continue;
    for (const property of record.properties.keys()) {
      add(`${name}.${property}`, definition(name, property), name);
      // A transparent predicate alias P(x) := Q(x) contributes the direct
      // proof-producing Tau edge Q(x) → P(x).  This is an indexed, constant
      // candidate lookup, not a recursive class or instance enumeration.
      if (record.kind !== "predicate" || property !== "equation") continue;
      const variables = record.parameters.map(v);
      const instantiated = at(definition(name, property), ...variables);
      const equivalence = kernel.checkProof(instantiated);
      if (equivalence.tag !== "iff" || equivalence.left.tag !== "pred" ||
          equivalence.left.pred !== name || equivalence.right.tag !== "pred") continue;
      const aliasName = `${name}.${property}.tau_alias`;
      if (index!.processed.has(aliasName)) continue;
      index!.processed.add(aliasName);
      addRule({
        name: aliasName,
        variables: [...record.parameters],
        conditions: [equivalence.right],
        premises: [{ predicate: equivalence.right.pred, arguments: equivalence.right.args }],
        predicate: equivalence.left.pred,
        arguments: equivalence.left.args,
        proof: definition(name, property),
        transform: "iffRight",
        origin: name,
      });
    }
  }
  index.stamp = stamp;
  index.theoremCount = kernel.theorems.size;
  index.axiomCount = kernel.axioms.size;
  index.definitionCount = kernel.definitions.size;
  index.propertyCount = 0;
  return index;
}

function projectRuleConclusion(proof: Proof, rule: TypeRule): Proof {
  for (const step of rule.projection ?? []) proof = step === "left" ? andElimLeft(proof) : andElimRight(proof);
  return proof;
}

/**
 * The refinement rules a statement yields: one for a predicate conclusion,
 * and one for each predicate conjunct of a conjunctive conclusion that
 * mentions an applied term, as the selection law of a defined value does.
 * A conjunct over bare variables alone, `x ∈ A ∧ …`, answers every goal of
 * its predicate and is not a rule.
 */
/**
 * A local fact whose quantifiers and premises alternate, ∀ u, u ∈ S → ∀ v,
 * v ∈ S → u + v ∈ S, as its prenex form ∀ u, ∀ v, u ∈ S → v ∈ S → u + v ∈ S,
 * with the proof of that form; undefined when it has no alternation.
 */
function prenexFact(kernel: Kernel, proof: Proof, assumptions: readonly Formula[]): Proof | undefined {
  let formula = kernel.checkProof(proof, assumptions);
  const steps: ({ readonly variable: string } | { readonly premise: Formula })[] = [];
  const taken = new Set([...assumptions.flatMap(item => [...freeFormulaVariables(item)]), ...freeFormulaVariables(formula)]);
  let alternates = false, sawPremise = false;
  for (let index = 0; formula.tag === "forall" || formula.tag === "imp"; index += 1) {
    if (formula.tag === "forall") {
      if (sawPremise) alternates = true;
      let fresh = `__rule${index}`;
      while (taken.has(fresh)) fresh += "_";
      taken.add(fresh);
      steps.push({ variable: fresh });
      formula = substituteFormula(formula.body, formula.variable, v(fresh));
    } else {
      sawPremise = true;
      steps.push({ premise: formula.left });
      formula = formula.right;
    }
  }
  if (!alternates) return undefined;
  let body = proof;
  for (const step of steps) body = "variable" in step ? forallElim(body, v(step.variable)) : impElim(body, assume(step.premise));
  const premises = steps.flatMap(step => "premise" in step ? [step.premise] : []);
  const variables = steps.flatMap(step => "variable" in step ? [step.variable] : []);
  body = premises.reduceRight<Proof>((inner, premise) => impIntro(premise, inner), body);
  body = variables.reduceRight<Proof>((inner, variable) => forallIntro(variable, inner), body);
  try { kernel.checkProof(body, assumptions); return body; } catch { return undefined; }
}

function compileTypeRules(kernel: Kernel, name: string, proof: Proof, assumptions: readonly Formula[] = []): TypeRule[] {
  // A local fact is read in prenex form, so that a closure fact
  // ∀ u ∈ S, ∀ v ∈ S, u + v ∈ S places sums of members of S.
  if (name.startsWith("local_")) proof = prenexFact(kernel, proof, assumptions) ?? proof;
  let formula = kernel.checkProof(proof, assumptions);
  const variables: string[] = [];
  while (formula.tag === "forall") {
    variables.push(formula.variable);
    formula = formula.body;
  }
  const premises: TypePremise[] = [];
  const conditions: Formula[] = [];
  // A premise that is no predicate atom, `x ≠ 0` before `Real(x⁻¹)`, is a
  // side condition: the rule applies where a fact states it.
  const sides: number[] = [];
  while (formula.tag === "imp") {
    const atoms = typePremises(formula.left);
    if (atoms) premises.push(...atoms);
    else if (formula.left.tag === "bottom") return [];
    else sides.push(conditions.length);
    conditions.push(formula.left);
    formula = formula.right;
  }
  const sided = sides.length ? { sideConditions: sides } : {};
  if (formula.tag === "pred") {
    if (formula.args.length === 0) return [];
    return [{ name, variables, conditions, premises, ...sided, predicate: formula.pred, arguments: formula.args, proof }];
  }
  if (formula.tag !== "and") return [];
  const rules: TypeRule[] = [];
  const visit = (conjunct: Formula, projection: readonly ("left" | "right")[]): void => {
    if (conjunct.tag === "and") {
      visit(conjunct.left, [...projection, "left"]);
      visit(conjunct.right, [...projection, "right"]);
      return;
    }
    if (conjunct.tag !== "pred" || !conjunct.args.some(argument => argument.tag === "app")) return;
    rules.push({ name: `${name}.${projection.join("_")}`, variables, conditions, premises, ...sided,
      predicate: conjunct.pred, arguments: conjunct.args, proof, projection });
  };
  visit(formula, []);
  return rules;
}

/**
 * The instance of `formula` under a simultaneous substitution of its free
 * variables, or undefined when a replacement would be captured by a
 * quantifier of the formula.
 */
function instantiateFormula(formula: Formula, substitution: ReadonlyMap<string, Term>): Formula | undefined {
  const instantiate = (term: Term): Term => {
    if (term.tag === "var") return substitution.get(term.name) ?? term;
    if (term.tag === "nat") return term;
    const args = term.args.map(instantiate);
    return args.every((argument, index) => argument === term.args[index]) ? term : app(term.fn, ...args);
  };
  switch (formula.tag) {
    case "bottom": return formula;
    case "eq": return eq(instantiate(formula.left), instantiate(formula.right));
    case "pred": return pred(formula.pred, ...formula.args.map(instantiate));
    case "forall": case "exists": {
      const inner = new Map(substitution);
      inner.delete(formula.variable);
      for (const replacement of inner.values()) {
        if (freeTermVariables(replacement).has(formula.variable)) return undefined;
      }
      const body = instantiateFormula(formula.body, inner);
      return body && { tag: formula.tag, variable: formula.variable, body };
    }
    default: {
      const left = instantiateFormula(formula.left, substitution);
      const right = left && instantiateFormula(formula.right, substitution);
      return right && { tag: formula.tag, left, right };
    }
  }
}


function typePremises(formula: Formula): TypePremise[] | undefined {
  if (formula.tag === "pred" && formula.args.length > 0) {
    return [{ predicate: formula.pred, arguments: formula.args }];
  }
  if (formula.tag !== "and") return undefined;
  const left = typePremises(formula.left);
  const right = typePremises(formula.right);
  return left && right ? [...left, ...right] : undefined;
}

/** Simultaneous substitution preserves caller variables in premise search. */
function proveInstantiatedCondition(
  formula: Formula,
  substitution: ReadonlyMap<string, Term>,
  solve: (argumentTerms: readonly Term[], predicate: string) => Proof | undefined,
): Proof | undefined {
  const instantiate = (term: Term): Term => {
    if (term.tag === "var") return substitution.get(term.name) ?? term;
    if (term.tag === "nat") return term;
    const args = term.args.map(instantiate);
    return args.every((argument, index) => argument === term.args[index]) ? term : app(term.fn, ...args);
  };
  if (formula.tag === "pred" && formula.args.length > 0)
    return solve(formula.args.map(instantiate), formula.pred);
  if (formula.tag !== "and") return undefined;
  const left = proveInstantiatedCondition(formula.left, substitution, solve);
  if (!left) return undefined;
  const right = proveInstantiatedCondition(formula.right, substitution, solve);
  return right ? andIntro(left, right) : undefined;
}

function sameTerms(left: readonly Term[], right: readonly Term[]): boolean {
  return left.length === right.length && left.every((term, index) => {
    const other = right[index]!;
    if (termCanonical(term) === termCanonical(other)) return true;
    const leftNatural = naturalValue(term);
    const rightNatural = naturalValue(other);
    return leftNatural !== undefined && rightNatural !== undefined && leftNatural === rightNatural;
  });
}

interface AvailableFact { readonly formula: Formula; readonly proof: Proof }

/**
 * S ⊆ C read as its rule ∀ x, x ∈ S → x ∈ C, so that a member of S is a
 * member of C wherever the subset fact is in scope.
 */
function subsetRules(kernel: Kernel, available: readonly AvailableFact[]): AvailableFact[] {
  return available.flatMap(fact => {
    const subset = fact.formula;
    if (subset.tag !== "pred" || subset.args.length !== 2 || subset.pred.split(".").at(-1) !== "Subset" ||
        !kernel.definitions.get(subset.pred)?.properties.has("equation")) return [];
    try {
      const law = at(definition(subset.pred), ...subset.args);
      const statement = kernel.checkProof(law, []);
      return statement.tag === "iff" && statement.right.tag === "forall"
        ? [{ formula: statement.right, proof: impElim(iffElimLeft(law), fact.proof) }] : [];
    } catch { return []; }
  });
}

function expandFacts(
  kernel: Kernel, assumptions: readonly Formula[], proofs: readonly Proof[], visibility?: ScopeVisibility,
): AvailableFact[] {
  const result: AvailableFact[] = [];
  const add = (fact: AvailableFact): void => {
    result.push(fact);
    if (fact.formula.tag === "and") {
      add({ formula: fact.formula.left, proof: andElimLeft(fact.proof) });
      add({ formula: fact.formula.right, proof: andElimRight(fact.proof) });
    } else {
      result.push(...openGuardFact(kernel, fact, visibility));
    }
  };
  assumptions.forEach(formula => add({ formula, proof: { rule: "assumption", formula } }));
  proofs.forEach(proof => add({ formula: kernel.checkProof(proof, assumptions), proof }));
  result.push(...naturalMembershipFacts(kernel, result, visibility));
  return result;
}

/**
 * The library's naturality of membership, found by name: `nat.omega`,
 * `∀ n, Nat(n) ↔ n ∈ ℕ`, and `natural.member`, `∀ n, Nat(n) → ∀ i, i ∈ n →
 * Nat(i)`, read off their statements so the predicate and ℕ are never named here.
 */
export interface NaturalMembershipRules {
  readonly natural: string;
  readonly membership: string;
  readonly omega?: { readonly name: string; readonly carrier: Term };
  readonly member?: { readonly name: string };
}
const naturalMembershipRuleCache = new WeakMap<Kernel, { size: number; rules: NaturalMembershipRules | undefined }>();
export function naturalMembershipRules(kernel: Kernel, visibility?: ScopeVisibility): NaturalMembershipRules | undefined {
  let cached = naturalMembershipRuleCache.get(kernel);
  if (!cached || cached.size !== kernel.theorems.size) {
    let rules: NaturalMembershipRules | undefined;
    for (const [name, statement] of kernel.theorems) {
      if (name === "nat.omega" || name.endsWith(".nat.omega")) {
        if (statement.tag !== "forall" || statement.body.tag !== "iff") continue;
        const { left, right } = statement.body;
        if (left.tag !== "pred" || left.args.length !== 1 || left.args[0]!.tag !== "var" || left.args[0]!.name !== statement.variable) continue;
        if (right.tag !== "pred" || right.args.length !== 2 || right.args[0]!.tag !== "var" || right.args[0]!.name !== statement.variable) continue;
        if (rules && (rules.natural !== left.pred || rules.membership !== right.pred)) continue;
        rules = { ...rules, natural: left.pred, membership: right.pred, omega: { name, carrier: right.args[1]! } };
      } else if (name === "natural.member" || name.endsWith(".natural.member")) {
        if (statement.tag !== "forall" || statement.body.tag !== "imp") continue;
        const guard = statement.body.left, inner = statement.body.right;
        if (guard.tag !== "pred" || guard.args.length !== 1 || guard.args[0]!.tag !== "var" || guard.args[0]!.name !== statement.variable) continue;
        if (inner.tag !== "forall" || inner.body.tag !== "imp") continue;
        const membership = inner.body.left, conclusion = inner.body.right;
        if (membership.tag !== "pred" || membership.args.length !== 2 || membership.args[0]!.tag !== "var" ||
            membership.args[0]!.name !== inner.variable || membership.args[1]!.tag !== "var" || membership.args[1]!.name !== statement.variable) continue;
        if (conclusion.tag !== "pred" || conclusion.pred !== guard.pred || conclusion.args.length !== 1 ||
            conclusion.args[0]!.tag !== "var" || conclusion.args[0]!.name !== inner.variable) continue;
        if (rules && (rules.natural !== guard.pred || rules.membership !== membership.pred)) continue;
        rules = { ...rules, natural: guard.pred, membership: membership.pred, member: { name } };
      }
    }
    cached = { size: kernel.theorems.size, rules };
    naturalMembershipRuleCache.set(kernel, cached);
  }
  const rules = cached.rules;
  if (!rules || !visibility) return rules;
  const omega = rules.omega && visibility.declaration(rules.omega.name) ? rules.omega : undefined;
  const member = rules.member && visibility.declaration(rules.member.name) ? rules.member : undefined;
  if (!omega && !member) return undefined;
  return { natural: rules.natural, membership: rules.membership, ...(omega ? { omega } : {}), ...(member ? { member } : {}) };
}

/**
 * Membership carries naturality: from `i ∈ ℕ`, and from `i ∈ k` with
 * `Nat(k)` among the facts, `Nat(i)` by the library's lemmas, chased in
 * rounds so `k ∈ ℕ` and `i ∈ k` type both. Nothing is derived where the
 * lemmas are not in scope.
 */
function naturalMembershipFacts(kernel: Kernel, available: readonly AvailableFact[], visibility?: ScopeVisibility): AvailableFact[] {
  const rules = naturalMembershipRules(kernel, visibility);
  if (!rules || (!rules.omega && !rules.member)) return [];
  const natural = new Map<string, Proof>();
  const memberships: { readonly element: Term; readonly set: Term; readonly proof: Proof }[] = [];
  for (const item of available) {
    if (item.formula.tag !== "pred") continue;
    if (item.formula.pred === rules.natural && item.formula.args.length === 1) natural.set(termCanonical(item.formula.args[0]!), item.proof);
    else if (item.formula.pred === rules.membership && item.formula.args.length === 2) {
      memberships.push({ element: item.formula.args[0]!, set: item.formula.args[1]!, proof: item.proof });
    }
  }
  if (memberships.length === 0) return [];
  const derived: AvailableFact[] = [];
  let pending = memberships;
  for (let round = 0; pending.length > 0 && round < memberships.length; round += 1) {
    const remaining: typeof memberships = [];
    for (const item of pending) {
      const key = termCanonical(item.element);
      if (natural.has(key)) continue;
      let proof: Proof | undefined;
      if (rules.omega && termCanonical(item.set) === termCanonical(rules.omega.carrier)) {
        proof = impElim(iffElimRight(at(theorem(rules.omega.name), item.element)), item.proof);
      } else if (rules.member) {
        const setNatural = natural.get(termCanonical(item.set));
        if (setNatural) proof = impElim(at(impElim(at(theorem(rules.member.name), item.set), setNatural), item.element), item.proof);
      }
      if (!proof) { remaining.push(item); continue; }
      natural.set(key, proof);
      derived.push({ formula: pred(rules.natural, item.element), proof });
    }
    if (remaining.length === pending.length) break;
    pending = remaining;
  }
  return derived;
}

function matchTerm(pattern: Term, target: Term, variables: ReadonlySet<string>, substitution: Map<string, Term>): boolean {
  if (pattern.tag === "var" && variables.has(pattern.name)) {
    const previous = substitution.get(pattern.name);
    if (previous) return termCanonical(previous) === termCanonical(target);
    substitution.set(pattern.name, target);
    return true;
  }
  if (pattern.tag === "var" || target.tag === "var") {
    return pattern.tag === "var" && target.tag === "var" && pattern.name === target.name;
  }
  const patternNat = naturalValue(pattern);
  const targetNat = naturalValue(target);
  if (patternNat !== undefined) return targetNat === patternNat;
  if (pattern.tag === "app" && pattern.fn === "succ" && pattern.args.length === 1 && targetNat !== undefined && targetNat > 0n) {
    return matchTerm(pattern.args[0]!, nat(targetNat - 1n), variables, substitution);
  }
  if (pattern.tag !== "app" || target.tag !== "app") return false;
  return pattern.fn === target.fn && pattern.args.length === target.args.length &&
    pattern.args.every((argument, index) => matchTerm(argument, target.args[index]!, variables, substitution));
}

// Distinct natural literals are distinct: a core refinement rule available
// as soon as the bootstrap's zero/successor laws are, in any module. `m ≠ n`
// for literals m < n descends through successor injectivity to `0 ≠ n - m`,
// which is the disjointness of zero and successor; the other order is the
// symmetric equation.
const ZERO_SUCC_DISJOINT = "Naturals.disjoint.zero.succ";
const SUCC_INJECTIVE = "Naturals.injective.succ";
const LITERAL_DISTINCTNESS_DEPTH = 1_024n;

/**
 * A proof of `left = right → ⊥` when both terms are natural literals with
 * different values, or undefined when they are not, when they are equal, or
 * when the bootstrap laws are not yet in the kernel.
 */
export function proveLiteralDisequality(kernel: Kernel, left: Term, right: Term): Proof | undefined {
  const m = naturalValue(left);
  const n = naturalValue(right);
  if (m === undefined || n === undefined || m === n) return undefined;
  if (!kernel.theorems.has(ZERO_SUCC_DISJOINT) || !kernel.theorems.has(SUCC_INJECTIVE)) return undefined;
  const smaller = m < n ? m : n;
  if (smaller > LITERAL_DISTINCTNESS_DEPTH) return undefined;
  // `ascending(k)` proves nat(small + k) = nat(large + k) → ⊥, built from
  // the base `0 ≠ large - small` outward, so the nesting is the smaller value.
  const gap = m < n ? n - m : m - n;
  let ascending: Proof = at(theorem(ZERO_SUCC_DISJOINT), nat(gap - 1n));
  for (let k = 1n; k <= smaller; k += 1n) {
    const equal = eq(nat(k), nat(k + gap));
    const injective = at(theorem(SUCC_INJECTIVE), nat(k - 1n), nat(k + gap - 1n));
    ascending = impIntro(equal, impElim(ascending, impElim(injective, assume(equal))));
  }
  const goal = eq(left, right);
  return m < n ? impIntro(goal, impElim(ascending, assume(goal))) : impIntro(goal, impElim(ascending, symm(assume(goal))));
}

// Ordered pairs with a distinct literal coordinate are distinct: `(0, e) =
// (1, k)` is refuted through the injectivity of pairing, one layer at a
// time, so a nested pair `((e, 0), k) = ((e, 1), k)` is refuted too.
const ORDERED_PAIR_INJECTIVE = "Grace.Cumulus.Set.Relation.orderedPair.injective";

/**
 * A proof of `left = right → ⊥` when the terms are distinct natural
 * literals, or ordered pairs whose coordinates are so refuted at some
 * depth; undefined otherwise, or when the laws are not in the kernel.
 */
export function proveClosedDisequality(kernel: Kernel, left: Term, right: Term, depth = 8): Proof | undefined {
  const literal = proveLiteralDisequality(kernel, left, right);
  if (literal) return literal;
  if (depth === 0 || left.tag !== "app" || right.tag !== "app" || left.fn !== right.fn) return undefined;
  if (left.fn.slice(left.fn.lastIndexOf(".") + 1) !== "orderedPair" || left.args.length !== 2 || right.args.length !== 2) return undefined;
  if (!kernel.theorems.has(ORDERED_PAIR_INJECTIVE)) return undefined;
  const [a, b] = left.args as [Term, Term];
  const [c, d] = right.args as [Term, Term];
  const coordinates = [[a, c, andElimLeft], [b, d, andElimRight]] as const;
  for (const [x, y, project] of coordinates) {
    const distinct = proveClosedDisequality(kernel, x, y, depth - 1);
    if (!distinct) continue;
    const equal = eq(left, right);
    const injective = impElim(at(theorem(ORDERED_PAIR_INJECTIVE), a, b, c, d), assume(equal));
    return impIntro(equal, impElim(distinct, project(injective)));
  }
  return undefined;
}

/** The literal-distinctness proof of a goal `m ≠ n` (that is, `m = n → ⊥`), when it is one; pairs of such literals included. */
export function proveLiteralDistinctnessGoal(kernel: Kernel, goal: Formula): Proof | undefined {
  if (goal.tag !== "imp" || goal.right.tag !== "bottom" || goal.left.tag !== "eq") return undefined;
  return proveClosedDisequality(kernel, goal.left.left, goal.left.right);
}

/** A proof of ⊥ from a fact `m = n` between distinct literals, or pairs of them, when one of the facts is such an equation. */
export function refuteLiteralEquation(kernel: Kernel, facts: readonly { readonly formula: Formula; readonly proof: Proof }[]): Proof | undefined {
  for (const fact of facts) {
    if (fact.formula.tag !== "eq") continue;
    const distinct = proveClosedDisequality(kernel, fact.formula.left, fact.formula.right);
    if (distinct) return impElim(distinct, fact.proof);
  }
  return undefined;
}

/**
 * Evidence for `{x ∈ A | P} ⊆ A`: an inclusion predicate, defined as
 * `∀ x ∈ S, x ∈ T`, whose left side is a separation over the right side.
 * The proof unfolds the inclusion and takes the bound from the
 * separation's membership law; undefined when the shape does not fit.
 */
export function separationInclusion(kernel: Kernel, wanted: Formula, assumptions: readonly Formula[]): Proof | undefined {
  if (wanted.tag !== "pred" || wanted.args.length !== 2) return undefined;
  const [subset, bound] = wanted.args as [Term, Term];
  if (subset.tag !== "app" || kernel.definitions.get(subset.fn)?.kind !== "separation") return undefined;
  if (kernel.definitions.get(wanted.pred)?.kind !== "predicate") return undefined;
  try {
    const unfolding = at(definition(wanted.pred, "equation"), subset, bound);
    const equivalence = kernel.checkProof(unfolding, assumptions);
    if (equivalence.tag !== "iff") return undefined;
    const body = equivalence.right;
    if (body.tag !== "forall" || body.body.tag !== "imp") return undefined;
    const element = body.variable;
    if (assumptions.some(item => freeFormulaVariables(item).has(element))) return undefined;
    const member = body.body.left;
    const membership = at(definition(subset.fn, "membership"), ...subset.args, v(element));
    const inside = andElimLeft(impElim(iffElimLeft(membership), assume(member)));
    const proof = impElim(iffElimRight(unfolding), forallIntro(element, impIntro(member, inside)));
    return formulaEquals(kernel.checkProof(proof, assumptions), wanted) ? proof : undefined;
  } catch (error) {
    if (error instanceof KernelError) return undefined;
    throw error;
  }
}
