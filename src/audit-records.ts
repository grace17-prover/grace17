// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Audit records: what each declaration of one checked module contributes to
// an axiom audit, read off its proof or certificate when the module is
// checked, so that an audit of a theorem over a large import closure combines
// the records of the modules it reaches instead of loading the closure. A
// record is report data with no logical authority. It lives in the artifact
// store beside the module's artifact, when the module has one, and names the
// module's key: a digest of its source, its profile, the foundation sources,
// and the keys of its imports, so a record is stale as soon as the module or
// any module in its closure changes.

import { existsSync, mkdirSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { canonical } from "./ast.ts";
import {
  auditAdmissions, combineAudit, declarationFacts,
  type AuditRef, type AxiomAudit, type DeclarationFacts, type LargeCardinalSource,
} from "./axiom-audit.ts";
import { sha256Hex } from "./hash.ts";
import type { Kernel, KernelAdmissionEvent, SetTheoryProfile } from "./kernel.ts";
import { definitionPredicates, largeCardinalClasses, type LargeCardinalHypothesis, type LargeCardinalStatement } from "./large-cardinals.ts";
import { formatFormula } from "./pretty.ts";
import { classReport, largeCardinalRegistrations } from "./surface.ts";
import { bootstrapSourceDigest, createSetTheoryKernel } from "./zfg.ts";

export const AUDIT_RECORD_FORMAT = "grace17.audit-record";
export const AUDIT_RECORD_VERSION = 1;

/**
 * One declaration's facts with names replaced by indices into the record's
 * name table. `uses` holds `2i` for the theorem named `names[i]` and `2i + 1`
 * for the definition. `relies`, `about`, and `mentions` are a theorem's
 * large cardinal classes: how its statement classifies each predicate it
 * uses were that predicate registered.
 */
export interface EncodedFacts {
  readonly name: number;
  readonly uses: readonly number[];
  readonly axioms: readonly number[];
  readonly classical?: true;
  readonly mechanism?: string;
  readonly unavailable?: string;
  readonly relies?: readonly number[];
  readonly about?: readonly number[];
  readonly mentions?: readonly number[];
}

/** A registered large cardinal hypothesis with the predicates its definition's properties use. */
export interface RecordedRegistration extends LargeCardinalHypothesis {
  readonly predicates: readonly string[];
}

export interface AuditRecord {
  readonly format: typeof AUDIT_RECORD_FORMAT;
  readonly version: typeof AUDIT_RECORD_VERSION;
  /** The module, or `Grace.Foundation` for the foundation of a profile. */
  readonly module: string;
  readonly profile: SetTheoryProfile;
  /** The module key the record belongs to (see `moduleKey`); for the foundation, the digest of the bootstrap sources. */
  readonly key: string;
  readonly names: readonly string[];
  readonly theorems: readonly EncodedFacts[];
  /** One entry per named definition admission of the module. */
  readonly definitions: readonly EncodedFacts[];
  /** The named axioms the module adds, with their statements printed by full symbol names. */
  readonly axioms: readonly (readonly [string, string])[];
  readonly registrations: readonly RecordedRegistration[];
  /** The names the module declares (functions, predicates, axioms, theorems, classes), as indices into `names`, for resolving short names. */
  readonly symbols: readonly number[];
  /** Whether the module registers the natural number datatype. */
  readonly naturals: boolean;
  readonly digest: string;
}

export const FOUNDATION_RECORD_MODULE = "Grace.Foundation";

/** The sizes of a kernel's declaration tables before a module is checked over it. */
export interface AuditSnapshot {
  readonly functions: number;
  readonly predicates: number;
  readonly axioms: number;
  readonly theorems: number;
  readonly registrations: number;
  readonly classes: ReadonlySet<string>;
}

export function auditSnapshot(kernel: Kernel): AuditSnapshot {
  return {
    functions: kernel.functions.size, predicates: kernel.predicates.size, axioms: kernel.axioms.size, theorems: kernel.theorems.size,
    registrations: largeCardinalRegistrations(kernel).length, classes: new Set(classReport(kernel).map(item => item.name)),
  };
}

/**
 * The key of a module: the digest of its profile, the foundation sources,
 * its name and source digest, and the keys of its imports.
 */
export function moduleKey(profile: SetTheoryProfile, module: string, sourceDigest: string, imports: readonly string[]): string {
  return sha256Hex(canonical({ format: AUDIT_RECORD_FORMAT, version: AUDIT_RECORD_VERSION, profile, foundation: bootstrapSourceDigest(), module, source: sourceDigest, imports }));
}

/**
 * The record of a module checked into `completed`, which held `before`
 * when the module began and has admitted `events` since.
 */
export function moduleAuditRecord(
  before: AuditSnapshot, completed: Kernel, events: readonly KernelAdmissionEvent[],
  identity: { readonly module: string; readonly profile: SetTheoryProfile; readonly key: string },
): AuditRecord {
  const registrations = largeCardinalRegistrations(completed).slice(before.registrations);
  // Kernel maps only grow, and a fork keeps their order: the module's
  // declarations follow those it was checked over.
  const added = (map: ReadonlyMap<string, unknown>, size: number): string[] => [...map.keys()].slice(size);
  const symbols = [
    ...added(completed.functions, before.functions), ...added(completed.predicates, before.predicates),
    ...added(completed.axioms, before.axioms), ...added(completed.theorems, before.theorems),
    ...classReport(completed).map(item => item.name).filter(name => !before.classes.has(name)),
  ];
  return encodeRecord(completed, events, identity, registrations,
    events.filter(event => event.operation === "addTheorem").map(event => event.payload.name as string), symbols);
}

/** The record of a profile's foundation, every declaration of it. */
export function foundationAuditRecord(profile: SetTheoryProfile): AuditRecord {
  const kernel = createSetTheoryKernel({ profile });
  const events = kernel.admissionEventsSince({ eventCount: 0, environment: "" });
  const symbols = [...kernel.functions.keys(), ...kernel.predicates.keys(), ...kernel.axioms.keys(), ...kernel.theorems.keys(), ...classReport(kernel).map(item => item.name)];
  return encodeRecord(kernel, events, { module: FOUNDATION_RECORD_MODULE, profile, key: bootstrapSourceDigest() },
    largeCardinalRegistrations(kernel), [...kernel.theorems.keys()], symbols, true);
}

function encodeRecord(
  kernel: Kernel, events: readonly KernelAdmissionEvent[],
  identity: { readonly module: string; readonly profile: SetTheoryProfile; readonly key: string },
  registrations: readonly LargeCardinalHypothesis[], theorems: readonly string[], symbols: readonly string[], foundation = false,
): AuditRecord {
  const admissions = auditAdmissions(events);
  const names: string[] = [];
  const indices = new Map<string, number>();
  const index = (name: string): number => {
    let found = indices.get(name);
    if (found === undefined) { found = names.length; names.push(name); indices.set(name, found); }
    return found;
  };
  const encode = (ref: AuditRef, facts: DeclarationFacts, statement?: LargeCardinalStatementNames): EncodedFacts => ({
    name: index(ref.name),
    uses: facts.uses.map(item => 2 * index(item.name) + (item.kind === "definition" ? 1 : 0)),
    axioms: facts.axioms.map(index),
    ...(facts.classical ? { classical: true as const } : {}),
    ...(facts.mechanism !== undefined ? { mechanism: facts.mechanism } : {}),
    ...(facts.unavailable !== undefined ? { unavailable: facts.unavailable } : {}),
    ...(statement?.relies.length ? { relies: statement.relies.map(index) } : {}),
    ...(statement?.about.length ? { about: statement.about.map(index) } : {}),
    ...(statement?.mentions.length ? { mentions: statement.mentions.map(index) } : {}),
  });
  const theoremEntries = theorems.map(name => {
    const ref: AuditRef = { kind: "theorem", name };
    return encode(ref, declarationFacts(kernel, ref, admissions), largeCardinalClasses(kernel.theorems.get(name)!));
  });
  const definitionNames = [...admissions.events.keys()];
  // The natural numbers' induction rule is audited under the datatype's name.
  if (foundation && !admissions.events.has("Naturals")) definitionNames.push("Naturals");
  const definitionEntries = definitionNames.map(name => {
    const ref: AuditRef = { kind: "definition", name };
    return encode(ref, declarationFacts(kernel, ref, admissions));
  });
  const axioms = (foundation ? [...kernel.axioms.keys()]
    : events.filter(event => event.operation === "addAxiom").map(event => event.payload.name as string))
    .map(name => [name, formatFormula(kernel.axioms.get(name)!, { symbol: item => item })] as const);
  const body = {
    format: AUDIT_RECORD_FORMAT, version: AUDIT_RECORD_VERSION,
    module: identity.module, profile: identity.profile, key: identity.key,
    names, theorems: theoremEntries, definitions: definitionEntries, axioms,
    registrations: registrations.map(item => ({ ...item, predicates: [...definitionPredicates(kernel, item.predicate)] })),
    symbols: [...new Set(symbols)].map(index),
    naturals: events.some(event => event.operation === "registerNaturalDatatype"),
  };
  return { ...body, digest: sha256Hex(canonical(body)) };
}

type LargeCardinalStatementNames = { readonly relies: readonly string[]; readonly about: readonly string[]; readonly mentions: readonly string[] };

export function auditRecordPath(store: string, module: string): string {
  return join(store, `${module}.g17r`);
}

export function foundationAuditRecordPath(store: string, profile: SetTheoryProfile): string {
  return join(store, `foundation.${profile}.g17r`);
}

/** Write a record through a temporary file, its digest first. */
export function writeAuditRecord(path: string, record: AuditRecord): void {
  const { digest, ...body } = record;
  const text = canonical(body);
  const temporary = `${path}.${process.pid}.tmp`;
  writeFileSync(temporary, `{"digest":"${digest}",${text.slice(1)}\n`);
  renameSync(temporary, path);
}

/**
 * The record at `path` when it is well formed and belongs to the module key
 * `key` under `profile`; undefined otherwise, as for a stale record.
 */
export function readAuditRecord(path: string, key: string, profile: SetTheoryProfile): AuditRecord | undefined {
  if (!existsSync(path)) return undefined;
  const text = readFileSync(path, "utf8");
  const prefix = /^\{"digest":"([0-9a-f]{64})",/.exec(text);
  if (!prefix || sha256Hex(`{${text.slice(prefix[0].length, text.endsWith("\n") ? -1 : undefined)}`) !== prefix[1]) return undefined;
  let value: unknown;
  try { value = JSON.parse(text); }
  catch { return undefined; }
  const record = value as Partial<AuditRecord>;
  if (!record || typeof record !== "object" || record.format !== AUDIT_RECORD_FORMAT || record.version !== AUDIT_RECORD_VERSION ||
      record.key !== key || record.profile !== profile || typeof record.module !== "string" ||
      !Array.isArray(record.names) || !Array.isArray(record.theorems) || !Array.isArray(record.definitions) ||
      !Array.isArray(record.axioms) || !Array.isArray(record.registrations) || !Array.isArray(record.symbols) || typeof record.naturals !== "boolean") return undefined;
  return record as AuditRecord;
}

/** The foundation record of a store, computed and written when missing or stale. */
export function storeFoundationAuditRecord(store: string, profile: SetTheoryProfile): AuditRecord {
  const path = foundationAuditRecordPath(store, profile);
  const known = readAuditRecord(path, bootstrapSourceDigest(), profile);
  if (known) return known;
  const record = foundationAuditRecord(profile);
  mkdirSync(store, { recursive: true });
  writeAuditRecord(path, record);
  return record;
}

interface Located { readonly record: AuditRecord; readonly entry: EncodedFacts }

/** Audits over the records of a closure. */
export interface RecordAuditor {
  /** The audit of a theorem of the closure; undefined for a name that is no theorem of it. */
  audit(theorem: string): AxiomAudit | undefined;
  /**
   * The declared name `name` denotes as a workspace's symbols resolve it:
   * itself when declared, else the one declared name it is a dotted suffix
   * of; null when there is none, undefined when the records cannot decide
   * (several candidates, or a derived direction such as `.forward`).
   */
  resolve(name: string): string | null | undefined;
}

/**
 * Audits of theorems of a closure from its records: the foundation's and
 * one per module, in any order. Returns undefined when the records cannot
 * reproduce the audit of the loaded closure exactly: when two modules admit
 * a definition of one name, register one large cardinal hypothesis twice,
 * or a module registers the natural numbers, the order the closure loads in
 * would decide, and the caller audits the loaded closure instead.
 */
export function recordAudits(foundation: AuditRecord, modules: readonly AuditRecord[]): RecordAuditor | undefined {
  const symbols = new Set<string>();
  const theorems = new Map<string, Located>();
  const definitions = new Map<string, Located>();
  const axioms = new Map<string, string>();
  const registered = new Map<string, RecordedRegistration>();
  for (const record of [foundation, ...modules]) {
    if (record !== foundation && record.naturals) return undefined;
    for (const item of record.symbols) symbols.add(record.names[item]!);
    for (const entry of record.theorems) theorems.set(record.names[entry.name]!, { record, entry });
    for (const entry of record.definitions) {
      const name = record.names[entry.name]!;
      const known = definitions.get(name);
      // A module's admission comes after the foundation's; two modules have no order.
      if (known && known.record !== foundation) return undefined;
      definitions.set(name, { record, entry });
    }
    for (const [name, statement] of record.axioms) axioms.set(name, statement);
    for (const item of record.registrations) {
      if (registered.has(item.predicate)) return undefined;
      registered.set(item.predicate, item);
    }
  }
  const decoded = new Map<Located, DeclarationFacts>();
  const facts = (ref: AuditRef): DeclarationFacts => {
    const located = (ref.kind === "theorem" ? theorems : definitions).get(ref.name);
    if (!located) {
      return { uses: [], axioms: [], classical: false, unavailable: ref.kind === "definition" ? `definition ${ref.name}` : ref.name };
    }
    let known = decoded.get(located);
    if (!known) {
      const { record, entry } = located;
      known = {
        uses: entry.uses.map(item => ({ kind: item % 2 ? "definition" as const : "theorem" as const, name: record.names[item >> 1]! })),
        axioms: entry.axioms.map(item => record.names[item]!),
        classical: entry.classical === true,
        ...(entry.mechanism !== undefined ? { mechanism: entry.mechanism } : {}),
        ...(entry.unavailable !== undefined ? { unavailable: entry.unavailable } : {}),
      };
      decoded.set(located, known);
    }
    return known;
  };
  const hypothesis = (item: RecordedRegistration): LargeCardinalHypothesis =>
    ({ predicate: item.predicate, label: item.label, ...(item.module ? { module: item.module } : {}) });
  const empty: LargeCardinalStatement = { reliesOn: [], about: [], mentions: [] };
  const largeCardinals: LargeCardinalSource = {
    occurrences: name => {
      const located = theorems.get(name);
      if (!located) return undefined;
      if (registered.size === 0) return empty;
      const { record, entry } = located;
      const ordered = (items: readonly number[] | undefined) => (items ?? []).map(item => record.names[item]!)
        .filter(predicate => registered.has(predicate)).sort().map(predicate => hypothesis(registered.get(predicate)!));
      return { reliesOn: ordered(entry.relies), about: ordered(entry.about), mentions: ordered(entry.mentions) };
    },
    throughDefinitions: names => {
      const result = new Set<string>();
      const pending = [...names];
      while (pending.length) {
        const name = pending.pop()!;
        if (result.has(name)) continue;
        result.add(name);
        for (const item of registered.get(name)?.predicates ?? []) if (registered.has(item) && !result.has(item)) pending.push(item);
      }
      return result;
    },
  };
  return {
    audit: theorem => theorems.has(theorem) ? combineAudit(theorem, facts, name => axioms.get(name), largeCardinals) : undefined,
    resolve: name => {
      if (symbols.has(name)) return name;
      if (/\.(forward|backward)$/.test(name)) return undefined;
      const candidates: string[] = [];
      for (const symbol of symbols) if (symbol.endsWith(`.${name}`)) candidates.push(symbol);
      return candidates.length === 0 ? null : candidates.length === 1 ? candidates[0] : undefined;
    },
  };
}
