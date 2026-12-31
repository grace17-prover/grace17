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
import type { SurfaceEnvironment, SurfaceScope } from "./types.ts";
import { surfaceEnvironments } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, surfaceSymbol, surfaceType } from "./syntax.ts";
import type { Binder, SourceLine } from "./syntax.ts";
import { joinDeclarationLines, joinDefinitionClauseContinuations } from "./definitions.ts";
import { shortName } from "./theorems.ts";
import { elaborateTacticTheorem } from "./tactic-engine.ts";
import { truth } from "./tactic-support.ts";
import { resolveProof } from "./proof-expressions.ts";
import { qualifyDeclaration, resolveExisting, resolveOptional } from "./resolution.ts";
import { freshSurfaceVariable, parseBinderGroups, parseBinders, resolveBinderTypes } from "./binders.ts";
import { findTopLevel, parseFormula } from "./formula-parser.ts";
import { kernelDatatypeOf } from "./sorts.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

/**
 * Elaborate a set-sized recursion over a relation whose well-foundedness has
 * already been proved in Grace17.  The certificate remains a
 * theorem; this declaration feeds its checked proof to the kernel's
 * conservative Replacement-backed recursion schema.
 */
/** The witnesses a proof opens existentials under, which a new opening around it must not reuse. */
export const proofWitnessCache = new WeakMap<object, ReadonlySet<string>>();
export function proofWitnesses(proof: Proof): ReadonlySet<string> {
  const cached = proofWitnessCache.get(proof as object);
  if (cached) return cached;
  const names = new Set<string>();
  const visit = (node: unknown): void => {
    if (!node || typeof node !== "object") return;
    if (Array.isArray(node)) { node.forEach(visit); return; }
    const record = node as Record<string, unknown>;
    if (record.rule === "existsElim" && typeof record.witness === "string") names.add(record.witness);
    for (const value of Object.values(record)) if (value && typeof value === "object") {
      const inner = proofWitnessCache.get(value as object);
      if (inner) inner.forEach(name => names.add(name)); else visit(value);
    }
  };
  visit(proof);
  proofWitnessCache.set(proof as object, names);
  return names;
}

/** The datatype a clause column matches on: ℕ by 0 and succ, or the constructors of a datatype. */
export interface MeasuredColumn {
  readonly kind: "nat" | "data" | "other";
  /** The column's type as written, List(ℕ). */
  readonly type: string;
  /** The datatype's predicate, for a data column. */
  readonly predicate?: string;
  /** The constructors in declaration order, with their fields. */
  readonly constructors: readonly { readonly name: string; readonly fields: readonly { readonly name: string; readonly type: string }[] }[];
  /** The datatype's parameter names, A for List(A). */
  readonly datatypeParameters: readonly string[];
  /** The type's arguments as written, ℕ for List(ℕ). */
  readonly arguments: readonly string[];
}

export function measuredColumn(kernel: Kernel, scope: SurfaceScope, type: string): MeasuredColumn {
  if (type === "Nat") {
    return { kind: "nat", type, constructors: [{ name: "zero", fields: [] }, { name: "succ", fields: [{ name: "predecessor", type: "self" }] }],
      datatypeParameters: [], arguments: [] };
  }
  const applied = /^([\p{L}_][\p{L}\p{M}\p{N}_.']*)(?:\((.*)\))?$/u.exec(type.trim());
  const record = kernelDatatypeOf(kernel, scope, type);
  const surface = record ? surfaceEnvironments.get(kernel)?.datatypes.get(record.predicate) : undefined;
  if (!applied || !record || !surface) return { kind: "other", type, constructors: [], datatypeParameters: [], arguments: [] };
  return {
    kind: "data", type, predicate: record.predicate, constructors: surface.constructors,
    datatypeParameters: surface.parameters, arguments: applied[2] ? splitTopLevel(applied[2], ",").map(item => item.trim()) : [],
  };
}

/** A constructor's name as a pattern shows it: [] and _ :: _ for lists, its last segment otherwise. */
export function measuredConstructorShown(name: string, arity: number): string {
  if (name === "zero") return "0";
  if (name === "succ") return "succ(_)";
  if (/\.List\.nil$/u.test(name)) return "[]";
  if (/\.List\.cons$/u.test(name)) return "_ :: _";
  const short = name.split(".").slice(-2).join(".");
  return arity ? `${short}(${Array.from({ length: arity }, () => "_").join(", ")})` : short;
}

export type MeasuredPattern =
  | { readonly kind: "var"; readonly name: string }
  | { readonly kind: "ctor"; readonly ctor: string; readonly fields: readonly string[]; readonly text: string };

/**
 * One clause pattern for a column: a variable or `_`, or one constructor of
 * the column's datatype applied to variables, as its notation writes it:
 * `[]`, `x :: xs`, `Tree.node(l, r)`, `none`; for ℕ, `0`, `succ(k)`, `k + 1`.
 */
export function measuredPattern(kernel: Kernel, scope: SurfaceScope, source: string, line: number, column: MeasuredColumn): MeasuredPattern {
  const text = measuredUnwrap(source.trim());
  const identifier = /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u;
  if (column.kind === "nat") {
    if (text === "0" || text === "zero") return { kind: "ctor", ctor: "zero", fields: [], text };
    const successor = /^succ\(\s*([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*\)$/u.exec(text) ?? /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*\+\s*1$/u.exec(text);
    if (successor) return { kind: "ctor", ctor: "succ", fields: [successor[1]!], text };
    if (identifier.test(text)) return { kind: "var", name: text };
    throw new SurfaceError(line, `expected a pattern for a natural number: a variable, _, 0, succ(k), or k + 1; got ${text}`);
  }
  const constructors = column.constructors.map(item => item.name);
  const nullary = (name: string): string | undefined => {
    const resolved = resolveOptional(name, scope, candidate => kernel.functions.get(candidate) === 0);
    return resolved && constructors.includes(resolved) ? resolved : undefined;
  };
  if (identifier.test(text) && !nullary(text)) return { kind: "var", name: text };
  if (column.kind !== "data") {
    throw new SurfaceError(line, `${text} takes apart a value of ${column.type}, which is not a datatype; match it with a variable`);
  }
  // The pattern's variables are its identifiers that are not applied and do
  // not name a constructor without fields.
  const names = new Set([...text.matchAll(/(?<![\p{L}\p{M}\p{N}_'.])([\p{L}_][\p{L}\p{M}\p{N}_']*)(?![\p{L}\p{M}\p{N}_'.(])/gu)]
    .map(match => match[1]!).filter(name => !nullary(name)));
  let term: Term;
  try { term = parseTerm(text, kernel, names, line, scope); }
  catch (error) {
    throw new SurfaceError(line, `expected a pattern for ${column.type}: a variable, _, or one of its constructors applied to variables; ` +
      `${text} does not read: ${error instanceof Error ? error.message.replace(/^line \d+: /u, "") : String(error)}`);
  }
  if (term.tag !== "app" || !constructors.includes(term.fn)) {
    throw new SurfaceError(line, `${text} is not a constructor of ${column.type}: its constructors are ` +
      column.constructors.map(item => measuredConstructorShown(item.name, item.fields.length)).join(", "));
  }
  const fields = term.args.map(arg => arg.tag === "var" ? arg.name : undefined);
  if (fields.some(item => item === undefined) || new Set(fields).size !== fields.length && !fields.every(item => item === "_")) {
    throw new SurfaceError(line, `a clause pattern takes a value apart one constructor at a time, with distinct variables: not ${text}`);
  }
  return { kind: "ctor", ctor: term.fn, fields: fields as string[], text };
}

/** A constructor test as data: the constructor and the parameter it tests. */
export interface MeasuredTestShape {
  readonly ctor: string;
  readonly value: string;
}

export interface MeasuredClauses {
  /** The body as an if … then … else … tree, with projections for the pattern variables. */
  readonly body: string;
  /** The constructor tests the body's conditions are, by their text. */
  readonly tests: ReadonlyMap<string, MeasuredTestShape>;
  /** Per leaf of the tree, in order: what the user sees of it. */
  readonly leaves: readonly {
    readonly binders: string;
    readonly requires: readonly string[];
    readonly instances: readonly string[];
    readonly patterns: readonly string[];
    readonly rhs: string;
    /** Each parameter a constructor pattern takes apart, with that constructor and its field variables. */
    readonly shapes: readonly { readonly parameter: string; readonly column: number; readonly ctor: string; readonly fields: readonly string[] }[];
  }[];
  /** The column of each parameter. */
  readonly columns: readonly MeasuredColumn[];
}

/** The test that a value was built by a constructor: p = 0 for ℕ, C.is(p) = true for a datatype. */
export function measuredTest(column: MeasuredColumn, ctor: string, parameter: string): string {
  return column.kind === "nat" ? `${parameter} = 0` : `${ctor}.is(${parameter}) = Grace.Core.Data.Bool.true`;
}

/** The term a constructor pattern's field stands for: p - 1 under succ, C.f(p) otherwise. */
export function measuredField(column: MeasuredColumn, ctor: string, index: number, parameter: string): string {
  if (column.kind === "nat") return `(${parameter} - 1)`;
  const field = column.constructors.find(item => item.name === ctor)!.fields[index]!;
  return `${ctor}.${field.name}(${parameter})`;
}

/**
 * Clauses `| p₁, …, pₙ => rhs`, first match first, as an if … then … else …
 * tree that tests each column's constructors in declaration order, the last
 * by elimination, by its recognizer (p = 0 for ℕ), and reads a pattern's
 * variables through the constructor's projections (p - 1 for ℕ); and per
 * leaf, the pattern form that the clause's equation and its decreases are
 * stated in.
 */
export function compileMeasuredClauses(
  kernel: Kernel, scope: SurfaceScope, binders: readonly Binder[], clauses: readonly SourceLine[], line: number,
): MeasuredClauses {
  const parameters = binders.map(item => item.name);
  const columns = binders.map(binder => measuredColumn(kernel, scope, binder.type));
  const rows = clauses.map(clause => {
    const text = clause.text.replace(/^\|\s*/u, "");
    const arrow = findTopLevel(text, "=>") >= 0 ? findTopLevel(text, "=>") : findTopLevel(text, "⇒");
    if (arrow < 0) throw new SurfaceError(clause.number, "expected `| patterns => value`");
    const patternText = text.slice(0, arrow);
    const pieces: string[] = [];
    let depth = 0, from = 0;
    for (let index = 0; index < patternText.length; index += 1) {
      const char = patternText[index]!;
      if (MEASURED_OPEN.includes(char)) depth += 1;
      else if (MEASURED_CLOSE.includes(char)) depth -= 1;
      else if (char === "," && depth === 0) { pieces.push(patternText.slice(from, index)); from = index + 1; }
    }
    pieces.push(patternText.slice(from));
    // Patterns for the last parameters only: the leading ones, such as an
    // element set and its order passed along, are matched by their names.
    if (pieces.length < parameters.length) pieces.unshift(...parameters.slice(0, parameters.length - pieces.length));
    if (pieces.length !== parameters.length) {
      throw new SurfaceError(clause.number, `a clause gives a pattern for each of the ${parameters.length} parameters, or for the last of them; this one gives ${pieces.length}`);
    }
    return { patterns: pieces.map((item, index) => measuredPattern(kernel, scope, item, clause.number, columns[index]!)),
      rhs: text.slice(arrow + 2).trim(), line: clause.number };
  });
  // The decision tree: test the first column the first remaining clause
  // takes apart, constructor by constructor, and continue with the clauses
  // each answer allows. `tested` records each column's answers in order.
  type Decision = { readonly ctor: string; readonly holds: boolean };
  type Tree = { readonly kind: "leaf"; readonly row: number; readonly tested: ReadonlyMap<number, readonly Decision[]> } |
    { readonly kind: "test"; readonly column: number; readonly ctor: string; readonly yes: Tree; readonly no: Tree };
  const shapeOf = (decisions: readonly Decision[] | undefined): string | undefined =>
    decisions?.find(item => item.holds)?.ctor;
  const compile = (remaining: readonly number[], tested: ReadonlyMap<number, readonly Decision[]>): Tree => {
    if (!remaining.length) {
      const where = [...tested].flatMap(([column, decisions]) => {
        const shape = shapeOf(decisions);
        if (!shape) return [];
        const arity = columns[column]!.constructors.find(item => item.name === shape)?.fields.length ?? 0;
        return [`${parameters[column]} = ${measuredConstructorShown(shape, arity)}`];
      }).join(", ");
      throw new SurfaceError(line, `the clauses do not cover the case ${where || "of every argument"}; add a clause for it`);
    }
    const first = rows[remaining[0]!]!;
    const column = first.patterns.findIndex((pattern, index) => pattern.kind !== "var" && !shapeOf(tested.get(index)));
    if (column < 0) return { kind: "leaf", row: remaining[0]!, tested };
    const constructors = columns[column]!.constructors.map(item => item.name);
    const keep = (ctor: string): number[] => remaining.filter(index => {
      const pattern = rows[index]!.patterns[column]!;
      return pattern.kind === "var" || pattern.ctor === ctor;
    });
    const chain = (position: number, decisions: readonly Decision[]): Tree => {
      const ctor = constructors[position]!;
      const last = position === constructors.length - 1;
      const answered = (holds: boolean): ReadonlyMap<number, readonly Decision[]> =>
        new Map([...tested, [column, [...decisions, { ctor, holds }]]]);
      // The last constructor is what remains when the others are ruled out.
      if (last) return compile(keep(ctor), new Map([...tested, [column, [...decisions, { ctor, holds: true }]]]));
      return { kind: "test", column, ctor, yes: compile(keep(ctor), answered(true)), no: chain(position + 1, [...decisions, { ctor, holds: false }]) };
    };
    const tree = chain(0, tested.get(column) ?? []);
    // A test every answer of which chooses the same clause, with a variable
    // in this column, is not needed.
    const leaves = (node: Tree): number[] => node.kind === "leaf" ? [node.row] : [...leaves(node.yes), ...leaves(node.no)];
    const chosen = new Set(leaves(tree));
    if (chosen.size === 1) {
      const row = [...chosen][0]!;
      if (rows[row]!.patterns[column]!.kind === "var") {
        return compile([row, ...remaining.filter(index => index !== row)], new Map([...tested, [column, [{ ctor: "", holds: true }]]]));
      }
    }
    return tree;
  };
  const tree = compile(rows.map((_, index) => index), new Map());
  const used = new Set<number>();
  const leaves: MeasuredClauses["leaves"][number][] = [];
  const escape = (text: string): string => text.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&");
  const leafText = (row: number, tested: ReadonlyMap<number, readonly Decision[]>): string => {
    used.add(row);
    const { patterns, rhs } = rows[row]!;
    let text = rhs;
    // A pattern written again in the value is the argument itself.
    patterns.forEach((pattern, index) => {
      if (pattern.kind !== "ctor" || !pattern.fields.length) return;
      const reconstruction = escape(pattern.text).replace(/(?:\\ )+|\s+/gu, "\\s*");
      // Parentheses around the pattern go with it only in pairs.
      text = text.replace(new RegExp(`\\(\\s*${reconstruction}\\s*\\)|(?<![\\p{L}\\p{N}_'.])${reconstruction}(?![\\p{L}\\p{N}_'])`, "gu"), parameters[index]!);
    });
    const values = new Map<string, string>();
    const binderTexts: string[] = [], instances: string[] = [], patternTexts: string[] = [], requires: string[] = [];
    const shapes: { parameter: string; column: number; ctor: string; fields: readonly string[] }[] = [];
    patterns.forEach((pattern, index) => {
      const parameter = parameters[index]!;
      const column = columns[index]!;
      const type = binders[index]!.type;
      if (pattern.kind === "var") {
        const name = pattern.name === "_" ? parameter : pattern.name;
        if (name !== parameter) values.set(name, parameter);
        binderTexts.push(`(${name} : ${type})`); instances.push(parameter); patternTexts.push(name);
        for (const decision of tested.get(index) ?? []) {
          if (!decision.ctor) continue;
          // The last constructor holds by elimination: its tests are the others' negations.
          const tests = column.constructors.map(item => item.name);
          if (decision.holds && decision.ctor === tests.at(-1) && tests.length > 1) continue;
          const test = measuredTest(column, decision.ctor, name);
          requires.push(decision.holds ? test : `¬(${test})`);
        }
        return;
      }
      patternTexts.push(pattern.text);
      if (!pattern.fields.length) return;
      const ctorRecord = column.constructors.find(item => item.name === pattern.ctor)!;
      pattern.fields.forEach((field, fieldIndex) => {
        const term = measuredField(column, pattern.ctor, fieldIndex, parameter);
        const fieldType = ctorRecord.fields[fieldIndex]!.type;
        // A field whose element set is ℕ, ℤ, or ℝ is placed there, so the
        // arithmetic and order around it read in that sort.
        const elementIndex = column.datatypeParameters.indexOf(fieldType);
        const letter = ({ "ℕ": "N", "ℤ": "Z", "ℝ": "R" } as Record<string, string>)[column.arguments[elementIndex] ?? ""];
        values.set(field, letter ? `(${term}:${letter})` : term);
        instances.push(term);
        if (column.kind === "nat" || fieldType === "self") binderTexts.push(`(${field} : ${type})`);
        else {
          const parameterIndex = column.datatypeParameters.indexOf(fieldType);
          const element = parameterIndex >= 0 ? column.arguments[parameterIndex] : undefined;
          if (element === "ℕ") binderTexts.push(`(${field} : Nat)`);
          else {
            binderTexts.push(`(${field} : Set)`);
            if (element !== undefined) requires.unshift(`${field} ∈ ${element}`);
          }
        }
      });
      shapes.push({ parameter, column: index, ctor: pattern.ctor, fields: pattern.fields });
    });
    leaves.push({ binders: binderTexts.join(" "), requires, instances, patterns: patternTexts, rhs, shapes });
    return measuredSubstitute(text, values);
  };
  const tests = new Map<string, MeasuredTestShape>();
  const render = (node: Tree): string => {
    if (node.kind === "leaf") return leafText(node.row, node.tested);
    const test = measuredTest(columns[node.column]!, node.ctor, parameters[node.column]!);
    if (columns[node.column]!.kind !== "nat") tests.set(test, { ctor: node.ctor, value: parameters[node.column]! });
    return `if ${test} then (${render(node.yes)}) else (${render(node.no)})`;
  };
  const body = render(tree);
  const unused = rows.findIndex((_, index) => !used.has(index));
  if (unused >= 0) throw new SurfaceError(rows[unused]!.line, "this clause is never reached: the clauses before it cover every case it matches");
  return { body, tests, leaves, columns };
}

/** The line of a definition's termination argument, `measure μ by tactic` or `measure μ`. */
export function measuredClauseIndex(block: readonly SourceLine[]): number {
  return block.findIndex((item, index) => index > 0 && /^measure\s/u.test(item.text));
}

/** The carriers of the parameter types a definition by a measure takes. */
export const MEASURED_CARRIERS: Readonly<Record<string, string>> = { Nat: "ℕ", Integer: "ℤ", Real: "ℝ" };
/** The carrier of a parameter type: ℕ, ℤ, ℝ, or lists(A) for List(A). */
export function measuredCarrier(type: string): string | undefined {
  const list = /^List\((.+)\)$/u.exec(type);
  return MEASURED_CARRIERS[type] ?? (list ? `lists(${list[1]})` : undefined);
}

/** A type applied to a term: Nat(n), or List(A, xs) for List(A). */
export function measuredTyping(type: string, term: string): string {
  const applied = /^([^()\s]+)\((.+)\)$/u.exec(type);
  return applied ? `${applied[1]}(${applied[2]}, ${term})` : `${type}(${term})`;
}

/** The placement `(t:N)` that reads a term in each of those types. */
export const MEASURED_PLACEMENTS: Readonly<Record<string, string>> = { Nat: "N", Integer: "Z", Real: "R" };

export type MeasuredTree =
  | { readonly kind: "if"; readonly condition: string; readonly test?: MeasuredTestShape; readonly yes: MeasuredTree; readonly no: MeasuredTree }
  | { readonly kind: "leaf"; readonly text: string };

export const MEASURED_OPEN = "([{⟨";
export const MEASURED_CLOSE = ")]}⟩";
export const MEASURED_IDENTIFIER = /[\p{L}\p{M}\p{N}_'.]/u;

/** The keywords if, then, and else of a body, outside brackets, with their offsets. */
export function measuredKeywords(text: string): { readonly word: string; readonly index: number }[] {
  const found: { word: string; index: number }[] = [];
  let depth = 0;
  for (let index = 0; index < text.length; index += 1) {
    const char = text[index]!;
    if (MEASURED_OPEN.includes(char)) { depth += 1; continue; }
    if (MEASURED_CLOSE.includes(char)) { depth -= 1; continue; }
    if (depth !== 0 || (index > 0 && MEASURED_IDENTIFIER.test(text[index - 1]!))) continue;
    for (const word of ["if", "then", "else"]) {
      const after = text[index + word.length];
      if (text.startsWith(word, index) && (after === undefined || !MEASURED_IDENTIFIER.test(after))) found.push({ word, index });
    }
  }
  return found;
}

/** The text without the brackets that enclose all of it. */
export function measuredUnwrap(text: string): string {
  let current = text.trim();
  while (current.startsWith("(") && current.endsWith(")")) {
    let depth = 0, closes = -1;
    for (let index = 0; index < current.length; index += 1) {
      if (MEASURED_OPEN.includes(current[index]!)) depth += 1;
      else if (MEASURED_CLOSE.includes(current[index]!)) { depth -= 1; if (depth === 0) { closes = index; break; } }
    }
    if (closes !== current.length - 1) break;
    current = current.slice(1, -1).trim();
  }
  return current;
}

/** The if … then … else … structure of a body, its branches down to the expressions without one. */
/** Whether a name in scope is a predicate, for reading a condition. */
export function measuredPredicate(kernel: Kernel, scope: SurfaceScope): (name: string) => boolean {
  return name => resolveOptional(name, scope, candidate => kernel.predicates.has(candidate)) !== undefined;
}

/**
 * A condition as a formula: a Boolean term t, as in `if le((x, y)) then`, is
 * the formula t = true; a comparison, a connective, or a predicate such as
 * Even(n) is already one.
 */
export function measuredCondition(text: string, isPredicate?: (name: string) => boolean): string {
  if (!isPredicate) return text;
  const relations = ["=", "≠", "<", "≤", ">", "≥", "∈", "∉", "⊆", "∧", "∨", "¬", "→", "↔", "∀", "∃"];
  if (relations.some(token => findTopLevel(text, token) >= 0)) return text;
  const head = /^([\p{L}_][\p{L}\p{M}\p{N}_.']*)\s*\(/u.exec(text)?.[1];
  if (head && isPredicate(head)) return text;
  return `${text} = Grace.Core.Data.Bool.true`;
}

export function measuredTree(text: string, line: number, isPredicate?: (name: string) => boolean,
  tests?: ReadonlyMap<string, MeasuredTestShape>): MeasuredTree {
  const body = measuredUnwrap(text);
  const keywords = measuredKeywords(body);
  if (keywords[0]?.word !== "if" || keywords[0].index !== 0) {
    if (keywords.length) throw new SurfaceError(line, "a definition by a measure takes if … then … else … as its whole body or as a branch of one");
    return { kind: "leaf", text: body };
  }
  let pending = 0, thenAt = -1, elseAt = -1;
  for (const keyword of keywords.slice(1)) {
    if (keyword.word === "if") { pending += 1; continue; }
    if (thenAt < 0) {
      if (keyword.word === "then" && pending === 0) thenAt = keyword.index;
      else if (keyword.word === "else" && pending > 0) pending -= 1;
      continue;
    }
    if (keyword.word === "else") {
      if (pending === 0) { elseAt = keyword.index; break; }
      pending -= 1;
    }
  }
  if (thenAt < 0 || elseAt < 0) throw new SurfaceError(line, "expected if … then … else …");
  const condition = measuredCondition(body.slice(2, thenAt).trim(), isPredicate);
  const test = tests?.get(condition);
  return {
    kind: "if", condition, ...(test ? { test } : {}),
    yes: measuredTree(body.slice(thenAt + 4, elseAt), line, isPredicate, tests),
    no: measuredTree(body.slice(elseAt + 4), line, isPredicate, tests),
  };
}

/** The calls of `name` in a text, with their offsets and argument texts. */
export function measuredCalls(text: string, name: string): { readonly start: number; readonly end: number; readonly args: string[] }[] {
  const calls: { start: number; end: number; args: string[] }[] = [];
  let from = 0;
  for (;;) {
    const start = text.indexOf(name, from);
    if (start < 0) return calls;
    from = start + name.length;
    if (start > 0 && MEASURED_IDENTIFIER.test(text[start - 1]!)) continue;
    let open = from;
    while (text[open] === " ") open += 1;
    if (text[open] !== "(") continue;
    let depth = 0, close = -1;
    const commas: number[] = [];
    for (let index = open; index < text.length; index += 1) {
      const char = text[index]!;
      if (MEASURED_OPEN.includes(char)) depth += 1;
      else if (MEASURED_CLOSE.includes(char)) { depth -= 1; if (depth === 0) { close = index; break; } }
      else if (char === "," && depth === 1) commas.push(index);
    }
    if (close < 0) return calls;
    const bounds = [open, ...commas, close];
    calls.push({ start, end: close + 1, args: bounds.slice(0, -1).map((at, index) => text.slice(at + 1, bounds[index + 1]).trim()) });
    from = close + 1;
  }
}

/** The text with each parameter, as a whole identifier, replaced by its value. */
export function measuredSubstitute(text: string, values: ReadonlyMap<string, string>): string {
  return text.replace(/[\p{L}_][\p{L}\p{M}\p{N}_'.]*/gu, (word, offset: number) =>
    offset > 0 && MEASURED_IDENTIFIER.test(text[offset - 1]!) ? word : values.get(word) ?? word);
}

/**
 * A definition whose recursion ends with `measure μ by tactic`, or with
 * `measure μ` and a `proof` of one bullet per recursive call, as the
 * declarations that construct it: the measure as a graph on the tuple of
 * parameters, the order of smaller measure (well-founded, by
 * measureOrder.wellFounded), the function by well-founded recursion along
 * it, one decrease theorem per recursive call under the conditions of its
 * branches, the stated equation as a theorem, and the result type by
 * induction along the measure. Each is an ordinary declaration the kernel
 * checks; the lines replace the definition's own in the module.
 */
export function expandMeasuredDefinition(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): SourceLine[] {
  const header = block[0]!;
  const clauseAt = measuredClauseIndex(block);
  const clause = block[clauseAt]!;
  // Clauses `| patterns => value` after the header compile to a body.
  const clauseLines = joinDefinitionClauseContinuations(block.slice(0, clauseAt)).slice(1).filter(item => item.text.startsWith("|"));
  let clauses: MeasuredClauses | undefined;
  let definition = joinDeclarationLines(block.slice(0, clauseAt));
  if (clauseLines.length) {
    const headText = joinDeclarationLines(block.slice(0, block.findIndex(item => item.text.startsWith("|")))).replace(/\s*(?:→|->)\s*(\S+)$/u, " : $1");
    const clauseHead = /^def\s+(\S+)\s*(.*)$/u.exec(headText);
    if (!clauseHead) throw new SurfaceError(header.number, "expected `def f (xs : List(A)) : B` and then its clauses");
    const clauseGroups = parseBinderGroups(clauseHead[2]!, header.number);
    clauses = compileMeasuredClauses(kernel, scope, clauseGroups.binders, clauseLines, header.number);
    definition = `${headText} := ${clauses.body}`;
  }
  const assign = findTopLevel(definition, ":=");
  const head = /^def\s+(\S+)\s*(.*)$/u.exec(assign < 0 ? "" : definition.slice(0, assign).trim());
  if (!head) throw new SurfaceError(header.number, "a definition by a measure is written `def f (a b : Nat) : Nat := body`, then `measure μ by tactic`");
  const name = head[1]!;
  const groups = parseBinderGroups(head[2]!, header.number);
  const result = /^:\s*(\S+)$/u.exec(groups.rest.trim())?.[1];
  if (!result) throw new SurfaceError(header.number, "a definition by a measure states its result type, `: Nat`");
  const parameters = groups.binders.map(item => item.name);
  if (!parameters.length) throw new SurfaceError(header.number, "a definition by a measure takes parameters");
  for (const needed of ["measureOrder.wellFounded", "measureOrder.induction", "Functional.apply_of_mem", "fst.pair", "ifThenElse.then", "Ordinal.natural"]) {
    if (!resolveOptional(needed, scope, candidate => kernel.theorems.has(candidate))) {
      throw new SurfaceError(header.number, `a definition by a measure is built from ${needed} and the rest of Grace.Cumulus.Set.Ordinal.Recursion; import it`);
    }
  }
  const resultCarrier = MEASURED_CARRIERS[result];
  const body = definition.slice(assign + 2).trim();
  const binderText = groups.binders.map(item => `(${item.name} : ${item.type})`).join(" ");

  // The termination argument: the measure, and the proof of each decrease.
  let measure: string;
  let shared: SourceLine[] | undefined;
  let bullets: SourceLine[][] | undefined;
  let after = block.slice(clauseAt + 1).filter(item => item.text);
  // `ensures P [by tactic]`: a property of every result, proved along the
  // same induction as the result type; a decrease may assume it of the
  // value of a call inside another.
  const ensuresLine = after.find(item => /^ensures\s/u.test(item.text));
  after = after.filter(item => item !== ensuresLine);
  const ensuresMatch = ensuresLine ? /^ensures\s+(.+?)(?:\s+by\s+(.+))?$/u.exec(ensuresLine.text)! : undefined;
  const ensuresTactic = ensuresMatch?.[2] ?? "omega";
  const sentence = /^measure\s+(.+?)(?:\s+by\s+(.+))?$/u.exec(clause.text)!;
  measure = sentence[1]!;
  if (sentence[2]) {
    shared = [{ ...clause, text: sentence[2], indent: 2 }, ...after.map(item => ({ ...item, indent: item.indent + 2 }))];
  } else {
    if (after.length) {
      if (after[0]!.text !== "proof") throw new SurfaceError(after[0]!.number, "after the measure comes `by tactic` on its line, or `proof` and one bullet per recursive call");
      bullets = [];
      for (const item of after.slice(1)) {
        const bullet = /^[.·]\s+(.*)$/u.exec(item.text);
        if (bullet) bullets.push([{ ...item, text: bullet[1]!, indent: 2 }]);
        else if (bullets.length) bullets.at(-1)!.push({ ...item, indent: 2 + item.indent - (after[1]!.indent + 2) });
        else throw new SurfaceError(item.number, "each decrease proof is a bullet `. tactic`, one per recursive call in the order they appear");
      }
    }
  }

  // The recursive calls, each with the conditions of the branches above it.
  const tree = measuredTree(body, header.number, measuredPredicate(kernel, scope), clauses?.tests);
  const calls: { readonly args: string[]; readonly placed: string[]; readonly inner: string[]; readonly innerArgs: string[][]; readonly conditions: string[] }[] = [];
  const shortName = name.split(".").at(-1)!;
  const callsIn = (text: string) => measuredCalls(text, name).length ? measuredCalls(text, name) : name !== shortName ? measuredCalls(text, shortName) : [];
  // Every call, those in another call's arguments too, outer first.
  const deepCalls = (text: string): { readonly args: string[] }[] =>
    callsIn(text).flatMap(call => [call, ...call.args.flatMap(deepCalls)]);
  // A call's value, read before its result type is proved, is placed in
  // that type, as a parameter is.
  const placement = MEASURED_PLACEMENTS[result];
  const placeCalls = (text: string): string => {
    let placed = text;
    for (const call of [...callsIn(placed)].reverse()) {
      const inner = `${placed.slice(call.start, call.end).slice(0, placed.slice(call.start, call.end).indexOf("("))}(${call.args.map(placeCalls).join(", ")})`;
      placed = `${placed.slice(0, call.start)}${placement ? `(${inner}:${placement})` : inner}${placed.slice(call.end)}`;
    }
    return placed;
  };
  const collect = (node: MeasuredTree, conditions: string[]): void => {
    if (node.kind === "if") {
      if (callsIn(node.condition).length) {
        throw new SurfaceError(clause.number, `a definition by a measure does not yet take a recursive call in the condition of an if: ${node.condition}`);
      }
      collect(node.yes, [...conditions, node.condition]);
      collect(node.no, [...conditions, `¬(${node.condition})`]);
      return;
    }
    for (const call of deepCalls(node.text)) {
      if (call.args.length !== parameters.length) {
        throw new SurfaceError(header.number, `${name} takes ${parameters.length} arguments, but a recursive call gives ${call.args.length}`);
      }
      const innerArgs = call.args.flatMap(deepCalls).map(item => item.args.map(placeCalls));
      const inner = innerArgs.map(items => `${shortName}(${items.join(", ")})`);
      calls.push({ args: call.args, placed: call.args.map(placeCalls), inner, innerArgs, conditions });
    }
  };
  collect(tree, []);
  if (!calls.length) throw new SurfaceError(clause.number, `${name} makes no recursive call, so it needs no measure; write it as a plain def`);
  if (bullets && bullets.length !== calls.length) {
    throw new SurfaceError(clause.number, `${name} makes ${calls.length} recursive call${calls.length === 1 ? "" : "s"}, so the proof needs ${calls.length} bullet${calls.length === 1 ? "" : "s"}, one per call in order; it has ${bullets.length}`);
  }

  // A parameter every call passes along unchanged is fixed: it is a
  // parameter of the whole construction and may have any type. The others
  // move, and range over the carriers of their types.
  const fixedNames = new Set(parameters.filter((item, index) => calls.every(call => call.args[index]!.trim() === item)));
  if (fixedNames.size === parameters.length) fixedNames.clear();
  const movingIndex = parameters.map((_, index) => index).filter(index => !fixedNames.has(parameters[index]!));
  const pick = <T,>(items: readonly T[]): T[] => movingIndex.map(index => items[index]!);
  const moving = pick(parameters);
  const movingBinders = pick(groups.binders);
  for (const binder of movingBinders) {
    if (!measuredCarrier(binder.type)) {
      throw new SurfaceError(header.number, `${binder.name} changes from call to call, so it ranges over a set: its type is one of ${Object.keys(MEASURED_CARRIERS).join(", ")}, or List(A); it has type ${binder.type}. A parameter every call passes along unchanged may have any type`);
    }
  }
  const carriers = movingBinders.map(item => measuredCarrier(item.type)!);
  const fixed = parameters.filter(item => fixedNames.has(item));
  const fixedAt = fixed.map(item => `${item}, `).join("");
  const fixedBinders = fixed.length ? `(${fixed.join(" ")} : Set) ` : "";
  const fixedArgs = fixed.length ? ` at ${fixed.join(", ")}` : "";
  const graphOf = fixed.length ? `${name}.measure(${fixed.join(", ")})` : `${name}.measure`;
  const measuresOf = fixed.length ? `${name}.measures(${fixed.join(", ")})` : `${name}.measures`;
  const typedOf = fixed.length ? `${name}.typed(${fixed.join(", ")})` : `${name}.typed`;
  // Values for the moving parameters spread over all of them, fixed ones as themselves.
  const spread = (values: readonly string[]): string[] => parameters.map(item => fixedNames.has(item) ? item : values[moving.indexOf(item)]!);

  // Names that stand for the tuple of parameters and its pieces.
  const taken = new Set(parameters);
  const fresh = (base: string): string => { let candidate = base, index = 2; while (taken.has(candidate)) candidate = `${base}${index++}`; taken.add(candidate); return candidate; };
  // Named after the definition: a placement such as (fst(input):N) made in
  // a definition stays with its term in the module, so the next one's
  // tuple must be a different term.
  const input = fresh(`${shortName}Input`), other = fresh(`${shortName}Other`), history = fresh("history");
  const nest = (items: readonly string[]): string =>
    items.length === 1 ? items[0]! : items.length === 2 ? `(${items[0]}, ${items[1]})` : `(${items[0]}, ${nest(items.slice(1))})`;
  const domainOf = (items: readonly string[]): string =>
    items.length === 1 ? items[0]! : items.length === 2 ? `${items[0]} × ${items[1]}` : `${items[0]} × (${domainOf(items.slice(1))})`;
  const domain = domainOf(carriers);
  const domainParen = carriers.length === 1 ? domain : `(${domain})`;
  const projections = (variable: string, count: number): string[] =>
    count === 1 ? [variable] : [`fst(${variable})`, ...projections(`snd(${variable})`, count - 1)];
  // Moving parameters take the values given; a fixed parameter of a type
  // with a placement is placed in it, so the construction reads it as the
  // definition does.
  const fixedPlaced = groups.binders.filter(item => fixedNames.has(item.name) && MEASURED_PLACEMENTS[item.type])
    .map(item => [item.name, `(${item.name}:${MEASURED_PLACEMENTS[item.type]})`] as const);
  const at = (values: readonly string[]): Map<string, string> => new Map([...fixedPlaced, ...moving.map((item, index) => [item, values[index]!] as const)]);
  // A pair (m, n) of naturals measures lexicographically, by the ordinal
  // ω·m + n: its decreases are m' < m ∨ (m' = m ∧ n' < n).
  const lexicographic = (() => {
    const text = measure.trim();
    if (!text.startsWith("(") || measuredUnwrap(text) === text) return undefined;
    const inner = measuredUnwrap(text);
    const parts: string[] = [];
    let depth = 0, from = 0;
    for (let index = 0; index < inner.length; index += 1) {
      const char = inner[index]!;
      if (MEASURED_OPEN.includes(char)) depth += 1;
      else if (MEASURED_CLOSE.includes(char)) depth -= 1;
      else if (char === "," && depth === 0) { parts.push(inner.slice(from, index).trim()); from = index + 1; }
    }
    parts.push(inner.slice(from).trim());
    if (parts.length === 1) return undefined;
    if (parts.length !== 2) throw new SurfaceError(clause.number, "a lexicographic measure is currently a pair (m, n) of naturals");
    return parts as [string, string];
  })();
  const partAt = (part: string, values: readonly string[]): string => measuredSubstitute(part, at(values.map(item => `(${item})`)));
  const measureAt = (values: readonly string[]): string => lexicographic
    ? `lexMeasure(${partAt(lexicographic[0], values)}, ${partAt(lexicographic[1], values)})`
    : measuredSubstitute(measure, at(values.map(item => `(${item})`)));
  const point = nest(moving);
  const resultName = fresh("result");
  const ensuresBase = (() => {
    if (!ensuresMatch) return undefined;
    let text = ensuresMatch[1]!;
    for (const call of [...callsIn(text)].reverse()) {
      if (call.args.join(",") !== parameters.join(",")) {
        throw new SurfaceError(ensuresLine!.number, `ensures speaks of the result ${shortName}(${parameters.join(", ")}); it has ${text.slice(call.start, call.end)}`);
      }
      text = `${text.slice(0, call.start)}${resultName}${text.slice(call.end)}`;
    }
    return text;
  })();
  const ensuresWith = (values: readonly string[], value: string): string => measuredSubstitute(ensuresBase!,
    new Map([...parameters.map((item, index) => [item, `(${values[index]})`] as const), [resultName, `(${value})`]]));
  const placedValue = (values: readonly string[]): string => placeCalls(`${shortName}(${values.join(", ")})`);
  // Membership of a tuple of naturals in the domain.
  const member = (values: readonly string[]): string =>
    values.length === 1 ? "typecheck" : "exact product.pair with *";

  // Is the measure a natural number? Its decreases are then `<` of naturals.
  let natural = false;
  try {
    const natPredicate = resolveOptional("Nat", scope, candidate => kernel.predicates.get(candidate) === 1);
    // Each parameter has its own type: Nat(n), Integer(z), Real(x).
    const typings = groups.binders.flatMap(item => {
      if (item.type === "Set") return [];
      try { return [parseFormula(measuredTyping(item.type, item.name), kernel, new Set(parameters), clause.number, scope)]; }
      catch { return []; }
    });
    const isNatural = (text: string): boolean => {
      const term = parseTerm(text, kernel, new Set(parameters), clause.number,
        { ...scope, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...typings] });
      return natPredicate !== undefined && proveRefinement(kernel, term, natPredicate, [], typings) !== undefined;
    };
    if (lexicographic) {
      const notNatural = lexicographic.find(part => !isNatural(part));
      if (notNatural) throw new SurfaceError(clause.number, `each component of a lexicographic measure is a natural number; ${notNatural} is not`);
      if (!resolveOptional("lexMeasure", scope, candidate => kernel.functions.has(candidate))) {
        throw new SurfaceError(clause.number, "a lexicographic measure needs lexMeasure: import Grace.Cumulus.Set.Ordinal.Recursion");
      }
    } else natural = isNatural(measure);
  } catch (error) {
    if (error instanceof SurfaceError) throw new SurfaceError(clause.number, `the measure ${measure} does not read: ${error.message.replace(/^line \d+: /u, "")}`);
    throw error;
  }

  // Each projection is placed in its parameter's type, so the measure and
  // the body read their arithmetic on it as they do on the parameter.
  // A projection is placed in its parameter's type, (fst(input):N), or for
  // a list read through listIn{A}, whose result type is List(A), so a list
  // function finds the element set.
  const inputPieces = projections(input, moving.length).map((item, index) => {
    const type = movingBinders[index]!.type;
    const letter = MEASURED_PLACEMENTS[type];
    const list = /^List\((.+)\)$/u.exec(type);
    return letter ? `(${item}:${letter})` : list ? `listIn{${list[1]}}(${item})` : item;
  });
  const hasList = movingBinders.some(item => /^List\(/u.test(item.type));
  // The rules that read the projections back as the parameters.
  const readBack = [...(moving.length > 1 ? ["fst.pair", "snd.pair"] : []), ...(hasList ? ["listIn.list_self"] : [])];
  const throughHistory = (source: string): string => {
    let text = source;
    for (const call of [...callsIn(text)].reverse()) {
      const read = `${history}(${nest(pick(call.args).map(item => `(${throughHistory(item)})`))})`;
      text = `${text.slice(0, call.start)}${placement ? `(${read}:${placement})` : read}${text.slice(call.end)}`;
    }
    return text;
  };
  const step = measuredSubstitute(throughHistory(body), at(inputPieces));
  const pieces = moving.map(item => `${item}Piece`);
  const lines: string[] = [];
  const emit = (text: string): void => { lines.push(...text.split("\n")); };

  emit(`def ${name}.measures ${fixedBinders}: Set := { ${measureAt(inputPieces)} | ${input} ∈ ${domain} }`);
  emit(`defgraph ${name}.measure ${fixedBinders}(${input} ∈ ${domain}) : ${measuresOf} := ${measureAt(inputPieces)}
proof
  simp [${name}.measures]`);
  // The measure's values are ordinals.
  const opening = moving.length === 1
    ? [`  have inputTyped : ${measuredTyping(movingBinders[0]!.type, input)} by typecheck`,
      ...(readBack.length ? [`  try simp [${readBack.join(", ")}]`] : [])]
    : [`  obtain ⟨_, ${pieces[0]}, ${pieces[0]}Member, ${pieces.length === 2 ? pieces[1] : "restPiece"}, ${pieces.length === 2 ? pieces[1] : "restPiece"}Member, shape⟩ := product.membership.forward with member`,
      ...(pieces.length > 2 ? [`  obtain ⟨_, ${pieces[1]}, ${pieces[1]}Member, ${pieces[2]}, ${pieces[2]}Member, restShape⟩ := product.membership.forward with restPieceMember`, `  rw restShape at shape`] : []),
      `  rw shape`,
      ...movingBinders.map((binder, index) => `  have ${pieces[index]}Typed : ${measuredTyping(binder.type, pieces[index]!)} by typecheck`),
      ...(readBack.length ? [`  try simp [${readBack.join(", ")}]`] : [])];
  if (moving.length > 3) throw new SurfaceError(header.number, "a definition by a measure currently takes at most three parameters");
  const measureOnPieces = moving.length === 1 ? measureAt([input]) : measureAt(pieces);
  emit(`theorem ${name}.measure.ordinal ${fixedBinders}(${input} : Set)
  requires member : ${input} ∈ ${domain}
  shows ${graphOf}(${input}) ∈ Ordinal
proof
  rw ${name}.measure.value at ${fixedAt}${input} with member
${opening.join("\n")}
  ${lexicographic ? "exact lexMeasure.ordinal with *" : natural ? `exact Ordinal.natural at ${measureOnPieces}` : "typecheck"}`);
  emit(`theorem ${name}.measure.wellFounded ${fixedBinders}
  shows wellFoundedOn(measureOrder(${domain}, ${graphOf}), ${domain})
proof
  exact measureOrder.wellFounded with (${name}.measure.function${fixedArgs}), (${name}.measure.ordinal${fixedArgs})`);
  emit(`noncomputable well-founded def ${name}.measured (${fixedAt.replaceAll(",", "")}${input} : Set) : Set
  over ${domain} ordered by measureOrder(${domain}, ${graphOf})
  certified by ${name}.measure.wellFounded
  | ${input} using ${history} => ${step}`);
  emit(`theorem ${name}.call ${fixedBinders}(${input} ${other} : Set)
  requires inputMember : ${input} ∈ ${domain}
  requires otherMember : ${other} ∈ ${domain}
  requires before : ${graphOf}(${other}) ∈ ${graphOf}(${input})
  shows ${name}.measured.history(${fixedAt}${input})(${other}) = ${name}.measured(${fixedAt}${other})
proof
  have order := measureOrder.relates at ${domainParen}, ${graphOf}, ${other}, ${input} with otherMember, inputMember
  have related := order.backward with before
  have member : (${other}, ${name}.measured(${fixedAt}${other})) ∈ ${name}.measured.history(${fixedAt}${input})
    apply ${name}.measured.history.membership.backward
    exact ⟨${other}, otherMember, related, rfl⟩
  have bounded : ${name}.measured.history(${fixedAt}${input}) ⊆ ${domainParen} × ⋃ ⋃ ${name}.measured.history(${fixedAt}${input})
    intros pair pairMember
    obtain ⟨earlier, earlierMember, _, same⟩ := ${name}.measured.history.membership.forward with pairMember
    rw same
    apply product.pair
    . exact earlierMember
    . have inner := orderedPair.second_in_union at earlier, ${name}.measured(${fixedAt}earlier)
      rw ← same at inner
      have sub := union.subset_of_member with pairMember
      have mono := union.monotone with sub
      exact mono with inner
  have functional : Functional(${name}.measured.history(${fixedAt}${input}))
    intros first firstValue firstRelated secondValue secondRelated
    unfold relates at firstRelated
    unfold relates at secondRelated
    obtain ⟨firstPoint, _, _, firstSame⟩ := ${name}.measured.history.membership.forward with firstRelated
    obtain ⟨secondPoint, _, _, secondSame⟩ := ${name}.measured.history.membership.forward with secondRelated
    obtain ⟨firstLeft, firstRight⟩ := orderedPair.injective with firstSame
    obtain ⟨secondLeft, secondRight⟩ := orderedPair.injective with secondSame
    cc
  exact Functional.apply_of_mem with bounded, functional, member`);
  emit(`def ${name} ${binderText} : Set := ${name}.measured(${fixedAt}${point})`);
  // One theorem per recursive call: its measure is below the definition's.
  const decreasing = clauses ? `${name}.step_decreasing` : `${name}.decreasing`;
  // The default proof of a decrease: omega, and over lists first simp with
  // the length of a cons and the registered laws, such as the halves'.
  const defaultTactic = (): SourceLine[] => hasList || clauses
    ? ["try omega", "try simp [length.cons]", "try omega"].map(text => ({ ...clause, text, indent: 2 }))
    : [{ ...clause, text: "omega", indent: 2 }];
  const userScripts: SourceLine[][] = calls.map((_, index) => bullets ? bullets[index]! : shared ?? defaultTactic());
  // A decrease: the measure at the call's arguments below the measure at the target.
  const decreaseShows = (args: readonly string[], targets: readonly string[]): string => lexicographic
    ? (() => {
      const [first, second] = lexicographic.map(part => [partAt(part, pick(args)), partAt(part, pick(targets))] as const);
      return `${first![0]} < ${first![1]} ∨ (${first![0]} = ${first![1]} ∧ ${second![0]} < ${second![1]})`;
    })()
    : natural ? `${measureAt(pick(args))} < ${measureAt(pick(targets))}` : `${measureAt(pick(args))} ∈ ${measureAt(pick(targets))}`;
  // For clauses, the decreases are stated as the clauses are, over their
  // pattern variables, and proved by the user; the construction's own,
  // over destructors, follow from them, as each destructured argument is
  // the pattern at its head and tail.
  const userCalls: { readonly leaf: number; readonly args: string[]; readonly conditions: string[] }[] = [];
  if (clauses) {
    clauses.leaves.forEach((leaf, leafIndex) => {
      const visit = (node: MeasuredTree, conditions: string[]): void => {
        if (node.kind === "if") {
          visit(node.yes, [...conditions, node.condition]);
          visit(node.no, [...conditions, `¬(${node.condition})`]);
          return;
        }
        for (const call of deepCalls(node.text)) userCalls.push({ leaf: leafIndex, args: call.args, conditions });
      };
      visit(measuredTree(leaf.rhs, header.number, measuredPredicate(kernel, scope)), []);
    });
    if (userCalls.length !== calls.length) throw new SurfaceError(header.number, `the clauses of ${name} make ${userCalls.length} recursive calls, but their compiled body makes ${calls.length}`);
    userCalls.forEach((call, index) => {
      const leaf = clauses!.leaves[call.leaf]!;
      const requires = [...leaf.requires.map((condition, offset) => `  requires given${offset + 1} : ${condition}`),
        ...call.conditions.map((condition, offset) => `  requires h${offset + 1} : ${condition}`)];
      emit(`theorem ${name}.decreasing_${index + 1} ${leaf.binders}\n${requires.length ? `${requires.join("\n")}\n` : ""}  shows ${decreaseShows(call.args.map(placeCalls), leaf.patterns)}\nproof`);
      lines.push(`\u0000user:${index}`);
    });
  }
  // For each constructor a clause takes apart, by induction on the
  // datatype: that a value passing its test was built by it, the typing of
  // each field read by its projection, and the value as the constructor at
  // its projections.
  const shapeLemmas = new Map<string, { readonly built?: string; readonly fields: readonly (string | undefined)[]; readonly shape: string }>();
  for (const leaf of clauses?.leaves ?? []) for (const shape of leaf.shapes) {
    const column = clauses!.columns[shape.column]!;
    const key = `${shape.column}:${shape.ctor}`;
    if (column.kind !== "data" || shapeLemmas.has(key)) continue;
    const constructors = column.constructors;
    const position = constructors.findIndex(item => item.name === shape.ctor);
    const record = constructors[position]!;
    const lemma = `${name}.shape${shape.column + 1}_${shape.ctor.split(".").at(-1)}`;
    const p = parameters[shape.column]!;
    const truth = "Grace.Core.Data.Bool.true";
    const header = `${fixedBinders}(${p} : ${column.type})`;
    const branches = (premises: number, close: (other: typeof record) => string[]): string =>
      constructors.map(other => {
        const fieldNames = other.fields.map((_, index) => `z${index + 1}`);
        const recursive = other.fields.flatMap((field, index) => field.type === "self" ? [`ih${index + 1}`] : []);
        const intros = Array.from({ length: premises }, (_, index) => `premise${index + 1}`);
        return `  | ${other.name}${fieldNames.length ? `(${fieldNames.join(", ")})` : ""}${recursive.length ? ` using ${recursive.join(", ")}` : ""} =>
` +
          `${intros.length ? `    intros ${intros.join(" ")}
` : ""}${close(other).map(item => `    ${item}
`).join("")}`;
      }).join("").trimEnd();
    let built: string | undefined;
    if (position === constructors.length - 1 && constructors.length > 1) {
      built = `${lemma}.built`;
      const others = constructors.slice(0, -1);
      emit(`theorem ${built} ${header}
${others.map((other, index) => `  requires premise${index + 1} : ¬(${other.name}.is(${p}) = ${truth})`).join("\n")}
` +
        `  shows ${record.name}.is(${p}) = ${truth}
proof
  induction ${p}
${branches(others.length, other => other === record
          ? [`simp [${record.name}.is]`]
          : [`simp [${other.name}.is] at premise${others.indexOf(other) + 1}`])}`);
    }
    const fields = record.fields.map((field, fieldIndex) => {
      if (field.type === "Set") return undefined;
      const parameterIndex = column.datatypeParameters.indexOf(field.type);
      const projected = `${record.name}.${field.name}(${p})`;
      const typing = field.type === "self" ? measuredTyping(column.type, projected)
        : parameterIndex >= 0 ? `${projected} ∈ ${column.arguments[parameterIndex]}` : undefined;
      if (!typing) return undefined;
      const fieldLemma = `${lemma}.field${fieldIndex + 1}`;
      emit(`theorem ${fieldLemma} ${header}
  requires premise1 : ${record.name}.is(${p}) = ${truth}
  shows ${typing}
proof
  induction ${p}
` +
        branches(1, other => other === record ? [`simp [${record.name}.${field.name}]`] : [`simp [${other.name === record.name ? "" : `${record.name}.is`}] at premise1`]));
      return fieldLemma;
    });
    const rebuilt = `${record.name}(${record.fields.map(field => `${record.name}.${field.name}(${p})`).join(", ")})`;
    const shapeLemma = `${lemma}.shape`;
    emit(`theorem ${shapeLemma} ${header}
  requires premise1 : ${record.name}.is(${p}) = ${truth}
  shows ${p} = ${rebuilt}
proof
  induction ${p}
` +
      branches(1, other => other === record ? [`simp [${record.fields.map(field => `${record.name}.${field.name}`).join(", ")}]`] : [`simp [${record.name}.is] at premise1`]));
    shapeLemmas.set(key, { built, fields, shape: shapeLemma });
  }
  // Each recognizer a clause tests is a Boolean on the column's type, so
  // split reads the test.
  for (const [column, info] of (clauses?.columns ?? []).entries()) {
    if (info.kind !== "data") continue;
    const p = parameters[column]!;
    for (const tested of info.constructors.slice(0, -1)) {
      const branches = info.constructors.map(other => {
        const fieldNames = other.fields.map((_, index) => `z${index + 1}`);
        const recursive = other.fields.flatMap((field, index) => field.type === "self" ? [`ih${index + 1}`] : []);
        return `  | ${other.name}${fieldNames.length ? `(${fieldNames.join(", ")})` : ""}${recursive.length ? ` using ${recursive.join(", ")}` : ""} =>\n` +
          `    simp [${tested.name}.is]\n    try typecheck`;
      }).join("\n");
emit(`theorem ${name}.boolean${column + 1}_${tested.name.split(".").at(-1)} ${fixedBinders}(${p} : ${info.type})\n` +
        `  shows Grace.Core.Data.Bool(${tested.name}.is(${p}))\nproof\n  induction ${p}\n${branches}`);
    }
  }
  calls.forEach((call, index) => {
    const requires = [...call.conditions.map((condition, offset) => `  requires h${offset + 1} : ${condition}`),
      ...call.inner.map((value, offset) => `  requires typed${offset + 1} : ${measuredTyping(result, value)}`),
      ...(ensuresBase ? call.innerArgs.map((items, offset) => `  requires ensured${offset + 1} : ${ensuresWith(items, placedValue(items))}`) : [])];
    const shows = decreaseShows(call.placed, parameters);
    emit(`theorem ${decreasing}_${index + 1} ${binderText}\n${requires.length ? `${requires.join("\n")}\n` : ""}  shows ${shows}\nproof`);
    if (!clauses) { lines.push(`\u0000decrease:${index}`); return; }
    // From the clause's decrease, at the destructors, with each destructured
    // argument folded back from its head and tail.
    const leaf = clauses.leaves[userCalls[index]!.leaf]!;
    const proof: string[] = [];
    const truth = "Grace.Core.Data.Bool.true";
    // Each constructor taken apart: that it built the argument, and the
    // typing of the fields its projections read.
    leaf.shapes.forEach((shape, offset) => {
      const lemmas = shapeLemmas.get(`${shape.column}:${shape.ctor}`);
      if (!lemmas) return;
      const at = `${fixedAt}${shape.parameter}`;
      proof.push(lemmas.built ? `  have built${offset + 1} := ${lemmas.built} at ${at} with *`
        : `  have built${offset + 1} : ${shape.ctor}.is(${shape.parameter}) = ${truth} by assumption`);
      lemmas.fields.forEach((field, fieldIndex) => {
        if (field) proof.push(`  have field${offset + 1}_${fieldIndex + 1} := ${field} at ${at} with built${offset + 1}`);
      });
    });
    proof.push(`  have smaller := ${name}.decreasing_${index + 1} at ${leaf.instances.join(", ")} with *`);
    leaf.shapes.forEach((shape, offset) => {
      const lemmas = shapeLemmas.get(`${shape.column}:${shape.ctor}`);
      const pattern = leaf.patterns[shape.column]!;
      if (lemmas) proof.push(`  have shape${offset + 1} := ${lemmas.shape} at ${fixedAt}${shape.parameter} with built${offset + 1}`);
      else proof.push(`  have shape${offset + 1} : ${shape.parameter} = ${measuredSubstitute(pattern, new Map(shape.fields.map(field => [field, `(${shape.parameter} - 1)`])))} by omega`);
      proof.push(`  try rw ← shape${offset + 1} at smaller`);
    });
    proof.push("  exact smaller");
    emit(proof.join("\n"));
  });

  // The equation as written, its calls placed in the result type.
  const stated = placeCalls(body);
  const typedResult = result !== "Set";
  const script: string[] = [];
  // A leaf of the step: each call, innermost first, is read from the
  // history at a point of smaller measure and folded back to the function.
  // In the proof of the result type each value read is typed by induction.
  const leafScript = (text: string, indent: string, typed: boolean, names: readonly string[], rename: ReadonlyMap<string, string>): void => {
    const here = nest(pick(names));
    const found = deepCalls(text);
    // A call that occurs twice is read once: rw rewrites every occurrence.
    const seen = new Set<string>();
    [...found].reverse().forEach((call, order) => {
      const placedArgs = call.args.map(placeCalls);
      const key = placedArgs.join("\u0001");
      if (seen.has(key)) return;
      seen.add(key);
      const index = calls.findIndex(item => item.placed.map(piece => measuredSubstitute(piece, rename)).join("\u0001") === placedArgs.join("\u0001"));
      const k = `${order + 1}`;
      const target = nest(pick(placedArgs).map(item => `(${item})`));
      script.push(`${indent}have next${k} : ${target} ∈ ${domain} by ${member(pick(call.args))}`);
      script.push(`${indent}have smaller${k} := ${decreasing}_${index + 1} at ${names.join(", ")} with *`);
      script.push(`${indent}have before${k} : ${graphOf}(${target}) ∈ ${graphOf}(${here})`);
      script.push(`${indent}  rw [(${name}.measure.value at ${fixedAt}${target} with next${k}), (${name}.measure.value at ${fixedAt}${here} with point)]`);
      if (!lexicographic && !natural) {
        // The decrease is the goal itself once the projections are read.
        script.push(readBack.length ? `${indent}  simp [${readBack.join(", ")}, smaller${k}]` : `${indent}  exact smaller${k}`);
      } else {
        if (readBack.length) script.push(`${indent}  try simp [${readBack.join(", ")}]`);
        script.push(`${indent}  exact ${lexicographic ? `lexMeasure.less with smaller${k}` : `membership.of_Less with smaller${k}`}`);
      }
      script.push(`${indent}rw ${name}.call at ${fixedAt}${here}, ${target} with point, next${k}, before${k}`);
      script.push(`${indent}have same${k} : ${name}.measured(${fixedAt}${target}) = ${name}(${placedArgs.map(item => `(${item})`).join(", ")}) by unfold ${name}; rfl`);
      script.push(`${indent}rw same${k}`);
      if (typed) {
        script.push(`${indent}have earlier${k} := below with ${target}, next${k}, before${k}`);
        script.push(`${indent}simp [${name}.typed] at earlier${k}`);
        script.push(`${indent}rw same${k} at earlier${k}`);
        if (ensuresBase) {
          script.push(`${indent}have typed${k} := earlier${k}.right.left`);
          script.push(`${indent}have ensured${k} := earlier${k}.right.right`);
        } else script.push(`${indent}have typed${k} := earlier${k}.right`);
      } else if (ensuresBase) {
        script.push(`${indent}have ensured${k} := ${name}.ensures at ${placedArgs.map(item => `(${item})`).join(", ")}`);
      }
    });
    if (typed && ensuresBase) {
      script.push(`${indent}constructor`);
      script.push(`${indent}. typecheck`);
      script.push(`${indent}. ${ensuresTactic}`);
    } else if (typed) script.push(`${indent}typecheck`);
    else script.push(`${indent}${found.length ? "try rfl" : "rfl"}`);
  };
  // After a split on a constructor test, the branch where a constructor
  // built the value types the fields its projections read; reaching the
  // last constructor by elimination first proves that it built the value.
  const constructorFacts = (node: Extract<MeasuredTree, { kind: "if" }>, holds: boolean, names: readonly string[], indent: string): string[] => {
    if (!node.test || !clauses) return [];
    const { ctor: tested, value } = node.test;
    const column = names.indexOf(value!);
    if (column < 0) return [];
    const constructors = clauses.columns[column]?.constructors.map(item => item.name) ?? [];
    const position = constructors.indexOf(tested!);
    const ctor = holds ? tested! : position === constructors.length - 2 ? constructors.at(-1)! : undefined;
    const lemmas = ctor ? shapeLemmas.get(`${column}:${ctor}`) : undefined;
    if (!lemmas) return [];
    const at = `${fixedAt}${value}`;
    const tag = `${column + 1}_${ctor!.split(".").at(-1)}`;
    return [
      ...(holds || !lemmas.built ? [] : [`${indent}have built${tag} := ${lemmas.built} at ${at} with *`]),
      ...lemmas.fields.flatMap((field, index) => field ? [`${indent}have field${tag}_${index + 1} := ${field} at ${at} with *`] : []),
    ];
  };
  const treeScript = (node: MeasuredTree, indent: string, typed: boolean, names: readonly string[], rename: ReadonlyMap<string, string>): void => {
    if (node.kind === "leaf") { leafScript(node.text, indent, typed, names, rename); return; }
    // A constructor test is a Boolean, for split to read it.
    const test = clauses ? node.test : undefined;
    const testColumn = test ? names.indexOf(test.value) : -1;
    if (test && testColumn >= 0 && clauses!.columns[testColumn]?.kind === "data") {
      script.push(`${indent}have boolean${testColumn + 1}_${test.ctor.split(".").at(-1)} := ${name}.boolean${testColumn + 1}_${test.ctor.split(".").at(-1)} at ${fixedAt}${test.value} with *`);
    }
    script.push(`${indent}split`);
    const start = script.length;
    script.push(...constructorFacts(node, true, names, `${indent}  `));
    treeScript(node.yes, `${indent}  `, typed, names, rename);
    script[start] = `${indent}. ${script[start]!.trimStart()}`;
    const middle = script.length;
    script.push(...constructorFacts(node, false, names, `${indent}  `));
    treeScript(node.no, `${indent}  `, typed, names, rename);
    script[middle] = `${indent}. ${script[middle]!.trimStart()}`;
  };

  // The result type, by induction along the measure, from the step of the
  // recursion: the equation needs it where a call is inside another.
  if (typedResult) {
    const renamed = parameters.map(item => fixedNames.has(item) ? item : `${item}'`);
    const movingRenamed = pick(renamed);
    const rename = at(movingRenamed);
    const primedTree = (node: MeasuredTree): MeasuredTree => node.kind === "leaf"
      ? { kind: "leaf", text: measuredSubstitute(node.text, rename) }
      : { kind: "if", condition: measuredSubstitute(node.condition, rename),
          ...(node.test ? { test: { ctor: node.test.ctor, value: rename.get(node.test.value) ?? node.test.value } } : {}),
          yes: primedTree(node.yes), no: primedTree(node.no) };
    const primedPoint = nest(movingRenamed);
    script.push(`  have step : ∀ ${input} ∈ ${domain}, (∀ ${other} ∈ ${domain}, ${graphOf}(${other}) ∈ ${graphOf}(${input}) → ${other} ∈ ${typedOf}) → ${input} ∈ ${typedOf}`);
    script.push(`    intros ${moving.length === 1 ? movingRenamed[0] : input} inputMember below`);
    if (moving.length === 1) {
      script.push(`    have ${movingRenamed[0]}Typed : ${measuredTyping(movingBinders[0]!.type, movingRenamed[0]!)} by typecheck`);
      script.push(`    have point : ${movingRenamed[0]} ∈ ${domain} := inputMember`);
    } else {
      script.push(`    obtain ⟨_, ${movingRenamed[0]}, ${movingRenamed[0]}Member, ${moving.length === 2 ? movingRenamed[1] : "restPiece"}, ${moving.length === 2 ? movingRenamed[1] : "restPiece"}Member, shape⟩ := product.membership.forward with inputMember`);
      if (moving.length > 2) {
        script.push(`    obtain ⟨_, ${movingRenamed[1]}, ${movingRenamed[1]}Member, ${movingRenamed[2]}, ${movingRenamed[2]}Member, restShape⟩ := product.membership.forward with restPieceMember`);
        script.push(`    rw restShape at shape`);
      }
      script.push(`    rw shape`, `    rw shape at below`);
      movingBinders.forEach((binder, index) => script.push(`    have ${movingRenamed[index]}Typed : ${measuredTyping(binder.type, movingRenamed[index]!)} by typecheck`));
      script.push(`    have point : ${primedPoint} ∈ ${domain} by exact product.pair with *`);
    }
    script.push(`    simp [${name}.typed, point]`);
    script.push(`    rw ${name}.measured.equation.direct at ${fixedAt}${primedPoint} with point`);
    if (readBack.length) script.push(`    try simp [${readBack.join(", ")}]`);
    treeScript(primedTree(tree), "    ", true, renamed, rename);
    script.push(`  have all := measureOrder.induction with (${name}.measure.function${fixedArgs}), (${name}.measure.ordinal${fixedArgs}), step`);
    script.push(`  have point : ${point} ∈ ${domain} by ${member(moving)}`);
    script.push(`  have typed := all with ${point}, point`);
    script.push(`  simp [${name}.typed] at typed`);
    script.push(`  have same : ${name}.measured(${fixedAt}${point}) = ${name}(${parameters.join(", ")}) by unfold ${name}; rfl`);
    script.push(`  rw same at typed`);
    script.push(`  exact typed.right`);
    const typeName = `${name}.${result === "Nat" ? "natural" : "typed_value"}`;
    const measuredValue = placement ? `(${name}.measured(${fixedAt}${input}):${placement})` : `${name}.measured(${fixedAt}${input})`;
    emit(`def ${name}.typed ${fixedBinders}: Set := { ${input} ∈ ${domain} | ${measuredTyping(result, `${name}.measured(${fixedAt}${input})`)}${ensuresBase ? ` ∧ ${ensuresWith(spread(inputPieces), measuredValue)}` : ""} }`);
    if (ensuresBase) {
      emit(`theorem ${name}.invariant ${binderText}\n  shows ${measuredTyping(result, `${name}(${parameters.join(", ")})`)} ∧ ${ensuresWith(parameters, placedValue(parameters))}\nproof\n${script.join("\n")}`);
      emit(`instance ${typeName} ${binderText}\n  shows ${measuredTyping(result, `${name}(${parameters.join(", ")})`)}\nproof\n  have both := ${name}.invariant at ${parameters.join(", ")}\n  exact both.left`);
      emit(`theorem ${name}.ensures ${binderText}\n  shows ${ensuresWith(parameters, placedValue(parameters))}\nproof\n  have both := ${name}.invariant at ${parameters.join(", ")}\n  exact both.right`);
    } else {
      emit(`instance ${typeName} ${binderText}\n  shows ${measuredTyping(result, `${name}(${parameters.join(", ")})`)}\nproof\n${script.join("\n")}`);
    }
  }

  // The equation as written, from the step of the recursion.
  script.length = 0;
  script.push(`  have point : ${point} ∈ ${domain} by ${member(moving)}`);
  script.push(`  have value : ${name}(${parameters.join(", ")}) = ${name}.measured(${fixedAt}${point}) by unfold ${name}; rfl`);
  script.push(`  rw value`);
  script.push(`  rw ${name}.measured.equation.direct at ${fixedAt}${point} with point`);
  if (readBack.length) script.push(`  try simp [${readBack.join(", ")}]`);
  treeScript(tree, "  ", false, parameters, new Map(moving.map(item => [item, item])));
  emit(`theorem ${name}.equation ${binderText}\n  shows ${name}(${parameters.join(", ")}) = (${stated})\nproof\n${script.join("\n")}`);

  // Generated lines report at the end of the definition; a decrease proof
  // reports at the lines of its tactic, so its failure is located there.
  if (clauses) {
    // One equation per clause, as written, from the compiled one: each
    // destructor at a pattern reads back the pattern's variable.
    clauses.leaves.forEach((leaf, index) => {
      const proof: string[] = [];
      // A constructor without fields is typed for the equation's guards.
      leaf.patterns.forEach((pattern, column) => {
        const columnInfo = clauses.columns[column]!;
        const nullary = columnInfo.kind === "data" && !leaf.shapes.some(shape => shape.column === column) &&
          !/^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u.test(pattern);
        if (nullary) proof.push(`  have empty${column + 1} : ${measuredTyping(groups.binders[column]!.type, pattern)} by typecheck`);
      });
      proof.push(`  rw ${name}.equation`);
      const facts = leaf.requires.map((_, offset) => `given${offset + 1}`);
      leaf.shapes.forEach((shape, offset) => {
        if (clauses.columns[shape.column]!.kind !== "nat") return;
        const pattern = leaf.patterns[shape.column]!;
        const predecessor = shape.fields[0]!;
        proof.push(`  have positive${offset + 1} : ¬(${pattern} = 0) by omega`);
        proof.push(`  have back${offset + 1} : ${pattern} - 1 = ${predecessor} by omega`);
        facts.push(`positive${offset + 1}`, `back${offset + 1}`);
      });
      // The recognizers and projections of every datatype matched on.
      const laws = [...new Set(clauses.columns.flatMap(column => column.kind !== "data" ? [] :
        column.constructors.flatMap(ctor => [`${ctor.name}.is`, ...ctor.fields.map(field => `${ctor.name}.${field.name}`)])))];
      // boolChoice chooses once a recognizer has computed its test.
      proof.push(`  simp [${[...facts, ...laws, ...(laws.length ? ["boolChoice"] : [])].join(", ")}]`);
      const requires = leaf.requires.map((condition, offset) => `  requires given${offset + 1} : ${condition}`);
      emit(`theorem ${name}.equation_${index + 1} ${leaf.binders}\n${requires.length ? `${requires.join("\n")}\n` : ""}  shows ${shortName}(${leaf.patterns.join(", ")}) = (${placeCalls(leaf.rhs)})\nproof\n${proof.join("\n")}`);
    });
    clauses.leaves.forEach((_, index) => emit(`register equation ${name}.equation_${index + 1}${typedResult ? ` : ${result}` : ""}`));
  } else {
    emit(`register equation ${name}.equation${typedResult ? ` : ${result}` : ""}`);
  }
  // The kernel computes the function by its equation wherever the values
  // meet its typings: naturals and data directly, integers and a comparison
  // le : A × A → 𝔹 by the typing rules registered for them.
  emit(`register computation ${name}.equation`);

  // Generated lines follow the definition in numbering, which only their
  // order uses; the incremental cache keys them on the definition's source.
  // A decrease theorem keeps the lines of its tactic, so a failure there is
  // reported where it is written; its statement stands just before them.
  const last = block.findLast(item => item.text)!.number;
  const output: SourceLine[] = [];
  let pendingStatement: SourceLine[] = [];
  lines.forEach((raw, offset) => {
    const decrease = /^\u0000(decrease|user):(\d+)$/u.exec(raw);
    if (decrease) {
      const tactic = userScripts[Number(decrease[2])]!;
      const before = Math.max(header.number, tactic[0]!.number - 1);
      const userCall = decrease[1] === "user" ? userCalls[Number(decrease[2])]! : undefined;
      const call = userCall ?? calls[Number(decrease[2])]!;
      const target = userCall ? clauses!.leaves[userCall.leaf]!.patterns : parameters;
      const failureContext = `the recursive call ${shortName}(${call.args.join(", ")})${call.conditions.length ? `, where ${call.conditions.join(" and ")},` : ""} must have a smaller measure than ${shortName}(${target.join(", ")})`;
      output.push(...pendingStatement.map((item, index) => ({ ...item, number: before, ...(index === 0 ? { failureContext } : {}) })),
        ...tactic.map(item => ({ ...item, origin: last })));
      pendingStatement = [];
      return;
    }
    const generated: SourceLine = { number: last + offset + 1, text: raw.trim(), indent: raw.length - raw.trimStart().length, origin: last };
    if (/^theorem\s+\S+\.decreasing_\d+\s/u.test(generated.text) || pendingStatement.length) pendingStatement.push(generated);
    else output.push(generated);
  });
  return output;
}

/**
 * A definition's header and body as `def f (…) : B := body`; clauses
 * `| patterns => value` are compiled to their body first. Undefined for a
 * definition by clauses that is structural: some position takes a
 * pattern's tail or predecessor at every recursive call, which the
 * equation-style definition already checks, or the patterns are of a kind
 * the clause compiler does not read.
 */
export function measuredDefinitionText(kernel: Kernel, scope: SurfaceScope, block: readonly SourceLine[]): string | undefined {
  return measuredDefinition(kernel, scope, block)?.text;
}

/** The definition a measure is inferred for, and the constructor tests its compiled clauses make. */
function measuredDefinition(kernel: Kernel, scope: SurfaceScope, block: readonly SourceLine[]):
  { readonly text: string; readonly tests?: ReadonlyMap<string, MeasuredTestShape> } | undefined {
  const lines = joinDefinitionClauseContinuations(block);
  const clauseLines = lines.slice(1).filter(item => item.text.startsWith("|"));
  if (!clauseLines.length) return { text: joinDeclarationLines(block) };
  if (block.some(item => /^descends\s/u.test(item.text))) return undefined;
  const headText = joinDeclarationLines(block.slice(0, block.findIndex(item => item.text.startsWith("|")))).replace(/\s*(?:→|->)\s*(\S+)$/u, " : $1");
  const head = /^def\s+(\S+)\s*(.*)$/u.exec(headText);
  if (!head) return undefined;
  try {
    const groups = parseBinderGroups(head[2]!, block[0]!.number);
    const shortName = head[1]!.split(".").at(-1)!;
    const columns = groups.binders.map(binder => measuredColumn(kernel, scope, binder.type));
    const rows = clauseLines.map(item => {
      const text = item.text.replace(/^\|\s*/u, "");
      const arrow = findTopLevel(text, "=>");
      const written = splitTopLevel(text.slice(0, arrow), ",");
      const names = groups.binders.map(binder => binder.name);
      const pieces = written.length < names.length ? [...names.slice(0, names.length - written.length), ...written] : written;
      return { patterns: pieces.map((piece, index) =>
        measuredPattern(kernel, scope, piece, item.number, columns[index] ?? measuredColumn(kernel, scope, "Set"))), rhs: text.slice(arrow + 2) };
    });
    // Structural: a position whose argument is a recursive field of its
    // pattern, the tail of x :: xs or k in succ(k), in every call.
    const recursiveFields = (column: number, pattern: MeasuredPattern | undefined): string[] => {
      if (pattern?.kind !== "ctor") return [];
      const record = columns[column]!.constructors.find(item => item.name === pattern.ctor);
      return pattern.fields.filter((_, index) => record?.fields[index]?.type === "self");
    };
    const structural = groups.binders.some((_, column) => rows.every(row => {
      const fields = recursiveFields(column, row.patterns[column]);
      return measuredCalls(row.rhs, shortName).every(call => fields.includes(call.args[column]?.trim() ?? ""));
    }));
    if (structural) return undefined;
    // A call in a condition is for the structural checker, which says
    // precisely what it allows there.
    const inCondition = (node: MeasuredTree): boolean => node.kind === "if" &&
      (measuredCalls(node.condition, shortName).length > 0 || inCondition(node.yes) || inCondition(node.no));
    if (rows.some(row => inCondition(measuredTree(row.rhs, block[0]!.number, measuredPredicate(kernel, scope))))) return undefined;
    const compiled = compileMeasuredClauses(kernel, scope, groups.binders, clauseLines, block[0]!.number);
    return { text: `${headText} := ${compiled.body}`, tests: compiled.tests };
  } catch { return undefined; }
}

/**
 * The measure of a recursive definition written without one: a parameter,
 * or a pair of parameters in lexicographic order, whose decrease omega
 * proves at every recursive call under the conditions of its branches.
 * Undefined when the definition does not call itself; an error when it
 * does and no such measure is found.
 */
export function inferMeasure(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string | undefined {
  const header = block[0]!;
  const measured = measuredDefinition(kernel, scope, block);
  if (measured === undefined) return undefined;
  const definition = measured.text;
  const assign = findTopLevel(definition, ":=");
  const head = /^def\s+(\S+)\s*(.*)$/u.exec(assign < 0 ? "" : definition.slice(0, assign).trim());
  if (!head) return undefined;
  const name = head[1]!;
  const body = definition.slice(assign + 2).trim();
  const shortName = name.split(".").at(-1)!;
  const callsIn = (text: string) => measuredCalls(text, name).length ? measuredCalls(text, name) : name !== shortName ? measuredCalls(text, shortName) : [];
  if (!callsIn(body).length) return undefined;
  let groups: ReturnType<typeof parseBinderGroups>;
  try { groups = parseBinderGroups(head[2]!, header.number); } catch { return undefined; }
  if (!groups.binders.length) return undefined;
  const parameters = groups.binders.map(item => item.name);
  // A condition with the constructor test it is, when it is one, and whether it holds.
  interface Condition { readonly text: string; readonly test?: MeasuredTestShape; readonly holds: boolean }
  const calls: { readonly args: string[]; readonly conditions: Condition[] }[] = [];
  // A call inside another call's arguments stands there as an arbitrary
  // natural number, as its value is one whatever it is.
  const inner: string[] = [];
  const opaque = (text: string): string => {
    let result = text;
    for (const call of [...callsIn(result)].reverse()) {
      const value = `inner${inner.length + 1}`;
      inner.push(value);
      result = `${result.slice(0, call.start)}${value}${result.slice(call.end)}`;
    }
    return result;
  };
  const deep = (text: string): { readonly args: string[] }[] =>
    callsIn(text).flatMap(call => [{ args: call.args.map(opaque) }, ...call.args.flatMap(deep)]);
  const collect = (node: MeasuredTree, conditions: Condition[]): void => {
    if (node.kind === "if") {
      collect(node.yes, [...conditions, { text: node.condition, ...(node.test ? { test: node.test } : {}), holds: true }]);
      collect(node.no, [...conditions, { text: `¬(${node.condition})`, ...(node.test ? { test: node.test } : {}), holds: false }]);
      return;
    }
    for (const call of deep(node.text)) calls.push({ args: call.args, conditions });
  };
  collect(measuredTree(body, header.number, measuredPredicate(kernel, scope), measured.tests), []);
  if (calls.some(call => call.args.length !== parameters.length)) return undefined;
  // A parameter every call passes along unchanged may have any type; the
  // others range over the carriers of theirs.
  const fixed = new Set(parameters.filter((item, index) => calls.every(call => call.args[index]!.trim() === item)));
  if (groups.binders.some(item => !fixed.has(item.name) && !measuredCarrier(item.type))) return undefined;
  const natPredicate = resolveOptional("Nat", scope, candidate => kernel.predicates.get(candidate) === 1);
  if (!natPredicate) return undefined;
  const typings = [
    ...groups.binders.flatMap(item => {
      if (item.type === "Set") return [];
      try { return [parseFormula(measuredTyping(item.type, item.name), kernel, new Set(parameters), header.number, scope)]; }
      catch { return []; }
    }),
    ...inner.map(item => pred(natPredicate, v(item))),
  ];
  // The parameters' types are in scope, so List.cons.tail(xs) is read as a
  // List(ℕ) where length needs its element set.
  let resolved: Binder[] = [];
  try { resolved = resolveBinderTypes(groups.binders, kernel, { ...scope, line: header.number }, header.number); } catch { resolved = []; }
  const typedScope: SurfaceScope = { ...scope, binderTypes: new Map([...(scope.binderTypes ?? []), ...resolved.map(item => [item.name, item] as const)]),
    localFormulas: () => [...(scope.localFormulas?.() ?? []), ...typings] };
  const variables = new Set([...parameters, ...inner]);
  const proves = (goalText: string, conditions: readonly Condition[]): boolean => {
    try {
      const goal = parseFormula(goalText, kernel, variables, header.number, typedScope);
      // A nonempty list's tail is one shorter, which the trial may use.
      const tails = conditions.flatMap(item => {
        const nonempty = !item.holds && item.test?.ctor === "Grace.Core.Data.List.nil" ? item.test.value : undefined;
        const type = groups.binders.find(binder => binder.name === nonempty)?.type;
        return nonempty && type && lists.includes(nonempty)
          ? [measuredTyping(type, `Grace.Core.Data.List.cons.tail(${nonempty})`),
            `succ(length(Grace.Core.Data.List.cons.tail(${nonempty}))) = length(${nonempty})`] : [];
      });
      const facts = [...conditions.map(item => item.text), ...tails].map(item => parseFormula(item, kernel, variables, header.number, typedScope));
      const locals = new Map(facts.map((formula, index) => [`h${index + 1}`, { formula, proof: assume(formula) }]));
      const tactic = lists.length ? ["try omega", "try simp [length.cons]", "try omega"] : ["omega"];
      elaborateTacticTheorem(kernel, "", [], [], [], goal, tactic.map(text => ({ number: header.number, text, indent: 2 })), scope,
        { assumptions: [...typings, ...facts], locals, variables });
      return true;
    } catch { return false; }
  };
  const at = (call: { readonly args: string[] }, text: string): string =>
    measuredSubstitute(text, new Map(parameters.map((item, index) => [item, `(${call.args[index]})`])));
  // The natural parameters are the candidate measures, alone or in pairs.
  const naturals = groups.binders.filter(item => item.type === "Nat").map(item => item.name);
  const lists = groups.binders.filter(item => /^List\(/u.test(item.type) && !fixed.has(item.name)).map(item => item.name);
  const candidates: string[] = [...naturals, ...lists.map(item => `length(${item})`),
    ...(lists.length > 1 ? [lists.map(item => `length(${item})`).join(" + ")] : [])];
  if (resolveOptional("lexMeasure", scope, candidate => kernel.functions.has(candidate))) {
    for (const first of naturals) for (const second of naturals) if (first !== second) candidates.push(`(${first}, ${second})`);
  }
  for (const candidate of candidates) {
    const pair = /^\((\S+), (\S+)\)$/u.exec(candidate);
    const holds = calls.every(call => proves(pair
      ? `${at(call, pair[1]!)} < ${pair[1]} ∨ (${at(call, pair[1]!)} = ${pair[1]} ∧ ${at(call, pair[2]!)} < ${pair[2]})`
      : `${at(call, candidate)} < ${candidate}`, call.conditions));
    if (holds) return candidate;
  }
  throw new SurfaceError(header.number, `${name} calls itself, and no parameter${parameters.length > 1 ? " or pair of parameters" : ""} decreases at every call by omega; ` +
    "write its measure after the body, `measure μ by tactic`, or `measure μ` and a proof of one bullet per call");
}

export function elaborateWellFoundedSetDefinition(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string {
  const header = block[0]!;
  block = joinDefinitionClauseContinuations(block);
  const match = /^noncomputable\s+well-founded\s+def\s+(\S+)\s*\((.*)\)\s*:\s*(\S+)$/u.exec(header.text);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) {
    throw new SurfaceError(header.number,
      "expected `noncomputable well-founded def collapse (r A x : Set) : Set`");
  }
  const name = qualifyDeclaration(surfaceSymbol(match[1]!), scope);
  const binders = resolveBinderTypes(parseBinders(match[2]!, header.number), kernel, scope, header.number);
  if (surfaceType(match[3]!) !== "Set") {
    throw new SurfaceError(header.number, "a well-founded recursive definition must currently return Set");
  }
  const index = binders.at(-1);
  if (!index || index.type !== "Set") {
    throw new SurfaceError(header.number, "the final well-founded recursion argument must have type Set");
  }
  const parameters = binders.slice(0, -1).map(item => item.name);
  const over = block.find(line => line.text.startsWith("over "));
  const certified = block.find(line => line.text.startsWith("certified by "));
  const clauses = block.filter(line => line.text.startsWith("|"));
  const stray = block.slice(1).find(line =>
    !line.text.startsWith("over ") && !line.text.startsWith("certified by ") && !line.text.startsWith("|"));
  if (stray) throw new SurfaceError(stray.number, "expected an over, certified by, or history clause");
  if (!over) throw new SurfaceError(header.number, "a well-founded definition needs `over domain ordered by relation`");
  if (!certified) throw new SurfaceError(header.number, "a well-founded definition needs `certified by theorem`");
  if (clauses.length !== 1) throw new SurfaceError(header.number, "a well-founded definition needs exactly one history clause");
  const order = /^over\s+(.+?)\s+ordered\s+by\s+(.+)$/u.exec(over.text);
  if (!order) throw new SurfaceError(over.number, "expected `over domain ordered by relation`");
  const certificateName = /^certified\s+by\s+(\S+)$/u.exec(certified.text)?.[1];
  if (!certificateName) throw new SurfaceError(certified.number, "expected `certified by theorem`");
  const clause = /^\|\s*([\p{L}_][\p{L}\p{M}\p{N}_']*)\s+using\s+([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*(?:=>|⇒)\s*(.+)$/u.exec(clauses[0]!.text);
  if (!clause) throw new SurfaceError(clauses[0]!.number, "expected `| x using history => step`");
  const clauseIndex = clause[1]!;
  const history = clause[2]!;
  const variables = new Set(parameters);
  const domain = parseTerm(order[1]!, kernel, variables, over.number, scope);
  const relation = parseTerm(order[2]!, kernel, variables, over.number, scope);
  const predecessor = freshSurfaceVariable("predecessor", new Set([...parameters, index.name, clauseIndex, history]));
  const body = parseTerm(clause[3]!, kernel, new Set([...parameters, clauseIndex, history]), clauses[0]!.number, scope);
  const step = substituteTerm(body, clauseIndex, v(index.name));
  const precedes = pred("relates", relation, v(predecessor), v(index.name));

  // User certificates use the public wellFoundedOn predicate.  Convert that
  // theorem to the kernel schema's curried subset/nonempty presentation.
  let publicCertificate = resolveProof(kernel, certificateName, certified.number, scope);
  for (const parameter of parameters) publicCertificate = forallElim(publicCertificate, v(parameter));
  const expectedPublic = pred("wellFoundedOn", relation, domain);
  if (!formulaEquals(kernel.checkProof(publicCertificate), expectedPublic)) {
    throw new SurfaceError(certified.number,
      `certificate ${certificateName} must prove wellFoundedOn(${formatTerm(relation)}, ${formatTerm(domain)})`);
  }
  const forbidden = new Set([...parameters, index.name, predecessor, history, ...freeTermVariables(domain), ...freeTermVariables(relation)]);
  const subset = freshSurfaceVariable("subset", forbidden); forbidden.add(subset);
  const minimum = freshSurfaceVariable("minimum", forbidden); forbidden.add(minimum);
  const member = freshSurfaceVariable("member", forbidden);
  const domainSubset = forall(member, imp(pred("in", v(member), v(subset)), pred("in", v(member), domain)));
  const nonempty = not(eq(v(subset), app("empty")));
  const minimumBody = and(
    pred("in", v(minimum), v(subset)),
    forall(predecessor, imp(pred("relates", relation, v(predecessor), v(minimum)),
      not(pred("in", v(predecessor), v(subset))))),
  );
  const wellFoundedEquation = resolveProof(kernel, "wellFoundedOn", certified.number, scope);
  let unfolded = iffElimLeft(at(wellFoundedEquation, relation, domain));
  unfolded = impElim(unfolded, publicCertificate);
  const subsetEquation = resolveProof(kernel, "subset", certified.number, scope);
  const subsetProof = impElim(iffElimRight(at(subsetEquation, v(subset), domain)), assume(domainSubset));
  const oldExistential = impElim(forallElim(unfolded, v(subset)),
    andIntro(subsetProof, assume(nonempty)));
  const oldMinimumBody = and(
    pred("in", v(minimum), v(subset)),
    forall(predecessor, imp(pred("in", v(predecessor), v(subset)),
      not(pred("relates", relation, v(predecessor), v(minimum))))),
  );
  const oldMinimum = assume(oldMinimumBody);
  const relationAtPredecessor = pred("relates", relation, v(predecessor), v(minimum));
  const predecessorInSubset = pred("in", v(predecessor), v(subset));
  const noRelation = impElim(forallElim(andElimRight(oldMinimum), v(predecessor)),
    assume(predecessorInSubset));
  const predecessorOutside = impIntro(relationAtPredecessor, impIntro(predecessorInSubset,
    impElim(noRelation, assume(relationAtPredecessor))));
  const convertedMinimum = existsIntro(minimum, minimumBody, v(minimum), andIntro(
    andElimLeft(oldMinimum), forallIntro(predecessor, predecessorOutside),
  ));
  let schemaBody: Proof = forallIntro(subset, impIntro(domainSubset, impIntro(nonempty,
    existsElim(oldExistential, minimum, convertedMinimum),
  )));
  for (const parameter of [...parameters].reverse()) schemaBody = forallIntro(parameter, schemaBody);
  try {
    kernel.defineWellFoundedSetFunction({
      name, parameters, variable: index.name, predecessor, history, domain, precedes, step,
      wellFounded: schemaBody,
    });
  } catch (error) {
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  surfaceEnvironments.get(kernel)!.signatures.set(name, {
    kind: "function", parameters: binders, resultType: "Set",
  });
  return name;
}

export function elaborateMembershipRecursiveDefinition(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string {
  const header = block[0]!;
  block = joinDefinitionClauseContinuations(block);
  const match = /^noncomputable\s+foundation\s+def\s+(\S+)\s*\((.*)\)\s*:\s*(\S+)$/u.exec(header.text);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) {
    throw new SurfaceError(header.number,
      "expected `noncomputable foundation def rank (x : Set) : Set`");
  }
  const name = qualifyDeclaration(surfaceSymbol(match[1]!), scope);
  const binders = resolveBinderTypes(parseBinders(match[2]!, header.number), kernel, scope, header.number);
  if (surfaceType(match[3]!) !== "Set") {
    throw new SurfaceError(header.number, "a foundation-recursive definition must currently return Set");
  }
  const index = binders.at(-1);
  if (!index || index.type !== "Set") {
    throw new SurfaceError(header.number, "the final foundation-recursion argument must have type Set");
  }
  const parameters = binders.slice(0, -1).map(item => item.name);
  if (block.length !== 2) {
    throw new SurfaceError(header.number, "a foundation-recursive definition needs exactly one member-history clause");
  }
  const clause = /^\|\s*([\p{L}_][\p{L}\p{M}\p{N}_']*)\s+using\s+([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*(?:=>|⇒)\s*(.+)$/u.exec(block[1]!.text);
  if (!clause) {
    throw new SurfaceError(block[1]!.number, "expected `| x using history => step`");
  }
  const clauseIndex = clause[1]!;
  const history = clause[2]!;
  const predecessor = freshSurfaceVariable("member", new Set([...parameters, index.name, clauseIndex, history]));
  const body = parseTerm(clause[3]!, kernel, new Set([...parameters, clauseIndex, history]), block[1]!.number, scope);
  const step = substituteTerm(body, clauseIndex, v(index.name));
  try {
    kernel.defineMembershipRecursiveFunction({
      name, parameters, variable: index.name, predecessor, history, step,
    });
  } catch (error) {
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  return name;
}

export function elaborateTransfiniteDefinition(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string {
  const header = block[0]!;
  block = joinDefinitionClauseContinuations(block);
  const match = /^noncomputable\s+transfinite\s+def\s+(\S+)\s*\((.*)\)\s*:\s*(\S+)$/u.exec(header.text);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) {
    throw new SurfaceError(header.number, "expected `noncomputable transfinite def V (α : Ordinal) : Set`");
  }
  const name = qualifyDeclaration(surfaceSymbol(match[1]!), scope);
  const pendingScope = { ...scope, pendingFunction: name };
  const binders = resolveBinderTypes(parseBinders(match[2]!, header.number), kernel, pendingScope, header.number);
  if (surfaceType(match[3]!) !== "Set") throw new SurfaceError(header.number, "a transfinite definition must currently return Set");
  const index = binders.at(-1)!;
  const environment = surfaceEnvironments.get(kernel);
  if (!index.type.endsWith(".Ordinal") || !environment?.classes.has(index.type)) {
    throw new SurfaceError(header.number, "the final transfinite index must have the von Neumann Ordinal soft type");
  }
  const parameters = binders.slice(0, -1).map(item => item.name);
  const branches = block.slice(1);
  if (branches.length !== 3 || branches.some(line => !line.text.startsWith("|"))) {
    throw new SurfaceError(header.number, "a transfinite definition needs exactly 0, succ, and limit clauses");
  }
  const parsed = branches.map(line => {
    const equation = /^\|\s*(.*?)\s*(?:=>|⇒)\s*(.+)$/u.exec(line.text);
    if (!equation) throw new SurfaceError(line.number, "malformed transfinite clause");
    return { line, pattern: equation[1]!.trim(), body: equation[2]!.trim() };
  });
  const zeroClause = parsed.find(item => item.pattern === "0");
  const successorClause = parsed.find(item => /^succ\s+([\p{L}_][\p{L}\p{M}\p{N}_']*)$/u.test(item.pattern));
  const limitClause = parsed.find(item => /^limit\s+([\p{L}_][\p{L}\p{M}\p{N}_']*)$/u.test(item.pattern));
  if (!zeroClause || !successorClause || !limitClause || new Set([zeroClause, successorClause, limitClause]).size !== 3) {
    throw new SurfaceError(header.number, "expected one clause each for `0`, `succ β`, and `limit λ`");
  }
  const predecessor = /^succ\s+(.+)$/u.exec(successorClause.pattern)![1]!;
  const limitIndex = /^limit\s+(.+)$/u.exec(limitClause.pattern)![1]!;
  const history = freshSurfaceVariable("history", new Set([...parameters, index.name, predecessor, limitIndex]));
  const escape = (source: string): string => source.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const normalize = (source: string, recursiveBinder?: string): string => {
    let result = source.replaceAll("∅", "empty").replace(/𝒫\s*\(/gu, "powerset(");
    if (recursiveBinder) {
      result = result.replace(new RegExp(`${escape(match[1]!)}\\s+${escape(recursiveBinder)}(?![\\p{L}\\p{M}\\p{N}_])`, "u"), `${match[1]}(${recursiveBinder})`);
    }
    return result;
  };
  const zero = parseTerm(normalize(zeroClause.body), kernel, new Set(parameters), zeroClause.line.number, pendingScope);
  const successor = parseTerm(normalize(successorClause.body, predecessor), kernel,
    new Set([...parameters, predecessor]), successorClause.line.number, pendingScope);
  let limit: Term;
  const comprehension = new RegExp(`^⋃\\s*\\{\\s*${escape(match[1]!)}\\s+([\\p{L}_][\\p{L}\\p{M}\\p{N}_]*)\\s*\\|\\s*\\1\\s*<\\s*${escape(limitIndex)}\\s*\\}$`, "u")
    .exec(limitClause.body);
  if (comprehension) {
    const union = resolveExisting("union", pendingScope, candidate => kernel.functions.get(candidate) === 1,
      limitClause.line.number, "union function");
    const range = resolveExisting("Relation.range", pendingScope, candidate => kernel.functions.get(candidate) === 1,
      limitClause.line.number, "relation range function");
    limit = app(union, app(range, v(history)));
  } else {
    limit = parseTerm(normalize(limitClause.body), kernel, new Set([...parameters, limitIndex, history]),
      limitClause.line.number, pendingScope);
  }
  // Clause binders are surface-local names. The kernel represents the current
  // limit ordinal with the definition header's index variable, just as the
  // generated limit equation does. Translate before applying kernel scope
  // guards so a clause may refer directly to its `limit lambda` binder.
  limit = substituteTerm(limit, limitIndex, v(index.name));
  try {
    const successorIndex = resolveExisting("next", pendingScope, candidate => kernel.functions.get(candidate) === 1,
      header.number, "ordinal successor function");
    const limitPredicate = resolveExisting("Limit", pendingScope, candidate => kernel.predicates.get(candidate) === 1,
      header.number, "ordinal limit predicate");
    const ordinalCondition = pred(index.type, v(index.name));
    const limitCondition = pred(limitPredicate, v(index.name));
    kernel.defineTransfiniteFunction({
      name, parameters, ordinal: index.name, predecessor, history,
      successorIndex, ordinalCondition, limitCondition, zero, successor, limit,
    });
  } catch (error) {
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  return name;
}

export function elaborateTacticDeclaration(
  block: readonly SourceLine[], scope: SurfaceScope, environment: SurfaceEnvironment,
): void {
  const line = block[0]!;
  if (block.length !== 1) throw new SurfaceError(block[1]!.number, "tactic declarations must fit on one line");
  const match = /^tactic\s+([^\s(]+)(?:\(([^)]*)\))?\s*:=\s*(.+)$/u.exec(line.text);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) {
    throw new SurfaceError(line.number, "expected `tactic finish := assumption` or `tactic solve(rule) := settle with $rule`");
  }
  const parameters = match[2]?.trim() ? match[2]!.split(",").map(item => item.trim()) : [];
  if (parameters.some(item => !SIMPLE_IDENTIFIER.test(item)) || new Set(parameters).size !== parameters.length) {
    throw new SurfaceError(line.number, "tactic parameters must be distinct identifiers");
  }
  const name = qualifyDeclaration(match[1]!, scope);
  if (environment.tactics.some(item => item.name === name)) throw new SurfaceError(line.number, `tactic ${name} is already declared`);
  environment.tactics.push({ name, parameters, body: match[3]!, line: line.number, module: scope.moduleName });
}
