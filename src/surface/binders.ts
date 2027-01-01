// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { requiresName } from "./declaration-syntax.ts";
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
import { CLASS_PARAMETER_PREFIX, instantiatePattern } from "./types.ts";
import type { ResultGuard, SurfaceClassExpression, SurfaceDatatypeRecord, SurfaceEnvironment, SurfaceNotationRecord, SurfaceScope } from "./types.ts";
import { notationResultTypes, surfaceEnvironments } from "./state.ts";
import { SIMPLE_IDENTIFIER, surfaceSymbol, surfaceType } from "./syntax.ts";
import type { Binder, SourceLine } from "./syntax.ts";
import { definitionHeadSymbol, projectionOf, receiverParameters, visibleStructures } from "./structures.ts";
import { registeredConsequences, registrationTables, setInCarriers } from "./registrations.ts";
import { formatMixfixPattern, mixfixTargetArguments, parseMixfixPattern, type MixfixPattern, type MixfixToken } from "../mixfix-pattern.ts";
import { shortName } from "./theorems.ts";
import { formulaMentionsSymbol } from "./tactic-engine.ts";
import { notationOperandTypes, resolveOptional, scopeVisibility, scopeVisibilityKey, visibleInfixNotationGroups, visibleInfixNotations, visibleInstanceNames } from "./resolution.ts";
import { findTopLevel } from "./formula-parser.ts";
import { naturallyPlaced, requiredTypedNumeral, termHasType, termTypeNames, typedNumeral } from "./sorts.ts";
import type { HypothesisOperation } from "./sorts.ts";
import { annotationLabel, closedInstanceFacts, hypothesisCodomains, hypothesisOperations, visibleHypothesisCarrierNotations, visibleHypothesisFunctionNotations } from "./hypothesis-notation.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

export function parseBinders(text: string, line: number, implicit = false): Binder[] {
  const result: Binder[] = [];
  for (const group of splitTopLevel(text, ",")) {
    // `(a b ∈ O)` binds set variables guarded by membership in O; the bound
    // is kept as text until the binder's variables are known.
    const bounded = /^\s*([^:]+?)\s+(?:∈|in)\s+(.+?)\s*$/u.exec(group);
    // `(S ⊆ ℝ)` binds a set variable guarded by inclusion in ℝ.
    const included = bounded ? null : /^\s*([^:]+?)\s+⊆\s+(.+?)\s*$/u.exec(group);
    const match = bounded || included ? null : /^\s*(.+?)\s*:\s*(.+?)\s*$/u.exec(group);
    if (!match && !bounded && !included) throw new SurfaceError(line, "expected binders such as `(x y : Nat)`, `(a ∈ O)`, `(S ⊆ A)`, or `(x : Set, n : Nat)`");
    const names = (bounded ?? included ?? match)![1]!.trim().split(/\s+/);
    if (names.some(name => !SIMPLE_IDENTIFIER.test(name))) throw new SurfaceError(line, "malformed binder name");
    const type = bounded ? `∈ ${bounded[2]!.trim()}` : included ? `⊆ ${included[2]!.trim()}` : surfaceType(match![2]!.trim());
    result.push(...names.map(name => ({ name, type, implicit })));
  }
  if (result.length === 0 || new Set(result.map(item => item.name)).size !== result.length) {
    throw new SurfaceError(line, "binders must be nonempty and distinct");
  }
  return result;
}

/** Parse a declaration prefix such as `{A : Set} (xs : List(A))`. */
export function parseBinderGroups(text: string, line: number): { readonly binders: Binder[]; readonly rest: string } {
  const binders: Binder[] = [];
  let offset = 0;
  while (offset < text.length) {
    while (/\s/.test(text[offset] ?? "")) offset += 1;
    const open = text[offset];
    if (open !== "(" && open !== "{") break;
    const close = open === "(" ? ")" : "}";
    let depth = 0;
    let end = -1;
    for (let index = offset; index < text.length; index += 1) {
      if (text[index] === open) depth += 1;
      else if (text[index] === close) depth -= 1;
      if (depth === 0) { end = index; break; }
    }
    if (end < 0) throw new SurfaceError(line, `unclosed ${open} binder group`);
    binders.push(...parseBinders(text.slice(offset + 1, end), line, open === "{"));
    offset = end + 1;
  }
  if (new Set(binders.map(item => item.name)).size !== binders.length) {
    throw new SurfaceError(line, "binders must be distinct");
  }
  return { binders, rest: text.slice(offset).trim() };
}

export function scopedBinders(scope: SurfaceScope, binders: readonly Binder[]): SurfaceScope {
  return { ...scope, binderTypes: new Map(binders.map(item => [item.name, item])) };
}

/**
 * The names a declaration's own leading binder groups bind, read leniently:
 * the scan stops at the first group that is not a binder group, such as
 * the bound variable `(x ∈ A)` of a defunique or defgraph.
 */
export function leadingBinderNames(text: string, line: number): string[] {
  const names: string[] = [];
  let offset = 0;
  for (;;) {
    while (/\s/.test(text[offset] ?? "")) offset += 1;
    const open = text[offset];
    if (open !== "(" && open !== "{") break;
    const close = open === "(" ? ")" : "}";
    let depth = 0;
    let end = -1;
    for (let index = offset; index < text.length; index += 1) {
      if (text[index] === open) depth += 1;
      else if (text[index] === close) { depth -= 1; if (depth === 0) { end = index; break; } }
    }
    if (end < 0) break;
    const group = text.slice(offset + 1, end);
    if (findTopLevel(group, "∈") >= 0 || findTopLevel(group, " in ") >= 0) break;
    try { names.push(...parseBinders(group, line, open === "{").map(item => item.name)); } catch { break; }
    offset = end + 1;
  }
  return names;
}

/** A section variable that a declaration's own binders restate, if any. */
export function restatedSectionVariable(tail: string, variableGroups: readonly string[], line: number): string | undefined {
  if (!variableGroups.length || !tail) return undefined;
  const bound = new Set(parseBinderGroups(variableGroups.join(" "), line).binders.map(item => item.name));
  return leadingBinderNames(tail, line).find(name => bound.has(name));
}

/**
 * The block of a definition declared inside a theorem section, rewritten
 * so that the section variables are its leading parameters and, for a form
 * with proof obligations, the section hypotheses are its premises.
 */
export function sectionDefinitionBlock(
  block: readonly SourceLine[], keyword: string, name: string, tail: string,
  variableGroups: readonly string[], hypotheses: readonly SourceLine[],
): readonly SourceLine[] {
  const header = block[0]!;
  const restated = restatedSectionVariable(tail, variableGroups, header.number);
  if (restated) {
    throw new SurfaceError(header.number, `the section already binds ${restated}; a definition in a section takes ` +
      "the section variables as its leading parameters and does not restate them");
  }
  const variables = parseBinderGroups(variableGroups.join(" "), header.number).binders;
  const names = variables.map(item => item.name);
  const groups = variableGroups.join(" ");
  const headed = (text: string): SourceLine => ({ ...header, text });
  if (keyword === "class" || keyword === "structure") {
    // These forms take one parenthesized binder list.
    if (!names.length) return block;
    const own = /^\(([^)]*)\)\s*(.*)$/u.exec(tail);
    const inherited = variables.map(item => `${item.name} : ${item.type}`).join(", ");
    const merged = own ? `(${inherited}, ${own[1]!.trim()}) ${own[2]!}` : `(${inherited}) ${tail}`;
    return [headed(`${keyword} ${name} ${merged}`.trimEnd()), ...block.slice(1)];
  }
  if (keyword === "def" || keyword === "define" || keyword === "predicate") {
    if (!names.length) return block;
    // The clauses of an equation-style definition pattern the section
    // variables first, as fixed parameters.
    const prefix = names.join(", ");
    const proofMarker = block.findIndex(line => line.text === "proof");
    return [headed(`${keyword} ${name} ${groups} ${tail}`.trimEnd()), ...block.slice(1).map((line, index) => {
      if (proofMarker >= 0 && index + 1 >= proofMarker) return line;
      // A clause whose body continues on the next line ends at the arrow.
      const clause = /^\|\s*(.*?)\s*(=>|⇒)\s*(.*)$/u.exec(line.text);
      if (!clause) return line;
      const patterns = clause[1] ? `${prefix}, ${clause[1]}` : prefix;
      return { ...line, text: `| ${patterns} ${clause[2]} ${clause[3]}`.trimEnd() };
    })];
  }
  if (keyword === "defgraph" && names.length && /^\(\S+\s*:\s*(?:Nat|Real)\)\s*:\s*(?:Nat|Real)\s*:=/u.test(tail)) {
    throw new SurfaceError(header.number, "the short defgraph form takes no parameters; in a section write the " +
      "bounded form, `defgraph f (n ∈ ℕ) : ℝ := expression` with a closure proof, which takes the section variables");
  }
  // defgraph, defunique, and defchoose: the section hypotheses precede the
  // declaration's own requires clauses, and names must stay distinct.
  const used = new Set([...names, ...leadingBinderNames(tail, header.number)]);
  for (const item of [...hypotheses, ...block.slice(1).filter(item => item.text.startsWith("requires "))]) {
    const premise = requiresName(item.text);
    if (premise && used.has(premise)) {
      throw new SurfaceError(item.number, `duplicate section/definition binder or hypothesis ${premise}`);
    }
    if (premise) used.add(premise);
  }
  const headerEnd = block.findIndex((item, index) => index > 0 && (item.text.startsWith("requires ") || item.text === "proof"));
  const headerLines = headerEnd < 0 ? block : block.slice(0, headerEnd);
  const rest = headerEnd < 0 ? [] : block.slice(headerEnd);
  return [headed(`${keyword} ${name} ${[groups, tail].filter(Boolean).join(" ")}`), ...headerLines.slice(1), ...hypotheses, ...rest];
}

/**
 * A definition's result annotation, read as a binder's soft type is: the
 * kernel sorts, a predicate with its carrier arguments, `List(A)`, or a
 * guard form, `: R` under a hypothesis giving R a carrier, `: polynomialRing(R, I)`,
 * or a mixfix type `: A → B`, whose typing is a formula over the value.
 */
export function resolvedResultType(
  source: string, kernel: Kernel, scope: SurfaceScope, line: number, binders: readonly Binder[],
): { readonly type: string; readonly arguments: readonly Term[]; readonly guard?: ResultGuard } {
  if (source === "Set" || source === "Nat") return { type: source, arguments: [] };
  const variables = new Set(binders.map(item => item.name));
  const value = freshSurfaceVariable("result", variables);
  const guardScope: SurfaceScope = {
    ...scope, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...binderAssumptions(binders)],
  };
  const guard = mixfixBinderGuard({ name: value, type: source }, kernel, variables, line, guardScope) ??
    carrierBinderGuard({ name: value, type: source }, kernel, variables, line, guardScope);
  if (guard) return { type: "Set", arguments: [], guard: { variable: value, formula: guard } };
  const application = /^([^\s(]+)(?:\((.*)\))?$/.exec(source);
  if (!application) throw new SurfaceError(line, `malformed result type ${source}`);
  const arguments_ = application[2]?.trim()
    ? splitTopLevel(application[2]!, ",").map(item => parseTerm(item, kernel, variables, line, scope)) : [];
  for (const argument of arguments_) {
    try { kernel.checkProof(refl(argument)); }
    catch (error) { throw new SurfaceError(line, `invalid result-type carrier in ${source}: ${error instanceof Error ? error.message : String(error)}`); }
  }
  const type = resolveOptional(application[1]!, scope, candidate => kernel.predicates.get(candidate) === arguments_.length + 1);
  if (!type) {
    const structure = SIMPLE_IDENTIFIER.test(source) && variables.has(source)
      ? `; a result \`: ${source}\` needs a hypothesis in scope giving ${source} a carrier, such as Group(${source})` : "";
    throw new SurfaceError(line, `unknown definition result type ${source}; a result is annotated as a binder is, ` +
      `Set, Nat, a predicate such as Real or List(A), or a carrier${structure}`);
  }
  return { type, arguments: arguments_ };
}

export function resolveBinderTypes(
  binders: readonly Binder[], kernel: Kernel, scope: SurfaceScope, line: number,
  extra: readonly string[] = [], outer: ReadonlySet<string> = new Set(), deferred?: Set<string>,
): Binder[] {
  const variables = new Set([...outer, ...binders.map(item => item.name)]);
  // The guards of earlier binders are in scope for later ones, so that
  // `(a b ∈ O) (f : a ⟶ b)` reads the arrow in the category whose objects
  // are O.
  const earlierGuards: Formula[] = [];
  const guardScope: SurfaceScope = { ...scope, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...earlierGuards] };
  return binders.map(binder => {
    if (["Set", "Nat", "Class", ...extra].includes(binder.type)) return binder;
    if (binder.type.startsWith("∈ ")) {
      const guard = pred("in", v(binder.name),
        structureCarrier(kernel, guardScope, parseTerm(binder.type.slice(2), kernel, variables, line, guardScope)));
      earlierGuards.push(guard);
      return { ...binder, type: "Set", guard };
    }
    if (binder.type.startsWith("⊆ ")) {
      const subset = resolveOptional("Subset", scope, candidate => kernel.predicates.get(candidate) === 2);
      if (!subset) throw new SurfaceError(line, `a binder (${binder.name} ⊆ …) needs Subset in scope`);
      const guard = pred(subset, v(binder.name),
        structureCarrier(kernel, guardScope, parseTerm(binder.type.slice(2), kernel, variables, line, guardScope)));
      earlierGuards.push(guard);
      return { ...binder, type: "Set", guard };
    }
    const guard = mixfixBinderGuard(binder, kernel, variables, line, guardScope) ??
      carrierBinderGuard(binder, kernel, variables, line, guardScope);
    if (guard) { earlierGuards.push(guard); return { ...binder, type: "Set", guard }; }
    const application = /^([^\s(]+)(?:\((.*)\))?$/.exec(binder.type);
    if (!application) throw new SurfaceError(line, `malformed soft type ${binder.type}`);
    const arguments_ = application[2]?.trim()
      ? splitTopLevel(application[2]!, ",").map(item => parseTerm(item, kernel, variables, line, scope)) : [];
    for (const argument of arguments_) {
      try { kernel.checkProof(refl(argument)); }
      catch (error) { throw new SurfaceError(line, `invalid input-type carrier in ${binder.type}: ${error instanceof Error ? error.message : String(error)}`); }
    }
    const type = resolveOptional(application[1]!, scope, candidate => kernel.predicates.get(candidate) === arguments_.length + 1);
    if (!type) {
      // A binder typed by a variable of the same header, (g : G), or by a
      // term over one, (p : polynomialRing(R, 1)), waits for the requires
      // clauses that may supply the carrier, Group(G) or CommRing(R).
      const overHeader = SIMPLE_IDENTIFIER.test(binder.type) ? variables.has(binder.type)
        : arguments_.some(argument => [...freeTermVariables(argument)].some(name => variables.has(name)));
      if (deferred && overHeader) {
        deferred.add(binder.name);
        return { ...binder, type: "Set" };
      }
      const structure = SIMPLE_IDENTIFIER.test(binder.type) && variables.has(binder.type)
        ? `; a binder (${binder.name} : ${binder.type}) needs a hypothesis giving ${binder.type} a carrier, such as Group(${binder.type}), ` +
          "in a section hypothesis or a requires clause of this theorem"
        : "";
      throw new SurfaceError(line, `unknown soft type ${binder.type}${structure}`);
    }
    // A soft type is a guard of later binders too: (R : CommRing) places
    // polynomialRing(R, 1) for (p : polynomialRing(R, 1)).
    earlierGuards.push(pred(type, ...arguments_, v(binder.name)));
    return { ...binder, type, typeArguments: arguments_ };
  });
}

/** A binder that generates a guard requirement: a soft type, or a mixfix guard such as `(f : A → B)`. */
export function isGuardBinder(item: Binder): boolean {
  return item.guard !== undefined || (item.type !== "Set" && item.type !== "Class");
}

export function binderAssumptions(binders: readonly Binder[]): Formula[] {
  return binders.flatMap(item => item.guard ? [item.guard]
    : item.type !== "Set" && item.type !== "Class" ? [pred(item.type, ...(item.typeArguments ?? []), v(item.name))] : []);
}

/**
 * A binder whose type is written with a mixfix notation that starts with the
 * colon: `(f : A → B)` is the set variable `f` with the guard
 * FunctionBetween(f, A, B), exactly as `(n : Nat)` guards `n` with Nat(n).
 */
export function mixfixBinderGuard(
  binder: Binder, kernel: Kernel, variables: ReadonlySet<string>, line: number, scope: SurfaceScope,
): Formula | undefined {
  const groups = visibleInfixNotationGroups(kernel, scope, line, "predicate", "mixfix");
  for (const candidates of groups.values()) {
    const pattern = parseMixfixPattern(candidates[0]!.token);
    if (typeof pattern === "string" || pattern.runs[0]?.length !== 1 || pattern.runs[0][0]!.text !== ":") continue;
    // The binder's name stands in the first placeholder; the rest of the
    // pattern is matched against the written type.
    const rest: MixfixPattern = { arity: pattern.arity - 1, runs: pattern.runs.slice(1) };
    const pieces = matchMixfixPattern(binder.type, rest);
    if (!pieces) continue;
    let operands: Term[];
    try {
      operands = [v(binder.name), ...pieces.map(piece => parseTerm(piece, kernel, variables, line, scope))];
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      continue;
    }
    return mixfixApplication(kernel, scope, candidates, operands, line);
  }
  return undefined;
}

/**
 * A binder typed by a structure variable: `(a b : G)` under a hypothesis
 * `Group(G)` is the set variables `a` and `b` guarded by membership in
 * `carrier(G)`, the carrier the hypothesis notation of `Group` names, as
 * `(h : H)` under `Subgroup(H, G)` is membership in `H`. The structure must
 * be a variable in scope, and the carrier a term of that variable alone.
 */
export function carrierBinderGuard(
  binder: Binder, kernel: Kernel, variables: ReadonlySet<string>, line: number, scope: SurfaceScope,
): Formula | undefined {
  let structure: Term;
  if (SIMPLE_IDENTIFIER.test(binder.type)) {
    if (!variables.has(binder.type)) return undefined;
    structure = v(binder.type);
  } else {
    // A binder typed by a structure value, `(p : polynomialRing(R, I))`,
    // whose structure an instance supplies under the facts in scope.
    if (!/^[\p{L}_][\p{L}\p{M}\p{N}_.']*\(.*\)$/u.test(binder.type)) return undefined;
    let term: Term;
    try { term = parseTerm(binder.type, kernel, variables, line, scope); }
    catch (error) {
      if (!(error instanceof SurfaceError) || error.code === "ambiguous-literal") throw error;
      return undefined;
    }
    if (!structureValueOf(kernel, scope, term)) return undefined;
    structure = term;
  }
  const carriers = hypothesisCarriersOfTerm(kernel, scope, structure, line);
  if (carriers.length === 0) return undefined;
  if (carriers.length > 1) {
    throw new SurfaceError(line, `ambiguous binder (${binder.name} : ${binder.type}); hypotheses in scope give ${binder.type} the carriers ${carriers.map(item => formatTerm(item)).join(" and ")}; write (${binder.name} ∈ ${formatTerm(carriers[0]!)})`);
  }
  return pred("in", v(binder.name), carriers[0]!);
}

/** The carriers the hypotheses in scope give a structure variable, through the templates of the carrier notations. */
export function hypothesisCarriersOf(kernel: Kernel, scope: SurfaceScope, name: string, line: number): Term[] {
  return hypothesisCarriersOfTerm(kernel, scope, v(name), line);
}

/**
 * The carriers the hypotheses in scope give a structure, a variable or a
 * term built by a structure's constructor whose structure an instance
 * supplies, through the templates of the carrier notations.
 */
/**
 * `(1 : G)` and `(0 : G)` for a structure variable G whose carrier a
 * hypothesis in scope supplies: the projections G.one and G.zero of that
 * structure, when it declares the field. Undefined otherwise.
 */
export function structureConstant(
  kernel: Kernel, scope: SurfaceScope, term: Term, label: string, variables: ReadonlySet<string>, line: number,
): Term | undefined {
  const value = naturalValue(term);
  if (value === undefined || value > 1n || !SIMPLE_IDENTIFIER.test(label) || !variables.has(label)) return undefined;
  const carriers = hypothesisCarriersOfTerm(kernel, scope, v(label), line);
  if (carriers.length !== 1) return undefined;
  const carrier = carriers[0]!;
  if (carrier.tag !== "app" || carrier.args.length !== 1 || !termEquals(carrier.args[0]!, v(label))) return undefined;
  const member = structureMember(carrier.fn);
  if (member?.role !== "projection") return undefined;
  const field = structureFieldSymbol(member.structure, value === 1n ? "one" : "zero");
  return field ? app(field, v(label)) : undefined;
}

/**
 * The structure variable a hypothesis notation's carrier template names it
 * by: the template is the variable itself, `H` under `Subgroup(H, G)`, or a
 * structure projection of it, `G.carrier` under `Group(G)`. Only such a
 * variable is read as its carrier where a set of elements is meant. A
 * template that is any other operation on the variable, `hyperreals(U)`
 * under `Nonprincipal(ℕ, U)`, places operands but leaves `x ∈ U` as
 * written, since the members of `U` itself may be what is meant.
 */
export function carrierTemplateVariable(kernel: Kernel, template: Term): string | undefined {
  if (template.tag === "var") return template.name;
  if (template.tag === "app" && template.args.length === 1 && template.args[0]!.tag === "var" &&
    projectionOf(kernel, template.fn)) return template.args[0]!.name;
  return undefined;
}

export function hypothesisCarriersOfTerm(kernel: Kernel, scope: SurfaceScope, structure: Term, line: number): Term[] {
  const notations = visibleHypothesisCarrierNotations(kernel, scope, line);
  if (!notations.length) return [];
  const local = expandedLocalFormulas(kernel, scope);
  const facts = structure.tag === "var" ? local : [...local, ...structureFactsOfTerm(kernel, scope, structure, local)];
  const carriers: Term[] = [];
  for (const notation of notations) {
    const pattern = notation.hypothesis!;
    for (const fact of facts) {
      if (fact.tag !== "pred" || fact.pred !== pattern.predicate || fact.args.length !== pattern.arity) continue;
      for (const template of pattern.carriers) {
        const variable = carrierTemplateVariable(kernel, template);
        if (variable === undefined) continue;
        const argument = fact.args[pattern.names.indexOf(variable)];
        if (!argument || !termEquals(argument, structure)) continue;
        const carrier = instantiatePattern(template, pattern, fact);
        if (!carriers.some(item => termEquals(item, carrier))) carriers.push(carrier);
      }
    }
  }
  return carriers;
}

/** The structure whose constructor builds this term, directly or through a definition whose body is the constructor applied. */
export function structureValueOf(kernel: Kernel, scope: SurfaceScope, term: Term): SurfaceDatatypeRecord | undefined {
  if (term.tag !== "app" || term.args.length === 0) return undefined;
  const head = definitionHeadSymbol(kernel, term.fn) ?? term.fn;
  return visibleStructures(kernel, scope).find(item => item.structure!.constructor === head);
}

export const instanceStructureCache = new WeakMap<Kernel, Map<string, boolean>>();

/**
 * Whether a term is a projection of a structure, `Algebra.ring(A)`, that is
 * not itself the carrier a hypothesis notation names, `Ring.carrier(R)`: a
 * term the instances may place a structure on without its constructor in
 * sight.
 */
export function structureProjectionTerm(kernel: Kernel, scope: SurfaceScope, term: Term): boolean {
  if (term.tag !== "app" || term.args.length !== 1 || !projectionOf(kernel, term.fn)) return false;
  return !visibleHypothesisCarrierNotations(kernel, scope, scope.line ?? 0).some(notation =>
    notation.hypothesis!.carriers.some(template => template.tag === "app" && template.fn === term.fn));
}

/**
 * The structure facts in scope about a term that is not a variable: the
 * local facts naming it first, the closed facts the instances assert for a
 * declared constant, `CommRing(complexRing)`, and the facts the instances
 * derive for a structure value or a projection, `CommRing(Algebra.ring(A))`
 * by `Algebra.comm_ring` under `Algebra(A)`.
 */
export function structureFactsOfTerm(kernel: Kernel, scope: SurfaceScope, term: Term, local: readonly Formula[]): Formula[] {
  if (term.tag !== "app") return [];
  const about = (fact: Formula): boolean => fact.tag === "pred" && fact.args.length > 0 && termEquals(fact.args[0]!, term);
  if (term.args.length === 0) return closedInstanceFacts(kernel, scope).filter(about);
  return instanceStructureFacts(kernel, scope, term, local);
}

/**
 * The structure facts the instances derive for a term built by a
 * structure's constructor, or by a definition whose body is one:
 * `CommRing(polynomialRing(R, I))` by `polynomialRing.comm_ring` under
 * `CommRing(R)`; and for a projection of a structure, `CommRing(Algebra.ring(A))`
 * by `Algebra.comm_ring` under `Algebra(A)`. The predicates tried are those
 * of the hypothesis notations in scope that take the structure first (any
 * visible structure, for a projection), the search is the bounded instance
 * search of `with *` under the facts given, and its outcomes are remembered
 * per kernel.
 */
export function instanceStructureFacts(kernel: Kernel, scope: SurfaceScope, term: Term, assumptions: readonly Formula[]): Formula[] {
  const record = structureValueOf(kernel, scope, term);
  if (!record && !structureProjectionTerm(kernel, scope, term)) return [];
  const structures = record ? [record] : visibleStructures(kernel, scope);
  const line = scope.line ?? 0;
  const predicates = new Set<string>();
  for (const notation of [...visibleHypothesisCarrierNotations(kernel, scope, line),
      ...[...visibleInfixNotationGroups(kernel, scope, line, "function", "function").values()].flat()]) {
    const predicate = notation.hypothesis!.predicate;
    if (notation.hypothesis!.arity !== 1 || predicates.has(predicate)) continue;
    if (structures.some(item => predicate === item.structure!.predicate || predicate === item.predicate ||
        receiverParameters(kernel, predicate).get(0) === item.structure!.predicate)) predicates.add(predicate);
  }
  if (!predicates.size) return [];
  const context = assumptions.map(formulaCanonical).sort().join("\u0000");
  let cache = instanceStructureCache.get(kernel);
  if (!cache) { cache = new Map(); instanceStructureCache.set(kernel, cache); }
  const result: Formula[] = [];
  let prover: InstanceProver | undefined;
  for (const predicate of predicates) {
    const key = `${predicate}\u0000${termCanonical(term)}\u0000${scopeVisibilityKey(scope)}\u0000${context}`;
    let known = cache.get(key);
    if (known === undefined) {
      prover ??= prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope), assumptions, [], {}, scopeVisibility(kernel, scope));
      try { known = prover.prove(term, predicate) !== undefined; }
      catch (error) {
        if (!(error instanceof InstanceResolutionError || error instanceof InstanceResolutionLimitError)) throw error;
        known = false;
      }
      if (cache.size > 4096) cache.clear();
      cache.set(key, known);
    }
    if (known) result.push(pred(predicate, term));
  }
  return result;
}

/**
 * The structure facts the instances supply for the compound terms the facts
 * and operands place elements in: from `p ∈ Ring.carrier(polynomialRing(R, I))`
 * comes `CommRing(polynomialRing(R, I))` under `CommRing(R)`, so that the
 * elements of a constructed structure carry its notation without a
 * hypothesis naming the instance.
 */
export function derivedStructureFacts(
  kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], operands: readonly Term[] = [],
  extra: readonly Formula[] = [],
): Formula[] {
  const candidates: Term[] = [];
  const consider = (term: Term): void => {
    if (term.tag !== "app" || term.args.length === 0 || candidates.some(item => termEquals(item, term))) return;
    if (structureValueOf(kernel, scope, term)) candidates.push(term);
  };
  // A projection applied to a structure value, Ring.carrier(polynomialRing(R, I)),
  // wherever it stands in the facts given.
  const visitTerm = (term: Term): void => {
    if (term.tag !== "app") return;
    if (term.args.length === 1 && projectionOf(kernel, term.fn)) consider(term.args[0]!);
    term.args.forEach(visitTerm);
  };
  const visitFormula = (formula: Formula): void => {
    switch (formula.tag) {
      case "bottom": return;
      case "eq": visitTerm(formula.left); visitTerm(formula.right); return;
      case "pred": formula.args.forEach(visitTerm); return;
      case "imp": case "and": case "or": case "iff": visitFormula(formula.left); visitFormula(formula.right); return;
      case "forall": case "exists": visitFormula(formula.body); return;
    }
  };
  facts.forEach(visitFormula);
  extra.forEach(visitFormula);
  operands.forEach(consider);
  return candidates.flatMap(term => instanceStructureFacts(kernel, scope, term, facts));
}

export const completedCarrierCache = new WeakMap<Kernel, Map<string, Term | undefined>>();

/**
 * The carrier the certified typing rules place a term in when the local
 * facts do not: `Ring.carrier(polynomialRing(R, I))` for `X(R, I, j)` by
 * the instance `X.mem`. The completion is the bounded instance search of
 * `with *` with the carrier as its hole, remembered per kernel.
 */
export function completedCarrier(kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], term: Term): Term | undefined {
  if (term.tag !== "app" || term.args.length === 0) return undefined;
  const context = facts.map(formulaCanonical).sort().join("\u0000");
  const key = `${termCanonical(term)}\u0000${scopeVisibilityKey(scope)}\u0000${context}`;
  let cache = completedCarrierCache.get(kernel);
  if (!cache) { cache = new Map(); completedCarrierCache.set(kernel, cache); }
  if (cache.has(key)) return cache.get(key);
  let carrier: Term | undefined;
  try {
    carrier = prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope), facts, [], {}, scopeVisibility(kernel, scope))
      .complete("in", [term, undefined])?.arguments[1];
  } catch (error) {
    if (!(error instanceof InstanceResolutionError || error instanceof InstanceResolutionLimitError)) throw error;
  }
  if (cache.size > 4096) cache.clear();
  cache.set(key, carrier);
  return carrier;
}

/** The conclusion of a closed theorem statement: the formula under its quantifier prefix and antecedents. */
export function statementConclusion(statement: Formula): Formula {
  let formula = statement;
  while (formula.tag === "forall") formula = formula.body;
  while (formula.tag === "imp" && formula.right.tag !== "bottom") formula = formula.right;
  return formula;
}

/**
 * A structure variable read as its carrier where a set of elements is
 * meant: `x ∈ G`, `S ⊆ G`, `∀ x ∈ G`, `cardinality(G)`, and `Finite(G)`
 * under a hypothesis `Group(G)` are read at `G.carrier`, the carrier the
 * hypothesis notation names, and print back as written. A variable given
 * no carrier, or two, is left as it is.
 */
export function structureCarrier(kernel: Kernel, scope: SurfaceScope, term: Term): Term {
  if (!structureCandidate(kernel, scope, term)) return term;
  const carriers = hypothesisCarriersOfTerm(kernel, scope, term, scope.line ?? 0);
  return carriers.length === 1 ? carriers[0]! : term;
}

/**
 * Whether a term may stand for a structure where a set of elements is
 * meant: a variable, a declared constant such as `complexRing`, a term built
 * by a structure's constructor, or a projection such as `Algebra.ring(A)`.
 * Which of these are structures is for the facts in scope to say.
 */
export function structureCandidate(kernel: Kernel, scope: SurfaceScope, term: Term): boolean {
  if (term.tag === "var") return true;
  if (term.tag !== "app") return false;
  // A constant counts only when some fact in scope is about it, so that
  // `x ∈ ℝ` costs no search.
  if (term.args.length === 0) {
    const about = (fact: Formula): boolean => fact.tag === "pred" && fact.args.length > 0 &&
      fact.args[0]!.tag === "app" && fact.args[0]!.fn === term.fn;
    return (scope.localFormulas?.() ?? []).some(fact => formulaMentionsSymbol(fact, term.fn)) ||
      closedInstanceFacts(kernel, scope).some(about);
  }
  return structureValueOf(kernel, scope, term) !== undefined || structureProjectionTerm(kernel, scope, term);
}

/** The functions and predicates whose argument is a set of elements, so that a structure variable there is its carrier. */
export const CARRIER_ARGUMENT_SYMBOLS = new Set([...CARRIER_ARGUMENT_FUNCTIONS, "Finite"]);

/**
 * The predicate a mixfix form denotes: for the plain declaration, the target
 * applied to the written placeholders; for declarations supplied by a
 * hypothesis, the target of the selected shape applied to the arguments read
 * off that hypothesis at their declared positions and to the placeholders.
 */
export function mixfixApplication(
  kernel: Kernel, scope: SurfaceScope, candidates: readonly SurfaceNotationRecord[], operands: readonly Term[], line: number,
): Formula {
  const supplied = candidates.filter(item => item.hypothesis?.fixed);
  const plain = candidates.find(item => !item.hypothesis);
  const shape = supplied.length ? selectHypothesisShape(kernel, scope, supplied, operands, line, plain !== undefined) : undefined;
  if (!shape) {
    const notation = selectMixfixDeclaration(kernel, scope, candidates.filter(item => !item.hypothesis), operands, line);
    // An operand of a declaration for a sort is read in that sort, so the
    // numerals of `a ≡ 1 (mod 4)` over ℤ are integers.
    const sort = notation.operandType;
    const typed = sort ? operands.map(operand => typedNumeral(kernel, scope, line, operand, sort) ??
      requiredTypedNumeral(kernel, scope, line, operand, sort) ?? operand) : operands;
    // A placeholder whose parameter the predicate's definition uses as a
    // set of elements, A and B in `f : A → B`, reads a structure there as
    // its carrier, as `x ∈ A` does.
    const elementSets = elementSetParameters(kernel, notation.target);
    return pred(notation.target, ...mixfixTargetArguments(typed, notation.order).map((operand, index) =>
      elementSets.has(index) ? structureCarrier(kernel, scope, operand) : operand));
  }
  return shapeApplication(shape, operands);
}

/**
 * The plain declaration of a mixfix pattern that the operands select. One
 * declaration with no sort is taken as it stands. Declarations for sorts,
 * `_ ≡ _ (mod _)` for Nat and for Integer, are chosen as the typed
 * declarations of an infix relation are: by the sort an operand carries,
 * from its binder, a numeral notation, a result sort, or a refinement the
 * search proves, and never against an operand's known sort; with no operand
 * placed anywhere the natural declaration is read only when an operand is
 * naturally placed (a numeral, or a term a fact or typing rule places in ℕ),
 * and otherwise the form is an error naming the declarations.
 */
export function selectMixfixDeclaration(
  kernel: Kernel, scope: SurfaceScope, plain: readonly SurfaceNotationRecord[], operands: readonly Term[], line: number,
): SurfaceNotationRecord {
  const token = plain[0]!.token;
  const untyped = plain.filter(item => !item.operandType);
  // Sorted by sort, so a message names them in one order whatever the imports.
  const typed = plain.filter(item => item.operandType).sort((left, right) => left.operandType!.localeCompare(right.operandType!));
  if (!typed.length) {
    if (untyped.length === 1) return untyped[0]!;
    throw new SurfaceError(line, `ambiguous notation ${token}; visible declarations target ${untyped.map(item => item.target).join(", ")}`);
  }
  const numeral = (term: Term): boolean => naturalValue(term) !== undefined;
  const sorts = operands.map(term => numeral(term) ? new Set<string>()
    : new Set([...termTypeNames(kernel, term, scope)].filter(type => type !== "Set")));
  const short = (type: string): string => type.split(".").at(-1)!;
  const symbol = (type: string): string =>
    ({ Real: "ℝ", Rational: "ℚ", Integer: "ℤ", Nat: "ℕ", Complex: "ℂ" } as Record<string, string>)[short(type)] ?? short(type);
  const labels = typed.map(item => short(item.operandType!));
  const orList = (items: readonly string[]): string =>
    items.length < 3 ? items.join(" or ") : `${items.slice(0, -1).join(", ")}, or ${items.at(-1)}`;
  const display = formatMixfixPattern(
    parseMixfixPattern(token) as MixfixPattern, operands.map(term => formatTerm(term)));
  // An operand fits a sort when nothing places it, or it carries the sort,
  // or the refinement search proves it there (Prime(p) for a natural p).
  const fits = (sort: string): boolean => operands.every((term, index) =>
    sorts[index]!.size === 0 || sorts[index]!.has(sort) || termHasType(kernel, term, sort, scope));
  const carried = typed.filter(item => operands.some((_, index) => sorts[index]!.has(item.operandType!)) && fits(item.operandType!));
  const refined = carried.length ? carried : typed.filter(item => fits(item.operandType!) &&
    operands.some((term, index) => sorts[index]!.size > 0 && termHasType(kernel, term, item.operandType!, scope)));
  if (refined.length === 1) return refined[0]!;
  if (refined.length > 1) {
    throw new SurfaceError(line, `cannot resolve notation ${token} in ${display}: the operands fit the declarations for ` +
      `${orList(refined.map(item => short(item.operandType!)))}; annotate an operand, as in ` +
      orList(refined.map(item => `(${formatTerm(operands[0]!)}:${annotationLabel(item.operandType!)})`)));
  }
  const known = [...new Set(sorts.flatMap(set => [...set]))];
  if (known.length) {
    if (untyped.length === 1) return untyped[0]!;
    throw new SurfaceError(line, `no notation ${token} on ${known.map(symbol).join(" and ")} is in scope here; ` +
      `the ones in scope are for ${orList(labels)}`);
  }
  if (untyped.length === 1) return untyped[0]!;
  if (typed.length === 1) return typed[0]!;
  const natural = typed.filter(item => item.operandType === "Nat");
  if (natural.length === 1 && operands.some(term => naturallyPlaced(kernel, scope, term, term, "Nat"))) return natural[0]!;
  const operand = operands.find(term => !numeral(term)) ?? operands[0]!;
  throw new SurfaceError(line, `cannot read ${display}: its operands are placed in no sort, so the declaration of ${token} for ` +
    `${orList(labels)} is not chosen; annotate an operand, as in ` +
    `${orList(typed.map(item => `(${formatTerm(operand)}:${annotationLabel(item.operandType!)})`))}, ` +
    "or place it by a fact, a result sort, or a typing rule");
}

export const elementSetParameterCache = new WeakMap<Kernel, Map<string, ReadonlySet<number>>>();

/**
 * The positions of a defined predicate's parameters that its definition
 * uses as sets of elements: those standing as the container of a
 * membership, directly or in a defined predicate the body applies, so
 * `FunctionBetween(r, A, B)` has A and B, which its body quantifies over.
 */
export function elementSetParameters(kernel: Kernel, predicate: string): ReadonlySet<number> {
  let cache = elementSetParameterCache.get(kernel);
  if (!cache) { cache = new Map(); elementSetParameterCache.set(kernel, cache); }
  const cached = cache.get(predicate);
  if (cached) return cached;
  const containers = (symbol: string, depth: number): ReadonlySet<number> => {
    const record = kernel.definitions.get(symbol);
    let equation = record?.kind === "predicate" ? record.properties.get("equation") : undefined;
    while (equation?.tag === "forall") equation = equation.body;
    if (equation?.tag !== "iff" || !record) return new Set();
    const result = new Set<number>();
    const visit = (formula: Formula): void => {
      switch (formula.tag) {
        case "bottom": case "eq": return;
        case "pred":
          if (formula.pred === "in" && formula.args.length === 2 && formula.args[1]!.tag === "var") {
            const index = record.parameters.indexOf(formula.args[1]!.name);
            if (index >= 0) result.add(index);
          } else if (depth > 0 && formula.pred !== symbol) {
            for (const index of containers(formula.pred, depth - 1)) {
              const argument = formula.args[index];
              if (argument?.tag === "var" && record.parameters.includes(argument.name)) result.add(record.parameters.indexOf(argument.name));
            }
          }
          return;
        case "imp": case "and": case "or": case "iff": visit(formula.left); visit(formula.right); return;
        case "forall": case "exists": visit(formula.body); return;
      }
    };
    visit(equation.right);
    return result;
  };
  const result = containers(predicate, 1);
  cache.set(predicate, result);
  return result;
}

/** The target of a hypothesis shape at its fixed arguments and the written operands, in order. */
export function shapeApplication(shape: HypothesisShape, operands: readonly Term[]): Formula {
  const result: Term[] = [];
  let next = 0;
  for (let index = 0; index < shape.fixed.size + operands.length; index += 1) {
    result.push(shape.fixed.get(index) ?? operands[next++]!);
  }
  return pred(shape.notation.target, ...result);
}

export interface HypothesisShape {
  readonly notation: SurfaceNotationRecord;
  readonly fact: Extract<Formula, { readonly tag: "pred" }>;
  /** The fixed target arguments, keyed by target position. */
  readonly fixed: ReadonlyMap<number, Term>;
  /** The carriers named by `for`: the objects, then the morphisms. */
  readonly carriers: readonly Term[];
}

/** The distinct shapes the hypotheses in scope supply for the declarations of one mixfix token. */
export function hypothesisShapes(facts: readonly Formula[], notations: readonly SurfaceNotationRecord[]): HypothesisShape[] {
  const shapes: HypothesisShape[] = [];
  for (const notation of notations) {
    const pattern = notation.hypothesis;
    if (!pattern?.fixed) continue;
    for (const fact of facts) {
      if (fact.tag !== "pred" || fact.pred !== pattern.predicate || fact.args.length !== pattern.arity) continue;
      const fixed = new Map(pattern.fixed.map(item => [item.target, instantiatePattern(item.template, pattern, fact)]));
      const carriers = pattern.carriers.map(template => instantiatePattern(template, pattern, fact));
      if (!shapes.some(item => item.notation.target === notation.target && item.fixed.size === fixed.size &&
          item.carriers.length === carriers.length &&
          item.carriers.every((term, index) => termEquals(term, carriers[index]!)) &&
          [...fixed].every(([target, term]) => item.fixed.has(target) && termEquals(item.fixed.get(target)!, term)))) {
        shapes.push({ notation, fact, fixed, carriers });
      }
    }
  }
  return shapes;
}

/**
 * Choose the hypothesis a mixfix predicate notation reads its fixed
 * arguments from. One shape is taken as it stands; among several, an
 * operand selects the shape one of whose fixed arguments or carrier it lies
 * in, by a membership fact, a hom-set membership, an earlier guard in the
 * same shape, being an operation value in that carrier, or being the value
 * of a function into it; the operands must agree on one.
 */
export function selectHypothesisShape(
  kernel: Kernel, scope: SurfaceScope, notations: readonly SurfaceNotationRecord[], operands: readonly Term[], line: number,
  optional = false,
): HypothesisShape | undefined {
  const facts = expandedLocalFormulas(kernel, scope);
  const shapes = hypothesisShapes(facts, notations);
  const token = notations[0]!.token;
  if (shapes.length === 0) {
    if (optional) return undefined;
    const names = [...new Set(notations.map(item => shortName(item.hypothesis!.predicate)))].join(", ");
    throw new SurfaceError(line, `no hypothesis in scope supplies the notation ${token}; it needs one of ${names}`);
  }
  if (shapes.length === 1) return shapes[0]!;
  const functionNotations = [...visibleInfixNotationGroups(kernel, scope, line, "function").values()].flat()
    .filter(item => item.hypothesis && !item.hypothesis.fixed);
  const operations = hypothesisOperations(facts, functionNotations);
  const inShape = (term: Term, shape: HypothesisShape): boolean =>
    operandInShape(kernel, scope, facts, operations, shape, operands.length, term);
  const placed = (term: Term): boolean => shapes.some(shape => inShape(term, shape));
  const matching = shapes.filter(shape => operands.some(term => inShape(term, shape)) &&
    operands.every(term => !placed(term) || inShape(term, shape)));
  if (matching.length === 1) return matching[0]!;
  const objects = shapes.find(shape => shape.carriers.length)?.carriers[0];
  throw new SurfaceError(line, `ambiguous notation ${token}; hypotheses in scope supply morphisms of ${shapes.map(shape =>
    formatTerm(shape.carriers[1] ?? shape.carriers[0] ?? shape.fixed.values().next().value as Term)).join(" and ")}, and the operands ${operands.map(term => formatTerm(term)).join(", ")} do not select one; add ${objects ? `a binder such as (a ∈ ${formatTerm(objects)})` : "a binder (a ∈ O) for the objects"} or a membership fact`);
}

/**
 * Whether an operand lies in a hypothesis shape: by a membership fact in one
 * of its fixed arguments or carriers, by a fact of the shape's own predicate
 * at the same fixed arguments that mentions the operand, by being a
 * composite read under a hypothesis operation on one of its carriers, or by
 * being the value of a function into one.
 */
export function operandInShape(
  kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], operations: readonly HypothesisOperation[], shape: HypothesisShape,
  operandCount: number, term: Term,
): boolean {
  const carriers = [...shape.fixed.values(), ...shape.carriers];
  const tables = registrationTables(kernel, scope);
  const inside = (set: Term): boolean => setInCarriers(tables, set, carriers);
  for (const fact of facts) {
    if (fact.tag !== "pred") continue;
    if (fact.pred === "in" && fact.args.length === 2 && termEquals(fact.args[0]!, term) && inside(fact.args[1]!)) return true;
    if (fact.pred === shape.notation.target && fact.args.length === shape.fixed.size + operandCount &&
        [...shape.fixed].every(([index, value]) => termEquals(fact.args[index]!, value)) &&
        fact.args.some((argument, index) => !shape.fixed.has(index) && termEquals(argument, term))) return true;
  }
  if (operations.some(item => item.notation.fixity === "constant" && termEquals(item.operation, term) && inside(item.carrier))) return true;
  if (term.tag !== "app") return false;
  if ((term.args.length === 3 || term.args.length === 2) && operations.some(item => item.notation.target === term.fn &&
      item.notation.fixity !== "constant" && (term.args.length === 3) === !item.notation.fixity &&
      termEquals(item.operation, term.args[0]!) && inside(item.carrier))) return true;
  if (shortName(term.fn) === "apply" && term.args.length === 2) {
    return hypothesisCodomains(kernel, facts, term.args[0]!).some(inside);
  }
  return false;
}

/**
 * The shape an infix predicate notation supplied by a hypothesis denotes for
 * these operands, `a ≤ b` under an order, or undefined when the token keeps
 * its typed declarations: the hypothesis form is read when an operand lies
 * in the carrier of a supplying hypothesis, by local evidence or by the
 * certified typing rules, and no operand outside it carries the sort of a
 * typed declaration; with no typed declaration of the token in scope the
 * hypothesis form is read as it stands, and the operands choose between
 * several shapes as they do for a mixfix form.
 */
export function selectInfixPredicateShape(
  kernel: Kernel, scope: SurfaceScope, notations: readonly SurfaceNotationRecord[], typed: readonly SurfaceNotationRecord[],
  operands: readonly Term[], line: number,
): HypothesisShape | undefined {
  let facts = expandedLocalFormulas(kernel, scope);
  let shapes = hypothesisShapes(facts, notations);
  if (shapes.length === 0) {
    const closed = closedInstanceFacts(kernel, scope);
    shapes = hypothesisShapes(closed, notations);
    if (shapes.length) facts = [...facts, ...closed];
  }
  const token = notations[0]!.token;
  if (shapes.length === 0) {
    if (typed.length) return undefined;
    const names = [...new Set(notations.map(item => shortName(item.hypothesis!.predicate)))].join(", ");
    throw new SurfaceError(line, `no hypothesis in scope supplies the notation ${token}; it needs one of ${names}`);
  }
  const operations = hypothesisOperations(facts, visibleHypothesisFunctionNotations(kernel, scope, line));
  const inShape = (term: Term, shape: HypothesisShape): boolean =>
    operandInShape(kernel, scope, facts, operations, shape, operands.length, term);
  const placed = (term: Term): boolean => shapes.some(shape => inShape(term, shape));
  if (typed.length) {
    const sorts = new Set(typed.flatMap(item => notationOperandTypes(item).filter((type): type is string => type !== undefined)));
    const sorted = (term: Term): boolean => naturalValue(term) !== undefined ||
      [...termTypeNames(kernel, term, scope)].some(type => sorts.has(type));
    const assumptions = scope.localFormulas?.() ?? [];
    const lies = operands.map(term => placed(term) || (!sorted(term) && shapes.some(shape =>
      shape.carriers.some(carrier => Boolean(proveRefinement(kernel, carrier, "in", [term], assumptions, [], scopeVisibility(kernel, scope)))))));
    if (!lies.some(Boolean) || operands.some((term, index) => !lies[index] && sorted(term))) return undefined;
  }
  if (shapes.length === 1) return shapes[0]!;
  const matching = shapes.filter(shape => operands.some(term => inShape(term, shape)) &&
    operands.every(term => !placed(term) || inShape(term, shape)));
  if (matching.length === 1) return matching[0]!;
  throw new SurfaceError(line, `ambiguous notation ${token}; hypotheses in scope supply orders on ${shapes.map(shape =>
    formatTerm(shape.carriers[0] ?? shape.fixed.values().next().value as Term)).join(" and ")}, and the operands ${operands.map(term => formatTerm(term)).join(", ")} do not select one; add a membership binder or fact`);
}

/**
 * The carriers the hypotheses give structure variables, for printing a
 * membership binder in one as the carrier binder it was written as: `G`
 * for `G.carrier` under `Group(G)`, `H` for `H` under `Subgroup(H, G)`,
 * read off the same templates a binder `(a : G)` is. A carrier that two
 * hypotheses give different variables is left as a membership.
 */
export function displayCarriers(
  kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], conclusions: readonly Formula[] = [],
): CarrierNotation[] {
  const notations = visibleHypothesisCarrierNotations(kernel, scope, scope.line ?? 0);
  if (!notations.length) return [];
  const opened = facts.flatMap(formula => [formula,
    ...openGuardFact(kernel, { formula, proof: assume(formula) }, scopeVisibility(kernel, scope)).map(item => item.formula)]);
  // A structure value an instance supplies, polynomialRing(R, I) under
  // CommRing(R), prints its carrier binders as (p : polynomialRing(R, I)).
  const all = [...opened, ...derivedStructureFacts(kernel, scope, opened, [], conclusions)];
  const found: CarrierNotation[] = [];
  for (const notation of notations) {
    const pattern = notation.hypothesis!;
    for (const fact of all) {
      if (fact.tag !== "pred" || fact.pred !== pattern.predicate || fact.args.length !== pattern.arity) continue;
      for (const template of pattern.carriers) {
        const variable = carrierTemplateVariable(kernel, template);
        if (variable === undefined) continue;
        const structure = fact.args[pattern.names.indexOf(variable)];
        if (!structure || (structure.tag !== "var" && !structureValueOf(kernel, scope, structure))) continue;
        const carrier = instantiatePattern(template, pattern, fact);
        const name = structure.tag === "var" ? structure.name : formatTerm(structure);
        if (!found.some(item => item.structure === name && termEquals(item.carrier, carrier))) {
          found.push({ structure: name, carrier, ...(structure.tag === "var" ? {} : { term: structure }) });
        }
      }
    }
  }
  return found.filter(item => !found.some(other => other.structure !== item.structure && termEquals(other.carrier, item.carrier)));
}

/**
 * The local formulas in scope, with transparent guard facts opened to their
 * conjuncts, and the facts the `facts` registrations give for them.
 */
export function expandedLocalFormulas(kernel: Kernel, scope: SurfaceScope): Formula[] {
  const facts = scope.localFormulas?.() ?? [];
  const opened = facts.flatMap(formula => [formula,
    ...openGuardFact(kernel, { formula, proof: assume(formula) }, scopeVisibility(kernel, scope)).map(item => item.formula)]);
  // The registered consequences come first, so that CommRing(R) from
  // IntegralDomain(R) is among the facts the instances derive from, then
  // those of the derived facts.
  const tables = registrationTables(kernel, scope);
  const given = tables.facts.size ? [...opened, ...registeredConsequences(tables, opened)] : opened;
  const all = [...given, ...derivedStructureFacts(kernel, scope, given)];
  return tables.facts.size ? [...all, ...registeredConsequences(tables, all)] : all;
}

/**
 * The mixfix predicate forms that hypotheses in scope supply, for printing a
 * statement or goal with the declared pattern: `Morphism(M, dom, cod, f, a,
 * b)` prints as `f : a ⟶ b` while a `Category(O, M, dom, cod, comp, id)` is
 * among the hypotheses.
 */
export function displayPredicates(kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[]): PredicateNotation[] {
  const line = scope.line ?? 0;
  // The infix predicate forms, `a ≤ b` for `Le(P, a, b)`, print beside the
  // mixfix ones.
  const notations = [
    ...[...visibleInfixNotationGroups(kernel, scope, line, "predicate", "mixfix").values()].flat(),
    ...[...visibleInfixNotationGroups(kernel, scope, line, "predicate").values()].flat(),
  ].filter(item => item.hypothesis?.fixed);
  if (!notations.length) return [];
  const result: PredicateNotation[] = [];
  for (const shape of hypothesisShapes(facts, notations)) {
    const infix = shape.notation.fixity !== "mixfix";
    const pattern = infix ? undefined : parseMixfixPattern(shape.notation.token);
    if (typeof pattern === "string") continue;
    const literals = infix ? [shape.notation.token] : pattern!.runs.flat().map(token => token.text);
    const arity = shape.fixed.size + (pattern ? pattern.arity : 2);
    const fixed = Array.from({ length: arity }, (_, index) => shape.fixed.get(index));
    if (!result.some(item => item.predicate === shape.notation.target && item.fixed.length === fixed.length &&
        item.fixed.every((term, index) =>
          (term === undefined) === (fixed[index] === undefined) && (term === undefined || termEquals(term, fixed[index]!))))) {
      result.push({ predicate: shape.notation.target, fixed, literals, ...(infix ? { infix: true } : { pattern: shape.notation.token }) });
    }
  }
  return result;
}

/** Number of leading domain conjuncts generated for a soft-typed predicate. */
export function predicateSoftGuardCount(reference: string, kernel: Kernel, scope: SurfaceScope): number {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return 0;
  const notationTarget = visibleInfixNotations(kernel, scope, 0).get(reference)?.target;
  const resolved = notationTarget ?? resolveOptional(surfaceSymbol(reference), scope,
    candidate => environment.signatures.get(candidate)?.kind === "predicate");
  const signature = resolved ? environment.signatures.get(resolved) : undefined;
  return signature?.parameters.filter(isGuardBinder).length ?? 0;
}

export function explicitClassExpression(
  text: string,
  kernel: Kernel,
  scope: SurfaceScope,
  classParameters: ReadonlySet<string>,
): boolean {
  const application = /^([^\s(]+)(?:\((.*)\))?$/u.exec(text.trim());
  if (!application) return false;
  const head = surfaceSymbol(application[1]!);
  if (classParameters.has(head)) return application[2] === undefined;
  const environment = surfaceEnvironments.get(kernel);
  return !!environment && !!resolveOptional(head, scope, candidate => environment.classes.has(candidate));
}

export function parseClassExpression(
  text: string,
  kernel: Kernel,
  variables: ReadonlySet<string>,
  line: number,
  scope: SurfaceScope,
  classParameters: ReadonlySet<string>,
): SurfaceClassExpression {
  const source = text.trim();
  const application = /^([^\s(]+)(?:\((.*)\))?$/u.exec(source);
  const rawHead = application ? surfaceSymbol(application[1]!) : undefined;
  if (rawHead && classParameters.has(rawHead)) {
    if (application![2] !== undefined) throw new SurfaceError(line, `class parameter ${rawHead} does not take arguments`);
    return { tag: "parameter", name: rawHead };
  }
  const environment = surfaceEnvironments.get(kernel);
  const className = rawHead && environment
    ? resolveOptional(rawHead, scope, candidate => environment.classes.has(candidate))
    : undefined;
  if (!className) return { tag: "set", term: parseTerm(source, kernel, variables, line, scope) };
  const record = environment!.classes.get(className)!;
  const argumentSources = application![2]?.trim() ? splitTopLevel(application![2]!, ",") : [];
  if (argumentSources.length !== record.parameters.length) {
    throw new SurfaceError(line, `class ${application![1]} expects ${record.parameters.length} parameters`);
  }
  const arguments_ = argumentSources.map((argument, index) => record.parameterTypes[index] === "Class"
    ? parseClassExpression(argument, kernel, variables, line, scope, classParameters)
    : parseTerm(argument, kernel, variables, line, scope));
  return { tag: "named", name: className, arguments: arguments_ };
}

export function classExpressionFreeVariables(expression: SurfaceClassExpression, into = new Set<string>()): Set<string> {
  if (expression.tag === "set") freeTermVariables(expression.term, into);
  else if (expression.tag === "named") {
    for (const argument of expression.arguments) {
      if ("tag" in argument && (argument.tag === "var" || argument.tag === "app" || argument.tag === "nat")) freeTermVariables(argument as Term, into);
      else classExpressionFreeVariables(argument as SurfaceClassExpression, into);
    }
  }
  return into;
}

/** How many parentheses a header line opens without closing, so a wrapped binder list is read to its close. */
export function openParentheses(text: string): number {
  let depth = 0;
  for (const character of text) {
    if (character === "(") depth += 1;
    else if (character === ")") depth -= 1;
  }
  return depth;
}

export function freshSurfaceVariable(base: string, forbidden: ReadonlySet<string>): string {
  if (!forbidden.has(base)) return base;
  for (let index = 1; ; index += 1) {
    const candidate = `${base}_${index}`;
    if (!forbidden.has(candidate)) return candidate;
  }
}

export function replaceClassParameters(
  formula: Formula,
  replacements: ReadonlyMap<string, SurfaceClassExpression>,
  kernel: Kernel,
  environment: SurfaceEnvironment,
): Formula {
  const replacementVariables = new Set<string>();
  for (const expression of replacements.values()) classExpressionFreeVariables(expression, replacementVariables);
  const visit = (current: Formula): Formula => {
    switch (current.tag) {
      case "bottom": return current;
      case "eq": return current;
      case "pred": {
        if (!current.pred.startsWith(CLASS_PARAMETER_PREFIX)) return current;
        const parameter = current.pred.slice(CLASS_PARAMETER_PREFIX.length);
        const replacement = replacements.get(parameter);
        if (!replacement || current.args.length !== 1) throw new Error(`unresolved class parameter ${parameter}`);
        return classMembershipFormula(replacement, current.args[0]!, kernel, environment);
      }
      case "imp": return imp(visit(current.left), visit(current.right));
      case "and": return and(visit(current.left), visit(current.right));
      case "or": return or(visit(current.left), visit(current.right));
      case "iff": return iff(visit(current.left), visit(current.right));
      case "forall":
      case "exists": {
        let variable = current.variable;
        let body = current.body;
        if (replacementVariables.has(variable)) {
          const forbidden = freeFormulaVariables(body);
          replacementVariables.forEach(item => forbidden.add(item));
          variable = freshSurfaceVariable(variable, forbidden);
          body = substituteFormula(body, current.variable, v(variable));
        }
        return current.tag === "forall" ? forall(variable, visit(body)) : exists(variable, visit(body));
      }
    }
  };
  return visit(formula);
}

export function classMembershipFormula(
  expression: SurfaceClassExpression,
  element: Term,
  kernel: Kernel,
  environment: SurfaceEnvironment,
): Formula {
  if (expression.tag === "set") return pred("in", element, expression.term);
  if (expression.tag === "parameter") return pred(`${CLASS_PARAMETER_PREFIX}${expression.name}`, element);
  const record = environment.classes.get(expression.name)!;
  const definition = environment.classDefinitions.get(expression.name)!;
  if (definition.predicateBacked) {
    return pred(expression.name, element, ...(expression.arguments as readonly Term[]));
  }
  let result = substituteFormula(definition.body, record.element, element);
  const classReplacements = new Map<string, SurfaceClassExpression>();
  for (let index = 0; index < record.parameters.length; index += 1) {
    const parameter = record.parameters[index]!;
    const argument = expression.arguments[index]!;
    if (record.parameterTypes[index] === "Class") classReplacements.set(parameter, argument as SurfaceClassExpression);
    else result = substituteFormula(result, parameter, argument as Term);
  }
  return replaceClassParameters(result, classReplacements, kernel, environment);
}

/** Recover the unary soft type represented by a concrete carrier set.
 *
 * For example, `class Rational (q : Set) := q ∈ ℚ` makes a variable
 * bounded by `ℚ` available to notation resolution as a `Rational`.  This is
 * elaboration metadata only: the kernel receives the bounded
 * quantifier expansion using membership.
 */
/**
 * A literal witness of an existential bounded in a number system,
 * ∃ δ ∈ ℝ, … or ∃ δ, Real(δ) ∧ …, is that system's numeral: refine ⟨1, …⟩
 * gives the real one, never the natural number.
 */
export function existentialWitness(kernel: Kernel, scope: SurfaceScope, line: number, existential: Formula, witness: Term): Term {
  if (existential.tag !== "exists" || witness.tag !== "nat" || notationResultTypes.has(witness)) return witness;
  const guard = existential.body.tag === "and" ? existential.body.left : existential.body;
  const bound = (formula: Formula): string | undefined => {
    if (formula.tag !== "pred") return undefined;
    const variable = (term: Term | undefined): boolean => term?.tag === "var" && term.name === existential.variable;
    if (formula.pred === "in" && formula.args.length === 2 && variable(formula.args[0])) return boundedCarrierType(kernel, formula.args[1]!);
    if (formula.args.length === 1 && variable(formula.args[0])) return formula.pred;
    return undefined;
  };
  const sort = bound(guard);
  if (!sort || sort === "Set" || sort === "Nat" || shortName(sort) === "Nat") return witness;
  return typedNumeral(kernel, scope, line, witness, sort) ?? requiredTypedNumeral(kernel, scope, line, witness, sort) ?? witness;
}

export function boundedCarrierType(
  kernel: Kernel, bound: Term,
): string | undefined {
  // Nat is a primitive soft type rather than a predicate-backed surface
  // class, so its concrete carrier needs the same direct bridge that ℕ gets
  // in binder syntax, so `∀ n ∈ ℕ, ...` resolves arithmetic notation
  // for n exactly as `(n : Nat)` does.
  if (bound.tag === "app" && bound.args.length === 0 &&
      (bound.fn === "omega" || bound.fn.endsWith(".omega"))) return "Nat";
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return undefined;
  // The answer depends only on the classes declared so far, so it is kept
  // per carrier until a class is added.
  let cache = boundedCarrierTypes.get(environment.classes);
  if (!cache || cache.classes !== environment.classes.size || cache.definitions !== environment.classDefinitions.size) {
    cache = { classes: environment.classes.size, definitions: environment.classDefinitions.size, types: new WeakMap() };
    boundedCarrierTypes.set(environment.classes, cache);
  }
  const cached = cache.types.get(bound);
  if (cached !== undefined) return cached ?? undefined;
  const matches: string[] = [];
  for (const [name, record] of environment.classes) {
    if (record.parameters.length !== 0) continue;
    const definition = environment.classDefinitions.get(name);
    if (!definition?.predicateBacked || definition.body.tag !== "pred" ||
        definition.body.pred !== "in" || definition.body.args.length !== 2) continue;
    if (!termEquals(definition.body.args[0]!, v(record.element))) continue;
    if (termEquals(definition.body.args[1]!, bound)) matches.push(name);
  }
  const type = matches.length === 1 ? matches[0]! : undefined;
  cache.types.set(bound, type ?? null);
  return type;
}

export const boundedCarrierTypes = new WeakMap<object, {
  readonly classes: number; readonly definitions: number; readonly types: WeakMap<Term, string | null>;
}>();


/** ASCII spellings accepted for Unicode literal tokens inside a mixfix pattern. */
export const MIXFIX_ASCII: Readonly<Record<string, string>> = Object.freeze({ "→": "->", "↔": "<->" });

/** The first top-level occurrence of a literal token that is not part of a longer punctuation run. */
export function findMixfixToken(source: string, token: string): { readonly index: number; readonly length: number } | undefined {
  // A literal that closes a bracket the previous literal opened, the `]` of
  // `_ →ₗ[_] _`, is the bracket matching that one.
  if (/^[)\]}⟩]/u.test(token)) {
    let depth = 0;
    for (let index = 0; index < source.length; index += 1) {
      const character = source[index]!;
      if ("([{⟨".includes(character)) depth += 1;
      else if (")]}⟩".includes(character)) {
        if (depth === 0) return source.startsWith(token, index) ? { index, length: token.length } : undefined;
        depth -= 1;
      }
    }
    return undefined;
  }
  for (const spelling of [token, MIXFIX_ASCII[token]].filter((item): item is string => item !== undefined)) {
    let from = 0;
    while (from <= source.length) {
      const index = findTopLevel(source.slice(from), spelling);
      if (index < 0) break;
      const at = from + index;
      const before = source[at - 1] ?? " ";
      const after = source[at + spelling.length] ?? " ";
      const punctuation = /[^\p{L}\p{M}\p{N}\s_(),."]/u;
      if (!punctuation.test(before) && !punctuation.test(after)) return { index: at, length: spelling.length };
      from = at + spelling.length;
    }
  }
  return undefined;
}

const MIXFIX_OPENERS = "([{⟨";
const MIXFIX_CLOSERS = ")]}⟩";
const MIXFIX_PUNCTUATION = /[^\p{L}\p{M}\p{N}\s_(),."]/u;
const MIXFIX_NAME_CHARACTER = /[\p{L}\p{M}\p{N}_'.]/u;

/** The length of a literal token written at a position of the source, or -1. */
function mixfixTokenAt(source: string, at: number, token: MixfixToken): number {
  switch (token.kind) {
    case "open": case "close": return source[at] === token.text ? 1 : -1;
    case "word": {
      // A word is matched whole: a name never ends or begins inside it, and
      // whitespace, a closing bracket, or the end follows it, so `mod(n, d)`
      // and `modulus` are never the `mod` of a pattern.
      if (!source.startsWith(token.text, at)) return -1;
      const before = source[at - 1];
      const after = source[at + token.text.length];
      if (before !== undefined && MIXFIX_NAME_CHARACTER.test(before)) return -1;
      if (after !== undefined && !/\s/u.test(after) && !MIXFIX_CLOSERS.includes(after)) return -1;
      return token.text.length;
    }
    case "symbol": {
      for (const spelling of [token.text, MIXFIX_ASCII[token.text]].filter((item): item is string => item !== undefined)) {
        if (!source.startsWith(spelling, at)) continue;
        const after = source[at + spelling.length] ?? " ";
        if (!MIXFIX_PUNCTUATION.test(after)) return spelling.length;
      }
      return -1;
    }
  }
}

/**
 * The first top-level occurrence of a literal run: a lone punctuation token
 * or closing bracket as before, and otherwise the tokens in sequence with
 * only whitespace between them, the first outside every bracket, so the
 * `(mod` of `_ ≡ _ (mod _)` is an opening parenthesis followed by the word.
 */
export function findMixfixRun(source: string, run: readonly MixfixToken[]): { readonly index: number; readonly length: number } | undefined {
  if (run.length === 1 && (run[0]!.kind === "symbol" || run[0]!.kind === "close")) return findMixfixToken(source, run[0]!.text);
  let depth = 0;
  for (let at = 0; at < source.length; at += 1) {
    const character = source[at]!;
    const before = source[at - 1] ?? " ";
    if (depth === 0 && (run[0]!.kind !== "symbol" || !MIXFIX_PUNCTUATION.test(before))) {
      let position = at;
      let matched = true;
      for (const [index, token] of run.entries()) {
        if (index > 0) while (/\s/u.test(source[position] ?? "")) position += 1;
        const length = mixfixTokenAt(source, position, token);
        if (length < 0) { matched = false; break; }
        position += length;
      }
      if (matched) return { index: at, length: position - at };
    }
    if (MIXFIX_OPENERS.includes(character)) depth += 1;
    else if (MIXFIX_CLOSERS.includes(character)) {
      if (depth === 0) return undefined;
      depth -= 1;
    }
  }
  return undefined;
}

/**
 * The text in each placeholder of a mixfix pattern written in the source,
 * or undefined when the source does not have the pattern's shape: every
 * literal run found in order at the top level, a term's worth of text in
 * every placeholder, and nothing after a closing literal run.
 */
export function matchMixfixPattern(source: string, pattern: MixfixPattern): string[] | undefined {
  const pieces: string[] = [];
  let rest = source;
  for (const run of pattern.runs) {
    if (!run.length) { pieces.push(rest.trim()); rest = ""; break; }
    const found = findMixfixRun(rest, run);
    if (!found || found.index === 0) return undefined;
    pieces.push(rest.slice(0, found.index).trim());
    rest = rest.slice(found.index + found.length);
  }
  if (rest.trim() || pieces.some(piece => !piece)) return undefined;
  return pieces;
}

/** A formula written with a visible mixfix predicate notation, or undefined when the text has no such shape. */
export function parseMixfixFormula(
  source: string, kernel: Kernel, variables: ReadonlySet<string>, line: number, scope: SurfaceScope,
): Formula | undefined {
  const groups = visibleInfixNotationGroups(kernel, scope, line, "predicate", "mixfix");
  // The pattern with more literal tokens is tried first, so M ⊨ φ[s] is the
  // three-place form and not M ⊨ applied to the term φ[s].
  const literalCount = (token: string): number => {
    const pattern = parseMixfixPattern(token);
    return typeof pattern === "string" ? -1 : pattern.runs.flat().length;
  };
  const ordered = [...groups.values()].sort((left, right) =>
    literalCount(right[0]!.token) - literalCount(left[0]!.token));
  for (const candidates of ordered) {
    const pattern = parseMixfixPattern(candidates[0]!.token);
    if (typeof pattern === "string") continue;
    const pieces = matchMixfixPattern(source, pattern);
    if (!pieces) continue;
    let operands: Term[];
    try {
      operands = pieces.map(piece => parseTerm(piece, kernel, variables, line, scope));
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      continue;
    }
    return mixfixApplication(kernel, scope, candidates, operands, line);
  }
  return undefined;
}
