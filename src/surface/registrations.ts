// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { callShape, closingBracket, topLevelIndex, topLevelWord } from "./declaration-syntax.ts";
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
import type { SurfaceDatatypeRecord, SurfaceEnvironment, SurfaceRegistrationRecord, SurfaceScope } from "./types.ts";
import { surfaceEnvironments } from "./state.ts";
import { SIMPLE_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import type { SourceLine } from "./syntax.ts";
import { RING_STRUCTURE_FIELDS, structureOfPredicate } from "./structures.ts";
import { shortName } from "./theorems.ts";
import type { LocalProof } from "./theorems.ts";
import { reachableImports, resolveExisting, resolveOptional, resolveRules, scopeVisibilityKey, surfaceVisibilityCache, visibleDeclaration } from "./resolution.ts";
import { parseFormula } from "./formula-parser.ts";
import { matchImplicitTerm } from "./sorts.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

export const REGISTRATION_FORMS = "`register kinds Category object obj morphism mor`, " +
  "`register computation gcd.equation`, " +
  "`register application Functor(F, C, D) over C object obj morphism map`, " +
  "`register facts Morphism(C, f, a, b) gives f ∈ C.mor ∧ a ∈ C.obj ∧ b ∈ C.obj`, " +
  "`register simp union2.membership`, `register arith factorial.positive`, " +
  "`register largecardinal TarskiGrothendieck \"every set lies in a Grothendieck universe\"`, or " +
  "`register ring (A, add, zero, neg, mul, one) ⧸ I := (…)`";

/**
 * A `register` declaration, resolved once here and kept on the environment
 * beside the notations: the kinds of element a structure has, how a
 * structure's values apply, the facts a fact shape gives, a default rule of
 * `simp`, or a ring scope form. Each is read back by `registrationTables`
 * wherever the elaborator classifies a term. A declaration continues on
 * the more indented lines beneath it.
 */
export function elaborateRegistration(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope, environment: SurfaceEnvironment,
): void {
  const first = block[0]!;
  const continuation = block.slice(1).find(item => !item.narrative && item.indent <= first.indent);
  if (continuation) throw new SurfaceError(continuation.number, "a register declaration continues on more indented lines only");
  const text = block.filter(item => !item.narrative).map(item => item.text).join(" ").replace(/\s+/gu, " ");
  const line: SourceLine = block.length === 1 ? first : { ...first, text };
  // `register form rest`: the form names the shape of the rest.
  const head = /^register\s+(\S+)\s*/u.exec(line.text);
  const form = head?.[1];
  const rest = head ? line.text.slice(head[0].length).trim() : "";
  const words = rest ? rest.split(/\s+/u) : [];
  // `register kinds Category object obj morphism mor`: a predicate, then kind and field pairs.
  if (form === "kinds" && words.length >= 3 && words.length % 2 === 1) {
    elaborateKindsRegistration(kernel, line, scope, environment, words[0]!, ` ${words.slice(1).join(" ")}`);
    return;
  }
  // `register application Functor(F, C, D) over C object obj morphism map`.
  if (form === "application") {
    const over = topLevelWord(` ${rest} `, "over") - 1;
    const call = over > 0 ? callShape(rest.slice(0, over).trim()) : undefined;
    const after = over > 0 ? rest.slice(over + "over".length).trim().split(/\s+/u) : [];
    if (call && after.length >= 3 && after.length % 2 === 1) {
      elaborateApplicationRegistration(kernel, line, scope, environment, call.name, call.args, after[0]!, ` ${after.slice(1).join(" ")}`);
      return;
    }
  }
  // `register facts pattern [with facts] gives consequences`.
  if (form === "facts") {
    const padded = ` ${rest} `;
    const gives = topLevelWord(padded, "gives");
    const withAt = gives >= 0 ? topLevelWord(padded.slice(0, gives + 1), "with") : -1;
    const pattern = padded.slice(0, withAt >= 0 ? withAt : gives).trim();
    if (gives >= 0 && pattern) {
      const condition = withAt >= 0 ? padded.slice(withAt + "with".length, gives).trim() : undefined;
      elaborateFactsRegistration(kernel, line, scope, environment, pattern, condition || undefined, padded.slice(gives + "gives".length).trim());
      return;
    }
  }
  // `register largecardinal Inaccessible "an inaccessible cardinal"`.
  const described = /^(\S+)\s+"([^"]+)"$/u.exec(rest);
  if (form === "largecardinal" && described) {
    elaborateLargeCardinalRegistration(kernel, line, scope, environment, described[1]!, described[2]!);
    return;
  }
  const one = words.length === 1 ? words[0]! : undefined;
  if (form === "arith" && one) { elaborateArithRegistration(kernel, line, scope, environment, one); return; }
  if (form === "simp" && one) { elaborateSimpRegistration(kernel, line, scope, environment, one); return; }
  if (form === "unfold" && one) { elaborateUnfoldRegistration(kernel, line, scope, environment, one); return; }
  // `register computation f.equation`: the kernel rewrites closed calls
  // by the proved equation when their values meet its guards, so `eval`
  // and proofs by computation run the function.
  if (form === "computation" && one) {
    const theoremName = resolveExisting(surfaceSymbol(one), scope,
      candidate => kernel.theorems.has(candidate), line.number, "theorem for a computation rule");
    try { kernel.registerComputationRule(theoremName); }
    catch (error) { throw new SurfaceError(line.number, error instanceof Error ? error.message : String(error)); }
    return;
  }
  // `register equation f.equation` or `register equation f.equation : Sort`.
  if (form === "equation") {
    const colon = topLevelIndex(rest, ":");
    const name = (colon >= 0 ? rest.slice(0, colon) : rest).trim();
    const sort = colon >= 0 ? rest.slice(colon + 1).trim() : undefined;
    if (/^\S+$/u.test(name) && (sort === undefined || /^\S+$/u.test(sort))) {
      elaborateEquationRegistration(kernel, line, scope, environment, name, sort);
      return;
    }
  }
  // `register ring (A, add, zero, neg, mul, one) [I] := …` or `… ⧸ I := …`:
  // the pieces, the form written after them, and its terms.
  if (form === "ring" && rest.startsWith("(")) {
    const close = closingBracket(rest, 0);
    const define = topLevelIndex(rest, ":=");
    const pieces = close > 0 ? rest.slice(1, close) : "";
    const written = close > 0 && define > close ? rest.slice(close + 1, define).trim() : "";
    const value = define >= 0 ? rest.slice(define + 2).trim() : "";
    const bracketed = /^\[\s*([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*\]$/u.exec(written);
    const operator = /^([^\s\p{L}\p{N}_(\[]+)\s*([\p{L}_][\p{L}\p{M}\p{N}_']*)$/u.exec(written);
    if (!pieces.includes("(") && value && (bracketed || operator)) {
      elaborateRingRegistration(kernel, line, scope, environment, pieces, bracketed ? "[]" : operator![1]!,
        bracketed ? bracketed[1]! : operator![2]!, value);
      return;
    }
  }
  throw new SurfaceError(line.number, `expected ${REGISTRATION_FORMS}`);
}

/**
 * `register largecardinal Inaccessible "an inaccessible cardinal"`: the
 * predicate states a large cardinal hypothesis, described by the quoted
 * words. Audits and the Workbench report the results that rely on it.
 */
export function elaborateLargeCardinalRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, rawPredicate: string, label: string,
): void {
  const predicate = resolveExisting(surfaceSymbol(rawPredicate), scope, candidate =>
    kernel.predicates.has(candidate) && visibleDeclaration(candidate, scope), line.number, "large cardinal predicate");
  registrationDeclared(environment, scope, line, "largecardinal", predicate, rawPredicate);
  environment.registrations.push({
    form: "largecardinal", predicate, arity: kernel.predicates.get(predicate)!, label,
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/** The large cardinal hypotheses registered in the kernel's environment: each predicate, what it says, and its module. */
export function largeCardinalRegistrations(kernel: Kernel): readonly { readonly predicate: string; readonly label: string; readonly module?: string }[] {
  return (surfaceEnvironments.get(kernel)?.registrations ?? [])
    .filter(item => item.form === "largecardinal")
    .map(item => ({ predicate: item.predicate, label: item.label ?? "", ...(item.module ? { module: item.module } : {}) }));
}

/**
 * `register simp union2.membership`: the rule joins the default rewrite set
 * of `simp`, `simp at`, `simpa`, and the membership opening of `tauto`
 * wherever the declaring module is visible. The name resolves as a rule
 * named in `simp [...]` does, to a theorem, an axiom, a definition, or a
 * definition property such as `intersection.membership`; the orientation
 * and the guards of the rule are read off its statement when it is used.
 */
export function elaborateSimpRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, rawName: string,
): void {
  let rules: Proof[];
  try { rules = resolveRules(kernel, [rawName], line.number, scope); }
  catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
    throw new SurfaceError(line.number, `a simp registration names a theorem, an axiom, a definition, or a definition property; ${error.message.replace(/^line \d+: /u, "")}`);
  }
  const predicate = rules[0]!.rule === "definition" || rules[0]!.rule === "theorem" || rules[0]!.rule === "axiom"
    ? (rules[0] as { readonly name: string }).name : rawName;
  registrationDeclared(environment, scope, line, "simp", predicate, rawName);
  environment.registrations.push({
    form: "simp", predicate, arity: 0, rules, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `register arith factorial.positive`: a theorem whose conclusion is a
 * comparison, 0 < n! or 1 < p, that `arith`, `linarith`, `omega` and
 * `nlinarith` add for the terms they meet. Its variables are fixed by
 * matching the conclusion's terms against the goal and the facts, and its
 * premises, Prime(p), against the facts; the typing premises are proved by
 * the refinement rules. Nothing is assumed: an instance whose premises are
 * not all in hand is not added.
 */
export function elaborateArithRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, rawName: string,
): void {
  const name = resolveExisting(surfaceSymbol(rawName), scope, candidate => kernel.theorems.has(candidate), line.number, "theorem for an arith registration");
  let conclusion = kernel.theorems.get(name)!;
  while (conclusion.tag === "forall") conclusion = conclusion.body;
  while (conclusion.tag === "imp" && conclusion.right.tag !== "bottom") conclusion = conclusion.right;
  if (conclusion.tag !== "pred" && !(conclusion.tag === "imp" && conclusion.left.tag === "eq")) {
    throw new SurfaceError(line.number, `an arith registration names a theorem whose conclusion is a comparison or a disequality; ${rawName} proves ${formatFormula(conclusion)}`);
  }
  registrationDeclared(environment, scope, line, "arith", name, rawName);
  environment.registrations.push({ form: "arith", predicate: name, arity: 0, ...(scope.moduleName ? { module: scope.moduleName } : {}) });
}

/**
 * The instances of the `arith` registrations for a goal and its facts:
 * each registered theorem at the terms its conclusion's applications match
 * among the goal's and the facts' subterms and at the arguments of the
 * facts its predicate premises match, kept when every premise is a fact,
 * an assumption, or a typing the refinement rules prove, and when the
 * instance is not a fact already.
 */
export function registeredArithmeticFacts(
  kernel: Kernel, scope: SurfaceScope, goal: Formula, locals: ReadonlyMap<string, LocalProof>,
  assumptions: readonly Formula[], visibility: ScopeVisibility | undefined,
): { readonly formula: Formula; readonly proof: Proof }[] {
  const names = registrationTables(kernel, scope).arith;
  if (!names.length) return [];
  const facts = [...locals.values()];
  const subterms: Term[] = [];
  const seen = new Set<string>();
  const collect = (term: Term): void => {
    if (term.tag !== "app") return;
    const key = termCanonical(term);
    if (seen.has(key)) return;
    seen.add(key);
    subterms.push(term);
    term.args.forEach(collect);
  };
  const collectFormula = (formula: Formula): void => {
    if (formula.tag === "eq") { collect(formula.left); collect(formula.right); }
    else if (formula.tag === "pred") formula.args.forEach(collect);
    else if (formula.tag === "imp" || formula.tag === "and" || formula.tag === "or" || formula.tag === "iff") {
      collectFormula(formula.left); collectFormula(formula.right);
    }
  };
  collectFormula(goal);
  facts.forEach(item => collectFormula(item.formula));
  const known = new Set([...facts.map(item => formulaCanonical(item.formula)), ...assumptions.map(formulaCanonical)]);
  const refinements = prepareRefinementProver(kernel, assumptions, facts.map(item => item.proof), visibility);
  const result: { formula: Formula; proof: Proof }[] = [];
  for (const name of names) {
    let statement = kernel.theorems.get(name);
    if (!statement) continue;
    const variables: string[] = [];
    while (statement.tag === "forall") { variables.push(statement.variable); statement = statement.body; }
    const variableSet = new Set(variables);
    const premises: Formula[] = [];
    let conclusion: Formula = statement;
    while (conclusion.tag === "imp" && conclusion.right.tag !== "bottom") { premises.push(conclusion.left); conclusion = conclusion.right; }
    // The patterns: the conclusion's applications that hold a variable,
    // and the premises that are not typings.
    const patterns: Term[] = [];
    const patternsOf = (term: Term): void => {
      if (term.tag !== "app") return;
      if ([...freeTermVariables(term)].some(variable => variableSet.has(variable))) patterns.push(term);
      term.args.forEach(patternsOf);
    };
    const conclusionTerms = conclusion.tag === "pred" ? conclusion.args : conclusion.tag === "imp" && conclusion.left.tag === "eq" ? [conclusion.left.left, conclusion.left.right] : [];
    conclusionTerms.forEach(patternsOf);
    const candidates: Map<string, Term>[] = [];
    for (const pattern of patterns) {
      for (const target of subterms) {
        if (pattern.tag !== "app" || target.tag !== "app" || pattern.fn !== target.fn) continue;
        const substitution = new Map<string, Term>();
        if (matchImplicitTerm(pattern, target, variableSet, substitution)) candidates.push(substitution);
      }
    }
    // A premise many facts match, a typing such as Nat(n), selects nothing.
    for (const premise of premises) {
      if (premise.tag !== "pred") continue;
      const matches: Map<string, Term>[] = [];
      for (const fact of facts) {
        if (fact.formula.tag !== "pred" || fact.formula.pred !== premise.pred || fact.formula.args.length !== premise.args.length) continue;
        const substitution = new Map<string, Term>();
        if (premise.args.every((arg, index) => matchImplicitTerm(arg, (fact.formula as Extract<Formula, { tag: "pred" }>).args[index]!, variableSet, substitution))) {
          matches.push(substitution);
        }
      }
      if (matches.length <= 4) candidates.push(...matches);
    }
    for (const substitution of candidates.slice(0, 32)) {
      if (variables.some(variable => !substitution.has(variable))) continue;
      try {
        let proof: Proof = at(theorem(name), ...variables.map(variable => substitution.get(variable)!));
        for (;;) {
          const formula = kernel.checkProof(proof, assumptions);
          if (formula.tag !== "imp" || formula.right.tag === "bottom") break;
          const premise = formula.left;
          const evidence = facts.find(item => formulaEquals(item.formula, premise))?.proof ??
            (assumptions.some(item => formulaEquals(item, premise)) ? assume(premise) : undefined) ??
            (premise.tag === "pred" && premise.args.length > 0
              ? refinements.prove(premise.args.at(-1)!, premise.pred, premise.args.slice(0, -1)) : undefined);
          if (!evidence) throw new SurfaceError(0, "premise");
          proof = impElim(proof, evidence);
        }
        const formula = kernel.checkProof(proof, assumptions);
        const key = formulaCanonical(formula);
        if (known.has(key)) continue;
        known.add(key);
        result.push({ formula, proof });
      } catch (error) {
        if (!(error instanceof SurfaceError) && !(error instanceof KernelError)) throw error;
      }
      if (result.length >= 16) return result;
    }
  }
  return result;
}

/**
 * `register unfold composite.apply`: an equation, under ∀ and guards, whose
 * left side matching may read as its right side, as (g ∘ f)(x) is read as
 * g(f(x)). exact, have, with, and change meet a goal through it the way
 * they meet one through the fields of structures; its guards are
 * discharged from the context when it is used.
 */
/**
 * `register equation f.equation`, which a definition by a measure writes
 * after its equation: `unfold f`, `rw f`, and `simp [f]` open `f` by that
 * equation, once, rather than by the construction that defines it.
 */
export function elaborateEquationRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, rawName: string, resultType?: string,
): void {
  const name = resolveOptional(surfaceSymbol(rawName), scope, candidate => kernel.theorems.has(candidate));
  if (!name) throw new SurfaceError(line.number, `an equation registration names a theorem; ${rawName} is not one in scope`);
  let statement = kernel.theorems.get(name)!;
  while (statement.tag === "forall") statement = statement.body;
  while (statement.tag === "imp") statement = statement.right;
  if (statement.tag !== "eq" || statement.left.tag !== "app") {
    throw new SurfaceError(line.number, `an equation registration names an equation whose left side is an application; ${rawName} states ${formatFormula(statement)}`);
  }
  environment.registrations.push({
    form: "equation", predicate: statement.left.fn, arity: 0, rules: [theorem(name)], ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
  // The result type, once proved, is the function's declared one, so its
  // applications read in that type as any function's do.
  const signature = environment.signatures.get(statement.left.fn);
  if (resultType && signature?.kind === "function") environment.signatures.set(statement.left.fn, { ...signature, resultType });
}

export function elaborateUnfoldRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, rawName: string,
): void {
  let rules: Proof[];
  try { rules = resolveRules(kernel, [rawName], line.number, scope); }
  catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
    throw new SurfaceError(line.number, `an unfold registration names a theorem; ${error.message.replace(/^line \d+: /u, "")}`);
  }
  let statement = kernel.checkProof(rules[0]!, []);
  while (statement.tag === "forall") statement = statement.body;
  while (statement.tag === "imp") statement = statement.right;
  if (statement.tag !== "eq" || statement.left.tag !== "app") {
    throw new SurfaceError(line.number, `an unfold registration names an equation whose left side is an application; ${rawName} states ${formatFormula(statement)}`);
  }
  const predicate = (rules[0] as { readonly name?: string }).name ?? rawName;
  registrationDeclared(environment, scope, line, "unfold", predicate, rawName);
  environment.registrations.push({
    form: "unfold", predicate, arity: 0, rules, ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `register ring (A, add, zero, neg, mul, one) ⧸ I := (…)`, or `… [I] := (…)`
 * for the bracket form: inside a section, `notation ring Q := R ⧸ J` is the
 * six terms on the right at the pieces of the scope `R` and the operand
 * `J`. The pieces and the operand are distinct pattern variables, and the
 * terms are read in the declaring module, so the scope names nothing the
 * user's module must import by name.
 */
export function elaborateRingRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  rawPieces: string, token: string, operand: string, rawTerms: string,
): void {
  const pieces = splitTopLevel(rawPieces, ",").map(piece => piece.trim());
  const names = [...pieces, operand];
  if (pieces.length !== RING_STRUCTURE_FIELDS.length || names.some(name => !SIMPLE_IDENTIFIER.test(name)) || new Set(names).size !== names.length) {
    throw new SurfaceError(line.number, "a ring registration names the six pieces of the base scope and the operand as distinct pattern variables, as in `(A, add, zero, neg, mul, one) ⧸ I`");
  }
  const parts = rawTerms.startsWith("(") && rawTerms.endsWith(")") ? splitTopLevel(rawTerms.slice(1, -1), ",") : [];
  if (parts.length !== RING_STRUCTURE_FIELDS.length) {
    throw new SurfaceError(line.number, `the result of a ring registration lists the six pieces of the scope it defines, (${RING_STRUCTURE_FIELDS.join(", ")}), in parentheses`);
  }
  const variables = new Set(names);
  const terms = parts.map(part => {
    try { return parseTerm(part.trim(), kernel, variables, line.number, scope); }
    catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      throw new SurfaceError(line.number, `the result of a ring registration must be terms over its pattern variables: ${error.message.replace(/^line \d+: /u, "")}`);
    }
  });
  registrationDeclared(environment, scope, line, "ring", token, token);
  environment.registrations.push({
    form: "ring", predicate: token, arity: RING_STRUCTURE_FIELDS.length, names, terms,
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/** The written form of a ring registration's token, for messages: `R[I]` or `R ⧸ I`. */
export function ringFormSpelling(token: string, base = "R", operand = "I"): string {
  return token === "[]" ? `${base}[${operand}]` : `${base} ${token} ${operand}`;
}

/** A term over pattern variables at a substitution, the variables renamed first so that none captures a value. */
export function instantiateRegistrationTerm(term: Term, variables: readonly string[], values: readonly Term[]): Term {
  let result = term;
  variables.forEach((name, index) => { result = substituteTerm(result, name, v(`$registered${index}`)); });
  variables.forEach((_name, index) => { result = substituteTerm(result, `$registered${index}`, values[index]!); });
  return result;
}

/** The `name field` pairs after a registration's head, each field a field of the structure. */
export function registrationKinds(
  kernel: Kernel, line: SourceLine, rawPairs: string, record: SurfaceDatatypeRecord, role: string,
): { readonly name: string; readonly projection: string }[] {
  const words = rawPairs.trim().split(/\s+/u);
  const structure = record.structure!;
  const result: { name: string; projection: string }[] = [];
  for (let index = 0; index < words.length; index += 2) {
    const name = words[index]!;
    const field = words[index + 1]!;
    if (!SIMPLE_IDENTIFIER.test(name) || !SIMPLE_IDENTIFIER.test(field)) {
      throw new SurfaceError(line.number, `a ${role} names each kind and its field as two identifiers, as in \`object obj\`; found \`${name} ${field}\``);
    }
    if (result.some(item => item.name === name)) throw new SurfaceError(line.number, `the kind ${name} is named twice`);
    const position = structure.fields.indexOf(field);
    if (position < 0) {
      throw new SurfaceError(line.number, `${field} is not a field of ${shortName(structure.predicate)}; its fields are ${structure.fields.join(", ")}`);
    }
    result.push({ name, projection: structure.projections[position]! });
  }
  return result;
}

/** The structure a registration's predicate names, with its arity. */
export function registrationStructure(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, rawPredicate: string, arity: number | undefined, role: string,
): SurfaceDatatypeRecord {
  const predicate = resolveExisting(surfaceSymbol(rawPredicate), scope, candidate =>
    (arity === undefined || kernel.predicates.get(candidate) === arity) && visibleDeclaration(candidate, scope) &&
    structureOfPredicate(kernel, candidate)?.structure?.predicate === candidate, line.number, `${role} structure predicate`);
  return structureOfPredicate(kernel, predicate)!;
}

export function registrationDeclared(
  environment: SurfaceEnvironment, scope: SurfaceScope, line: SourceLine, form: SurfaceRegistrationRecord["form"], predicate: string,
  spelling = shortName(predicate),
): void {
  if (environment.registrations.some(item => item.form === form && item.predicate === predicate && item.module === scope.moduleName)) {
    throw new SurfaceError(line.number, `register ${form} ${spelling} is already declared in this module`);
  }
}

/** `register kinds Category object obj morphism mor`: the kinds of element a structure's values have. */
export function elaborateKindsRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment, rawPredicate: string, rawPairs: string,
): void {
  const record = registrationStructure(kernel, line, scope, rawPredicate, undefined, "register kinds");
  const predicate = record.structure!.predicate;
  registrationDeclared(environment, scope, line, "kinds", predicate);
  const kinds = registrationKinds(kernel, line, rawPairs, record, "kinds registration");
  environment.registrations.push({
    form: "kinds", predicate, arity: kernel.predicates.get(predicate)!, kinds,
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `register application Functor(F, C, D) over C object obj morphism map`:
 * under a fact of the predicate, the first pattern variable applies to a
 * term by the field of the term's kind among the kinds of the variable
 * named by `over`, which a `register kinds` declaration in scope names.
 */
export function elaborateApplicationRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  rawPredicate: string, rawArguments: string, overName: string, rawPairs: string,
): void {
  const names = splitTopLevel(rawArguments, ",").map(piece => piece.trim());
  if (names.length < 2 || names.some(piece => !SIMPLE_IDENTIFIER.test(piece)) || new Set(names).size !== names.length) {
    throw new SurfaceError(line.number, "the arguments of an application registration are distinct pattern variables, the applied structure first, as in `Functor(F, C, D)`");
  }
  const record = registrationStructure(kernel, line, scope, rawPredicate, names.length, "register application");
  const predicate = record.structure!.predicate;
  registrationDeclared(environment, scope, line, "application", predicate);
  const over = names.indexOf(overName);
  if (over <= 0) {
    throw new SurfaceError(line.number, `\`over\` names one of the pattern variables after the applied structure, ${names.slice(1).join(", ")}; found ${overName}`);
  }
  const kinds = registrationKinds(kernel, line, rawPairs, record, "application registration");
  const tables = registrationTables(kernel, scope);
  for (const kind of kinds) {
    if (!tables.kinds.some(item => item.kinds!.some(other => other.name === kind.name))) {
      throw new SurfaceError(line.number, `no \`register kinds\` declaration in scope names the kind ${kind.name}; declare the kinds of the structure ${overName} is, as in \`register kinds Category ${kind.name} …\``);
    }
  }
  environment.registrations.push({
    form: "application", predicate, arity: names.length, names, over, kinds,
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/**
 * `register facts Morphism(C, f, a, b) gives f ∈ C.mor ∧ a ∈ C.obj ∧ b ∈ C.obj`
 * and `register facts η : F ⟹ G with F : C ⥤ D ∧ G : C ⥤ D gives η : obj(C) → mor(D)`:
 * a fact matching the pattern, read with the `with` facts in scope, gives
 * the conjuncts after `gives`. The identifiers of the pattern that name no
 * declared symbol are its variables; the `with` facts may bind more.
 */
export function elaborateFactsRegistration(
  kernel: Kernel, line: SourceLine, scope: SurfaceScope, environment: SurfaceEnvironment,
  rawPattern: string, rawWith: string | undefined, rawGives: string,
): void {
  const identifiers = (text: string): string[] => [...new Set(text.match(/[\p{L}_][\p{L}\p{M}\p{N}_']*/gu) ?? [])];
  const declared = (name: string): boolean => resolveOptional(surfaceSymbol(name), scope,
    candidate => kernel.functions.has(candidate) || kernel.predicates.has(candidate)) !== undefined;
  const patternVariables = identifiers(rawPattern).filter(name => !declared(name));
  const read = (text: string, variables: ReadonlySet<string>, facts: readonly Formula[], role: string): Formula => {
    const templateScope: SurfaceScope = { ...scope, localFormulas: () => facts };
    try { return parseFormula(text, kernel, variables, line.number, templateScope); }
    catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      throw new SurfaceError(line.number, `the ${role} of a facts registration must be a formula over its variables: ${error.message}`);
    }
  };
  const pattern = read(rawPattern, new Set(patternVariables), [], "pattern");
  if (pattern.tag !== "pred" || (pattern.pred === "in" && pattern.args[1]!.tag !== "app")) {
    throw new SurfaceError(line.number, "the pattern of a facts registration is a predicate fact or a membership in a function value, as in `Morphism(C, f, a, b)` or `f ∈ hom(C, a, b)`");
  }
  const variables = patternVariables.filter(name => freeFormulaVariables(pattern).has(name));
  const withVariables = rawWith === undefined ? [] : identifiers(rawWith).filter(name => !declared(name) && !variables.includes(name));
  const allVariables = new Set([...variables, ...withVariables]);
  const withFacts = rawWith === undefined ? [] : formulaConjuncts(read(rawWith, allVariables, [pattern], "with clause"));
  if (withFacts.some(fact => fact.tag !== "pred")) {
    throw new SurfaceError(line.number, "the with clause of a facts registration is a conjunction of predicate facts");
  }
  const gives = formulaConjuncts(read(rawGives, allVariables, [pattern, ...withFacts], "gives clause"));
  const free = new Set<string>();
  for (const formula of [pattern, ...withFacts, ...gives]) freeFormulaVariables(formula, free);
  const head = pattern.pred === "in" ? (pattern.args[1]! as Extract<Term, { readonly tag: "app" }>) : undefined;
  const predicate = head ? head.fn : pattern.pred;
  const arity = head ? head.args.length : pattern.args.length;
  environment.registrations.push({
    form: "facts", predicate, arity, pattern, variables: [...allVariables].filter(name => free.has(name)),
    ...(withFacts.length ? { with: withFacts } : {}), gives,
    ...(scope.moduleName ? { module: scope.moduleName } : {}),
  });
}

/** The registrations in scope, indexed for the places that classify terms. */
export interface RegistrationTables {
  /** The `kinds` registrations, in declaration order. */
  readonly kinds: readonly SurfaceRegistrationRecord[];
  /** The `kinds` registration of a structure, by its predicate and by its data predicate. */
  readonly kindsByPredicate: ReadonlyMap<string, SurfaceRegistrationRecord>;
  /** The `application` registrations by predicate. */
  readonly applications: ReadonlyMap<string, readonly SurfaceRegistrationRecord[]>;
  /** The kind whose field each `application` projection is. */
  readonly applicationKinds: ReadonlyMap<string, string>;
  /** The `facts` registrations by the head of their pattern: `pred:P` for a predicate, `in:f` for a membership in `f(…)`. */
  readonly facts: ReadonlyMap<string, readonly SurfaceRegistrationRecord[]>;
  /** The rules of the `simp` registrations, in declaration order: the default rewrite set. */
  readonly simp: readonly Proof[];
  /** The `ring` registrations by token, `⧸`, `↾`, or `[]`. */
  readonly rings: ReadonlyMap<string, readonly SurfaceRegistrationRecord[]>;
  /** The equations that `unfold`, `rw`, and `simp` open a measured function with, by function: one, or one per clause. */
  readonly equations: ReadonlyMap<string, readonly Proof[]>;
  /** The theorems of the `arith` registrations: facts the arithmetic tactics add for the terms they meet. */
  readonly arith: readonly string[];
}

export const EMPTY_REGISTRATION_TABLES: RegistrationTables = {
  kinds: [], kindsByPredicate: new Map(), applications: new Map(), applicationKinds: new Map(), facts: new Map(), simp: [], rings: new Map(), equations: new Map(), arith: [],
};

/** The key a fact is looked up under among the `facts` registrations. */
export function registrationFactKey(fact: Extract<Formula, { readonly tag: "pred" }>): string | undefined {
  if (fact.pred !== "in") return `pred:${fact.pred}`;
  const set = fact.args[1];
  return set?.tag === "app" ? `in:${set.fn}` : undefined;
}

/**
 * The registrations the modules this scope can see declare, indexed once
 * per visibility and kept on the visibility cache beside the notation
 * groups, so that no declaration is searched while a term is read.
 */
export function registrationTables(kernel: Kernel, scope: SurfaceScope): RegistrationTables {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment || environment.registrations.length === 0) return EMPTY_REGISTRATION_TABLES;
  const cache = surfaceVisibilityCache(kernel, environment);
  const key = scopeVisibilityKey(scope);
  const cached = cache.registrations.get(key);
  if (cached) return cached;
  const reachable = reachableImports(cache, environment, scope);
  const visible = environment.registrations.filter(item =>
    item.module === undefined || item.module === scope.moduleName || reachable.has(item.module));
  const kinds = visible.filter(item => item.form === "kinds");
  const kindsByPredicate = new Map<string, SurfaceRegistrationRecord>();
  for (const item of kinds) {
    kindsByPredicate.set(item.predicate, item);
    const record = structureOfPredicate(kernel, item.predicate);
    if (record) kindsByPredicate.set(record.predicate, item);
  }
  const applications = new Map<string, SurfaceRegistrationRecord[]>();
  const applicationKinds = new Map<string, string>();
  for (const item of visible) {
    if (item.form !== "application") continue;
    const list = applications.get(item.predicate);
    if (list) list.push(item); else applications.set(item.predicate, [item]);
    for (const kind of item.kinds!) applicationKinds.set(kind.projection, kind.name);
  }
  const facts = new Map<string, SurfaceRegistrationRecord[]>();
  for (const item of visible) {
    if (item.form !== "facts") continue;
    const factKey = registrationFactKey(item.pattern as Extract<Formula, { readonly tag: "pred" }>)!;
    const list = facts.get(factKey);
    if (list) list.push(item); else facts.set(factKey, [item]);
  }
  // The default rules apply in order, each once at every instance it
  // reaches, so the law of a construction goes before the laws of what it
  // is built from: the modules' laws in load order, then the bootstrap's
  // pair and empty-set laws, which every construction ends in.
  const simp: Proof[] = [];
  for (const item of visible) if (item.form === "simp" && item.module !== undefined) simp.push(...item.rules!);
  for (const item of visible) if (item.form === "simp" && item.module === undefined) simp.push(...item.rules!);
  const rings = new Map<string, SurfaceRegistrationRecord[]>();
  for (const item of visible) {
    if (item.form !== "ring") continue;
    const list = rings.get(item.predicate);
    if (list) list.push(item); else rings.set(item.predicate, [item]);
  }
  const equations = new Map<string, Proof[]>();
  for (const item of visible) if (item.form === "equation") equations.set(item.predicate, [...(equations.get(item.predicate) ?? []), ...item.rules!]);
  const arith = visible.filter(item => item.form === "arith").map(item => item.predicate);
  const tables: RegistrationTables = { kinds, kindsByPredicate, applications, applicationKinds, facts, simp, rings, equations, arith };
  cache.registrations.set(key, tables);
  return tables;
}

/** The conjuncts of a formula, through its conjunctions. */
export function formulaConjuncts(formula: Formula, into: Formula[] = []): Formula[] {
  if (formula.tag === "and") { formulaConjuncts(formula.left, into); formulaConjuncts(formula.right, into); }
  else into.push(formula);
  return into;
}

/** A formula over pattern variables at a substitution, the variables renamed first so that none captures a value. */
export function instantiateRegistration(formula: Formula, variables: readonly string[], substitution: ReadonlyMap<string, Term>): Formula {
  let result = formula;
  variables.forEach((name, index) => { result = substituteFormula(result, name, v(`$registered${index}`)); });
  variables.forEach((name, index) => {
    const value = substitution.get(name);
    if (value) result = substituteFormula(result, `$registered${index}`, value);
  });
  return result;
}

/**
 * The facts the `facts` registrations give for the facts in scope: for
 * each fact matching a pattern, with the `with` facts found among the facts
 * in scope binding the variables the pattern leaves free, the instantiated
 * `gives` conjuncts not already among the facts.
 */
export function registeredConsequences(tables: RegistrationTables, facts: readonly Formula[]): Formula[] {
  if (tables.facts.size === 0) return [];
  const result: Formula[] = [];
  let known: Set<string> | undefined;
  for (const fact of facts) {
    if (fact.tag !== "pred") continue;
    const key = registrationFactKey(fact);
    const rules = key === undefined ? undefined : tables.facts.get(key);
    if (!rules) continue;
    for (const rule of rules) {
      const names = rule.variables!;
      const substitution = new Map<string, Term>();
      if (!matchFormula(rule.pattern!, fact, new Set(names), substitution)) continue;
      // The `with` facts are matched among the facts in scope, in order,
      // each binding the variables it mentions for those after it.
      let matched = true;
      for (const condition of rule.with ?? []) {
        const free = names.filter(name => !substitution.has(name) && freeFormulaVariables(condition).has(name));
        const instance = instantiateRegistration(condition, names, substitution);
        const renamed = new Set(free.map(name => `$registered${names.indexOf(name)}`));
        const binding = new Map<string, Term>();
        const found = facts.some(candidate => {
          binding.clear();
          return candidate.tag === "pred" && candidate.pred === (condition as Extract<Formula, { readonly tag: "pred" }>).pred &&
            matchFormula(instance, candidate, renamed, binding);
        });
        if (!found) { matched = false; break; }
        for (const name of free) substitution.set(name, binding.get(`$registered${names.indexOf(name)}`)!);
      }
      if (!matched) continue;
      known ??= new Set(facts.map(formulaCanonical));
      for (const consequence of rule.gives!) {
        const instance = instantiateRegistration(consequence, names, substitution);
        const canonicalForm = formulaCanonical(instance);
        if (known.has(canonicalForm)) continue;
        known.add(canonicalForm);
        result.push(instance);
      }
    }
  }
  return result;
}

/**
 * The sets a `facts` registration places the members of a set in: for
 * `hom(C, a, b)`, the registration `f ∈ hom(C, a, b) gives f ∈ C.mor ∧ …`
 * answers `C.mor`.
 */
export function registeredSupersets(tables: RegistrationTables, set: Term): Term[] {
  if (set.tag !== "app" || tables.facts.size === 0) return [];
  const rules = tables.facts.get(`in:${set.fn}`);
  if (!rules) return [];
  const element = v("$member");
  const membership = pred("in", element, set);
  const result: Term[] = [];
  for (const rule of rules) {
    if (rule.with?.length) continue;
    const substitution = new Map<string, Term>();
    if (!matchFormula(rule.pattern!, membership, new Set(rule.variables!), substitution)) continue;
    for (const consequence of rule.gives!) {
      const instance = instantiateRegistration(consequence, rule.variables!, substitution);
      if (instance.tag === "pred" && instance.pred === "in" && instance.args.length === 2 && termEquals(instance.args[0]!, element)) {
        result.push(instance.args[1]!);
      }
    }
  }
  return result;
}

/** Whether a set lies in one of the carriers: by being one, or by a `facts` registration placing its members in one. */
export function setInCarriers(tables: RegistrationTables, set: Term, carriers: readonly Term[]): boolean {
  return carriers.some(carrier => termEquals(carrier, set)) ||
    registeredSupersets(tables, set).some(superset => carriers.some(carrier => termEquals(carrier, superset)));
}

/** The literal tokens of a mixfix pattern such as `_ : _ → _`, between its placeholders. */
export function mixfixLiterals(pattern: string): string[] {
  return pattern.split("_").slice(1, -1).map(piece => piece.trim());
}
