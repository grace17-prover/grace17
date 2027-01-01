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
import type { SurfaceScope } from "./types.ts";
import { surfaceEnvironments } from "./state.ts";
import type { SourceLine } from "./syntax.ts";
import { boundFormulaVariables } from "./structures.ts";
import { shortName, splitTacticLine } from "./theorems.ts";
import type { LocalProof } from "./theorems.ts";
import { elaborateTacticTheorem } from "./tactic-engine.ts";
import { truth } from "./tactic-support.ts";
import { qualifyDeclaration, resolveOptional } from "./resolution.ts";
import { freshSurfaceVariable } from "./binders.ts";
import { findTopLevelWord, parseFormula } from "./formula-parser.ts";
import { parseTerm } from "./term-parser.ts";

/**
 * The first if c then a else b in a goal, with c as it was written and the
 * goal read in each case: in the case c the term is a, proved equal to it
 * by the laws of Grace.Cumulus.List.IfThenElse under the assumption c, and
 * in the case ¬c it is b. c is a comparison, an equation, or a membership
 * spelled by its test, a proposition with a set defined for it, or a
 * Boolean term t, split as t = Bool.true.
 */
export function splitConditional(
  kernel: Kernel, scope: SurfaceScope, line: number,
  current: { readonly goal: Formula; readonly assumptions: readonly Formula[]; readonly locals: ReadonlyMap<string, LocalProof> },
  visibility: ScopeVisibility | undefined,
): { condition: Formula; yes: { goal: Formula; lift: (proof: Proof) => Proof }; no: { goal: Formula; lift: (proof: Proof) => Proof } } | undefined {
  const fn = (name: string, arity: number): string | undefined =>
    resolveOptional(name, scope, candidate => kernel.functions.get(candidate) === arity);
  const choice = fn("boolChoice", 3), test = fn("memberTest", 2);
  const singleton = fn("singleton", 1) ?? fn("Set.singleton", 1);
  if (!choice) return undefined;
  let found: (Term & { tag: "app" }) | undefined;
  const visitTerm = (term: Term): void => {
    if (found || term.tag !== "app") return;
    if (term.fn === choice && term.args.length === 3) { found = term; return; }
    term.args.forEach(visitTerm);
  };
  const visit = (formula: Formula): void => {
    if (found) return;
    switch (formula.tag) {
      case "eq": visitTerm(formula.left); visitTerm(formula.right); return;
      case "pred": formula.args.forEach(visitTerm); return;
      case "bottom": case "forall": case "exists": return;
      default: visit(formula.left); visit(formula.right);
    }
  };
  visit(current.goal);
  if (!found) return undefined;
  const conditional = found;
  const testTerm = conditional.args[0]!;
  const facts = [...current.locals.values()].map(item => item.proof);
  const law = (name: string): string => {
    const resolved = resolveOptional(name, scope, candidate => kernel.theorems.has(candidate));
    if (!resolved) throw new SurfaceError(line, `split on if … then … else … needs ${name}: import Grace.Cumulus.List.IfThenElse`);
    return resolved;
  };
  // A law at the given terms, its premise given and its guards proved by typing.
  const instance = (name: string, terms: readonly Term[], premise: Formula, premiseProof: Proof, context: readonly Formula[]): Proof => {
    let proof: Proof = at(theorem(law(name)), ...terms);
    let given = false;
    for (let step = 0; step < 6; step += 1) {
      const formula = kernel.checkProof(proof, context);
      if (formula.tag !== "imp") break;
      if (!given && formulaEquals(formula.left, premise)) { proof = impElim(proof, premiseProof); given = true; continue; }
      if (given) break;
      const guard = formula.left;
      const evidence = guard.tag === "pred" && guard.args.length > 0
        ? proveRefinement(kernel, guard.args.at(-1)!, guard.pred, guard.args.slice(0, -1), context, facts, visibility) : undefined;
      if (!evidence) throw new SurfaceError(line, `split could not establish ${formatFormula(guard)}`);
      proof = impElim(proof, evidence);
    }
    return proof;
  };
  const isTest = testTerm.tag === "app" && testTerm.fn === test && testTerm.args.length === 2;
  let condition: Formula;
  // For each case, the equation of the choice with its branch.
  let equation: (truth: boolean, yesTerm: Term, noTerm: Term) => Proof;
  const reduceWith = (truth: boolean, testValue: Proof, yesTerm: Term, noTerm: Term): Proof =>
    trans(congr(choice, testValue, refl(yesTerm), refl(noTerm)),
      at(theorem(law(truth ? "ifThenElse.then" : "ifThenElse.else")), yesTerm, noTerm));
  if (!isTest) {
    const trueName = fn("Bool.true", 0);
    if (!trueName) throw new SurfaceError(line, "split on a Boolean condition needs Bool.true in scope");
    condition = eq(testTerm, app(trueName));
    equation = (truth, yesTerm, noTerm) => {
      const premise = truth ? condition : not(condition);
      return instance(truth ? "ifThenElse.bool_then" : "ifThenElse.bool_else", [testTerm, yesTerm, noTerm], premise, assume(premise),
        [...current.assumptions, premise]);
    };
  } else {
    const [set, element] = (testTerm as Term & { tag: "app" }).args as [Term, Term];
    const general = element.tag === "app" && element.fn === "empty" ? conditionDisplay(set) : undefined;
    if (general && set.tag === "app") {
      condition = general;
      const membership = at(definition(set.fn, "membership"), ...set.args, element);
      const member = pred("in", element, set);
      const singletonLaw = resolveOptional("singleton.membership", scope, candidate => kernel.theorems.has(candidate));
      if (!singletonLaw) throw new SurfaceError(line, "split on this condition needs singleton.membership: import Grace.Cumulus.Set");
      const emptyInSingleton = impElim(iffElimRight(at(theorem(singletonLaw), element, element)), refl(element));
      equation = (truth, yesTerm, noTerm) => {
        const premise = truth ? condition : not(condition);
        const context = [...current.assumptions, premise];
        const proofOfMember = truth
          ? impElim(iffElimRight(membership), andIntro(emptyInSingleton, assume(premise)))
          : impIntro(member, impElim(assume(premise), andElimRight(impElim(iffElimLeft(membership), assume(member)))));
        const testValue = instance(truth ? "ifThenElse.mem_true" : "ifThenElse.mem_false", [set, element],
          truth ? member : not(member), proofOfMember, context);
        return reduceWith(truth, testValue, yesTerm, noTerm);
      };
    } else {
      const lessEqual = resolveOptional("LessEqual", scope, candidate => kernel.predicates.get(candidate) === 2);
      const less = resolveOptional("Less", scope, candidate => kernel.predicates.get(candidate) === 2);
      const natural = resolveOptional("Nat", scope, candidate => kernel.predicates.get(candidate) === 1);
      const isNatural = (term: Term): boolean => natural !== undefined &&
        proveRefinement(kernel, term, natural, [], current.assumptions, facts, visibility) !== undefined;
      let kind: string, lawArguments: Term[];
      if (set.tag === "app" && set.fn === "succ" && lessEqual) {
        condition = pred(lessEqual, element, set.args[0]!); kind = "le"; lawArguments = [element, set.args[0]!];
      } else if (set.tag === "app" && set.fn === singleton) {
        condition = eq(element, set.args[0]!); kind = "eq"; lawArguments = [element, set.args[0]!];
      } else if (less && isNatural(element) && isNatural(set)) {
        condition = pred(less, element, set); kind = "lt"; lawArguments = [element, set];
      } else {
        condition = pred("in", element, set); kind = "mem"; lawArguments = [set, element];
      }
      equation = (truth, yesTerm, noTerm) => {
        const premise = truth ? condition : not(condition);
        const testValue = instance(`ifThenElse.${kind}_${truth ? "true" : "false"}`, lawArguments, premise, assume(premise),
          [...current.assumptions, premise]);
        return reduceWith(truth, testValue, yesTerm, noTerm);
      };
    }
  }
  // Every if on the same condition reads the same way in a case, so each
  // occurrence is replaced by its branch, the outermost first.
  const sameTest = (term: Term): (Term & { tag: "app" }) | undefined => {
    if (term.tag !== "app") return undefined;
    if (term.fn === choice && term.args.length === 3 && termEquals(term.args[0]!, testTerm)) return term;
    for (const item of term.args) { const inner = sameTest(item); if (inner) return inner; }
    return undefined;
  };
  const firstIn = (formula: Formula): (Term & { tag: "app" }) | undefined => {
    switch (formula.tag) {
      case "eq": return sameTest(formula.left) ?? sameTest(formula.right);
      case "pred": for (const item of formula.args) { const inner = sameTest(item); if (inner) return inner; } return undefined;
      case "bottom": case "forall": case "exists": return undefined;
      default: return firstIn(formula.left) ?? firstIn(formula.right);
    }
  };
  const side = (truth: boolean): { goal: Formula; lift: (proof: Proof) => Proof } => {
    const steps: { motive: Formula; variable: string; equation: Proof }[] = [];
    let goal = current.goal;
    for (let count = 0; count < 64; count += 1) {
      const occurrence = firstIn(goal);
      if (!occurrence) break;
      const variable = freshSurfaceVariable("__branch", new Set([...freeFormulaVariables(goal)]));
      steps.push({ motive: replaceTermInFormula(goal, occurrence, v(variable)), variable,
        equation: equation(truth, occurrence.args[1]!, occurrence.args[2]!) });
      goal = replaceTermInFormula(goal, occurrence, truth ? occurrence.args[1]! : occurrence.args[2]!);
    }
    return { goal, lift: proof => steps.reduceRight((inner, step) =>
      eqElim(step.equation, step.variable, step.motive, inner, true), proof) };
  };
  return { condition, yes: side(true), no: side(false) };
}

/** A formula with every occurrence of a term replaced. */
export function replaceTermInFormula(formula: Formula, source: Term, target: Term): Formula {
  const term = (item: Term): Term => termEquals(item, source) ? target : item.tag === "app" ? app(item.fn, ...item.args.map(term)) : item;
  switch (formula.tag) {
    case "bottom": return formula;
    case "eq": return eq(term(formula.left), term(formula.right));
    case "pred": return pred(formula.pred, ...formula.args.map(term));
    case "forall": case "exists":
      return freeTermVariables(source).has(formula.variable) ? formula : { ...formula, body: replaceTermInFormula(formula.body, source, target) };
    default: return { ...formula, left: replaceTermInFormula(formula.left, source, target), right: replaceTermInFormula(formula.right, source, target) };
  }
}

/**
 * The set {z ∈ {∅} | P} for a condition P that no membership test spells,
 * defined once per condition as a separation over the free variables of P.
 * ∅ belongs to it exactly when P holds. Calls of the function being
 * defined are abstracted to parameters and passed in, so P may mention the
 * recursion. The registry keeps P for split and for printing.
 */
export function conditionSet(kernel: Kernel, scope: SurfaceScope, line: number, formula: Formula, singleton: string): Term {
  const calls: Term[] = [];
  const names: string[] = [];
  const taken = new Set([...freeFormulaVariables(formula), ...boundFormulaVariables(formula)]);
  // Variables bound inside the condition, which a recursive call may not
  // mention: the call is passed in from outside, where they do not exist.
  const bound: string[] = [];
  const abstractTerm = (term: Term): Term => {
    if (term.tag !== "app") return term;
    if (scope.pendingFunction && term.fn === scope.pendingFunction) {
      const escaping = [...freeTermVariables(term)].filter(item => bound.includes(item));
      if (escaping.length) {
        throw new SurfaceError(line, `a recursive call in the condition of if … then … else … cannot depend on ${escaping.join(", ")}, ` +
          "which the condition binds; the call is evaluated outside the condition, on a structurally smaller argument");
      }
      const index = calls.findIndex(item => termEquals(item, term));
      if (index >= 0) return v(names[index]!);
      let name = `value${calls.length + 1}`;
      while (taken.has(name)) name += "'";
      taken.add(name);
      calls.push(term);
      names.push(name);
      return v(name);
    }
    return app(term.fn, ...term.args.map(abstractTerm));
  };
  const abstractFormula = (item: Formula): Formula => {
    switch (item.tag) {
      case "bottom": return item;
      case "eq": return eq(abstractTerm(item.left), abstractTerm(item.right));
      case "pred": return pred(item.pred, ...item.args.map(abstractTerm));
      case "forall": case "exists": {
        bound.push(item.variable);
        try { return { ...item, body: abstractFormula(item.body) }; } finally { bound.pop(); }
      }
      default: return { ...item, left: abstractFormula(item.left), right: abstractFormula(item.right) };
    }
  };
  const body = abstractFormula(formula);
  const parameters = [...freeFormulaVariables(body)].sort();
  let element = "z";
  while (taken.has(element)) element += "'";
  const owner = scope.pendingFunction ? shortName(scope.pendingFunction) : "if";
  const base = qualifyDeclaration(`${owner}.condition`, scope);
  let name = base;
  for (let count = 2; kernel.functions.has(name) || kernel.definitions.has(name) || kernel.theorems.has(name); count += 1) name = `${base}${count}`;
  kernel.defineSubset(name, parameters, element, app(singleton, app("empty")), body);
  registerConditionDisplay(name, parameters, body);
  // Two laws for simp: the test is true when P holds, and false when it
  // fails, so simp reads the if from P or ¬P in context.
  const environment = surfaceEnvironments.get(kernel);
  const theoremNamed = (short: string): string | undefined => resolveOptional(short, scope, candidate => kernel.theorems.has(candidate));
  const memberTrue = theoremNamed("ifThenElse.mem_true"), memberFalse = theoremNamed("ifThenElse.mem_false");
  const singletonLaw = theoremNamed("singleton.membership");
  if (environment && memberTrue && memberFalse && singletonLaw) {
    const values = parameters.map(parameter => v(parameter));
    const setTerm = app(name, ...values);
    const empty = app("empty");
    const membership = at(definition(name, "membership"), ...values, empty);
    const member = pred("in", empty, setTerm);
    const inSingleton = impElim(iffElimRight(at(theorem(singletonLaw), empty, empty)), refl(empty));
    const holds = impIntro(body, impElim(at(theorem(memberTrue), setTerm, empty),
      impElim(iffElimRight(membership), andIntro(inSingleton, assume(body)))));
    const fails = impIntro(not(body), impElim(at(theorem(memberFalse), setTerm, empty),
      impIntro(member, impElim(assume(not(body)), andElimRight(impElim(iffElimLeft(membership), assume(member)))))));
    for (const [suffix, proof] of [["holds", holds], ["fails", fails]] as const) {
      const closed = parameters.reduceRight<Proof>((inner, parameter) => forallIntro(parameter, inner), proof);
      const lawName = `${name}.${suffix}`;
      kernel.addTheorem(lawName, kernel.checkProof(closed, []), closed);
      environment.signatures.set(lawName, {
        kind: "theorem", parameters: parameters.map(parameter => ({ name: parameter, type: "Set" })), requirementCount: 1,
      });
      scope.resolution?.register(lawName, scope.moduleName);
      environment.registrations.push({
        form: "simp", predicate: lawName, arity: 0, rules: [theorem(lawName)], ...(scope.moduleName ? { module: scope.moduleName } : {}),
      });
    }
  }
  return app(name, ...parameters.map(parameter => {
    const index = names.indexOf(parameter);
    return index >= 0 ? calls[index]! : v(parameter);
  }));
}

/**
 * positivity: a proof of 0 < e, 0 ≤ e, or e ≠ 0 for a real e, built along
 * the shape of e with the sign laws of Grace.Cumulus.Real.Positivity. A sum
 * is positive when one side is and the other is nonnegative, a product or
 * a quotient of positives is positive, a square, an absolute value, or an
 * even power is nonnegative, and exp is positive; a leaf, a variable or a
 * numeral, takes its sign from a fact in context or from linarith.
 */
export function provePositivity(
  kernel: Kernel, scope: SurfaceScope, line: SourceLine,
  current: { readonly goal: Formula; readonly assumptions: readonly Formula[]; readonly locals: ReadonlyMap<string, LocalProof>; readonly variables: Set<string> },
  visibility: ScopeVisibility | undefined,
): Proof | undefined {
  const fn = (name: string): string | undefined => resolveOptional(name, scope, candidate => kernel.functions.has(candidate));
  const lessName = fn("realLess"), leName = fn("realLe"), zeroName = fn("realZero");
  const call2 = fn("call2") ?? [...kernel.functions.keys()].find(candidate => candidate.endsWith(".Algebra.call2"));
  const realPredicate = resolveOptional("Real", scope, candidate => kernel.predicates.get(candidate) === 1);
  if (!lessName || !leName || !zeroName || !call2 || !realPredicate) return undefined;
  const lawName = (name: string): string | undefined => resolveOptional(`positivity.${name}`, scope, candidate => kernel.theorems.has(candidate));
  if (!lawName("weaken")) throw new SurfaceError(line.number, "positivity needs its sign laws: import Grace.Cumulus.Real.Positivity");
  const zero = app(zeroName);
  const strict = (term: Term): Formula => pred("relates", app(lessName), zero, term);
  const weak = (term: Term): Formula => pred("relates", app(leName), zero, term);
  const facts = [...current.locals.values()];
  const factProofs = facts.map(item => item.proof);
  const graph = (name: string): string | undefined => fn(name);
  const [addGraph, mulGraph, divGraph] = [graph("realAdd"), graph("realMul"), graph("realDiv")];
  const [powName, absName, sqrtName, invName, expGraph] = [fn("realPow"), fn("abs"), fn("realSqrt"), fn("realInvValue"), fn("realExp")];
  // √x is sqrt(x), the notation's function over realSqrt.
  const rootName = resolveOptional("sqrt", scope, candidate => kernel.functions.get(candidate) === 1 && candidate.endsWith(".Real.Sqrt.sqrt"));
  const minName = resolveOptional("min", scope, candidate => kernel.functions.get(candidate) === 2 && candidate.endsWith(".Real.MinMax.min"));
  const maxName = resolveOptional("max", scope, candidate => kernel.functions.get(candidate) === 2 && candidate.endsWith(".Real.MinMax.max"));
  // A law applied to terms, its Real guards proved by typing and its
  // premises given.
  const law = (name: string, terms: readonly Term[], premises: readonly Proof[]): Proof | undefined => {
    const resolved = lawName(name);
    if (!resolved) return undefined;
    try {
      let proof: Proof = at(theorem(resolved), ...terms);
      let remaining = [...premises];
      for (let step = 0; step < 8; step += 1) {
        const formula = kernel.checkProof(proof, current.assumptions);
        if (formula.tag !== "imp") break;
        const guard = formula.left;
        if (guard.tag === "pred" && guard.args.length === 1 && guard.pred === realPredicate) {
          const evidence = proveRefinement(kernel, guard.args[0]!, guard.pred, [], current.assumptions, factProofs, visibility);
          if (!evidence) return undefined;
          proof = impElim(proof, evidence);
          continue;
        }
        // With the premises given, an implication left is the conclusion,
        // as A ≠ 0 is.
        const next = remaining.shift();
        if (!next) break;
        proof = impElim(proof, next);
      }
      return proof;
    } catch { return undefined; }
  };
  const fromContext = (formula: Formula): Proof | undefined =>
    facts.find(item => formulaEquals(item.formula, formula))?.proof ??
    (current.assumptions.some(item => formulaEquals(item, formula)) ? assume(formula) : undefined);
  const byLinarith = (formula: Formula): Proof | undefined => {
    try {
      const lines = [{ number: line.number, text: "linarith", indent: line.indent + 2 }].flatMap(splitTacticLine);
      return elaborateTacticTheorem(kernel, "", [], [], [], formula, lines, scope,
        { assumptions: current.assumptions, locals: new Map(current.locals), variables: current.variables })?.proof;
    } catch { return undefined; }
  };
  const memo = new Map<string, Proof | null>();
  const sign = (term: Term, positive: boolean, depth = 0): Proof | undefined => {
    const key = `${positive ? "+" : "0"}${termCanonical(term)}`;
    if (memo.has(key)) return memo.get(key) ?? undefined;
    memo.set(key, null);
    const result = signOf(term, positive, depth);
    memo.set(key, result ?? null);
    return result;
  };
  const signOf = (term: Term, positive: boolean, depth: number): Proof | undefined => {
    if (depth > 24) return undefined;
    const known = fromContext(positive ? strict(term) : weak(term));
    if (known) return known;
    if (!positive) {
      const strictProof = fromContext(strict(term));
      if (strictProof) return law("weaken", [term], [strictProof]);
    }
    const binary = term.tag === "app" && term.fn === call2 && term.args.length === 3 && term.args[0]!.tag === "app"
      ? { op: (term.args[0] as Term & { tag: "app" }).fn, left: term.args[1]!, right: term.args[2]! } : undefined;
    let built: Proof | undefined;
    if (binary && binary.op === addGraph) {
      const { left, right } = binary;
      built = positive
        ? (() => {
            const lp = sign(left, true, depth + 1), rn = lp && sign(right, false, depth + 1);
            if (lp && rn) return law("add_pos_nonneg", [left, right], [lp, rn]);
            const ln = sign(left, false, depth + 1), rp = ln && sign(right, true, depth + 1);
            return ln && rp ? law("add_nonneg_pos", [left, right], [ln, rp]) : undefined;
          })()
        : (() => {
            const ln = sign(left, false, depth + 1), rn = ln && sign(right, false, depth + 1);
            return ln && rn ? law("add_nonneg_nonneg", [left, right], [ln, rn]) : undefined;
          })();
    } else if (binary && binary.op === mulGraph) {
      const { left, right } = binary;
      if (!positive && termEquals(left, right)) built = law("square", [left], []);
      if (!built) {
        const lp = sign(left, positive, depth + 1), rp = lp && sign(right, positive, depth + 1);
        built = lp && rp ? law(positive ? "mul_pos_pos" : "mul_nonneg_nonneg", [left, right], [lp, rp]) : undefined;
      }
    } else if (binary && binary.op === divGraph) {
      const { left, right } = binary;
      const rp = sign(right, true, depth + 1), lp = rp && sign(left, positive, depth + 1);
      built = rp && lp ? law(positive ? "div_pos_pos" : "div_nonneg_pos", [left, right], [lp, rp]) : undefined;
    } else if (term.tag === "app" && term.fn === powName && term.args.length === 2 && !positive) {
      // A square is nonnegative whatever its base; another power needs a
      // nonnegative base.
      built = naturalValue(term.args[1]!) === 2n ? law("pow_two", [term.args[0]!], []) : undefined;
      if (!built) {
        const base = sign(term.args[0]!, false, depth + 1);
        built = base ? law("pow_nonneg", [term.args[0]!, term.args[1]!], [base]) : undefined;
      }
    } else if (term.tag === "app" && term.fn === absName && !positive) {
      built = law("abs", [term.args[0]!], []);
    } else if (term.tag === "app" && term.fn === minName && term.args.length === 2) {
      const [left, right] = term.args as [Term, Term];
      const lp = sign(left, positive, depth + 1), rp = lp && sign(right, positive, depth + 1);
      built = lp && rp ? law(positive ? "min_pos" : "min_nonneg", [left, right], [lp, rp]) : undefined;
    } else if (term.tag === "app" && term.fn === maxName && term.args.length === 2) {
      const [left, right] = term.args as [Term, Term];
      const lp = sign(left, positive, depth + 1);
      built = lp ? law(positive ? "max_pos_left" : "max_nonneg_left", [left, right], [lp]) : undefined;
      if (!built) {
        const rp = sign(right, positive, depth + 1);
        // max(a, b) = max(b, a) is not needed: max(a, b) ≥ b, so linarith
        // closes it from the right side's sign.
        built = rp ? byLinarith(positive ? strict(term) : weak(term)) : undefined;
      }
    } else if (term.tag === "app" && rootName && term.fn === rootName && !positive) {
      const inner = sign(term.args[0]!, false, depth + 1);
      built = inner ? law("root", [term.args[0]!], [inner]) : undefined;
    } else if (term.tag === "app" && term.fn === sqrtName && !positive) {
      const inner = sign(term.args[0]!, false, depth + 1);
      built = inner ? law("sqrt", [term.args[0]!], [inner]) : undefined;
    } else if (term.tag === "app" && term.fn === invName && positive) {
      const inner = sign(term.args[0]!, true, depth + 1);
      built = inner ? law("inv_pos", [term.args[0]!], [inner]) : undefined;
    } else if (term.tag === "app" && term.fn === "apply" && term.args.length === 2 && expGraph &&
        termEquals(term.args[0]!, app(expGraph))) {
      built = law("exp", [term.args[1]!], []);
      if (built && !positive) built = law("weaken", [term], [built]);
    }
    if (built) return built;
    // A nonnegative goal also follows from a positive one.
    if (!positive) {
      const strictProof = signOf(term, true, depth + 1);
      if (strictProof) return law("weaken", [term], [strictProof]);
    }
    return byLinarith(positive ? strict(term) : weak(term));
  };
  const goal = current.goal;
  if (goal.tag === "pred" && goal.pred === "relates" && goal.args.length === 3 && termEquals(goal.args[1]!, zero)) {
    if (termEquals(goal.args[0]!, app(lessName))) return sign(goal.args[2]!, true);
    if (termEquals(goal.args[0]!, app(leName))) return sign(goal.args[2]!, false);
  }
  if (goal.tag === "imp" && goal.right.tag === "bottom" && goal.left.tag === "eq" && termEquals(goal.left.right, zero)) {
    const positiveProof = sign(goal.left.left, true);
    return positiveProof ? law("nonzero", [goal.left.left], [positiveProof]) : undefined;
  }
  return undefined;
}

/** The index of the parenthesis that closes the one opening the text, or -1. */
export function matchingParenthesis(text: string): number {
  let depth = 0;
  for (let index = 0; index < text.length; index += 1) {
    if (text[index] === "(") depth += 1;
    else if (text[index] === ")") { depth -= 1; if (depth === 0) return index; }
  }
  return -1;
}

/**
 * `if c then a else b` as a term, whole or in parentheses: the Boolean
 * choice on the membership test that c is. x ≤ y is x ∈ succ(y), x < y is
 * x ∈ y, x = y is x ∈ {y}, and x ∈ S is itself; ¬c swaps the branches, and
 * c ∧ d and c ∨ d nest. split proves a goal with such a term by cases on c.
 */
export function conditionalTerm(text: string, kernel: Kernel, variables: ReadonlySet<string>, line: number, scope: SurfaceScope): Term | undefined {
  let source = text.trim();
  while (source.startsWith("(") && source.endsWith(")") && matchingParenthesis(source) === source.length - 1) source = source.slice(1, -1).trim();
  if (!/^if\s/u.test(source)) return undefined;
  const thenAt = findTopLevelWord(source, "then");
  const elseAt = thenAt < 0 ? -1 : findTopLevelWord(source.slice(thenAt + 4), "else");
  if (thenAt < 0 || elseAt < 0) throw new SurfaceError(line, "a conditional term is written if c then a else b");
  const conditionText = source.slice(2, thenAt).trim();
  const yes = parseTerm(source.slice(thenAt + 4, thenAt + 4 + elseAt), kernel, variables, line, scope);
  const no = parseTerm(source.slice(thenAt + 4 + elseAt + 4), kernel, variables, line, scope);
  // A condition that is not a formula is a Boolean term, if t then a else b
  // for t in Bool, and the choice is on t itself.
  let condition: Formula;
  try { condition = parseFormula(conditionText, kernel, variables, line, scope); }
  catch (formulaError) {
    const choiceName = resolveOptional("boolChoice", scope, candidate => kernel.functions.get(candidate) === 3);
    let booleanTerm: Term;
    try { booleanTerm = parseTerm(conditionText, kernel, variables, line, scope); } catch { throw formulaError; }
    if (!choiceName) throw new SurfaceError(line, "if … then … else … needs its laws: import Grace.Cumulus.List.IfThenElse");
    return app(choiceName, booleanTerm, yes, no);
  }
  const fn = (name: string, arity: number): string | undefined =>
    resolveOptional(name, scope, candidate => kernel.functions.get(candidate) === arity);
  const choice = fn("boolChoice", 3), test = fn("memberTest", 2), singleton = fn("singleton", 1) ?? fn("Set.singleton", 1);
  if (!choice || !test) throw new SurfaceError(line, "if … then … else … needs its laws: import Grace.Cumulus.List.IfThenElse");
  const lessEqual = resolveOptional("LessEqual", scope, candidate => kernel.predicates.get(candidate) === 2);
  const less = resolveOptional("Less", scope, candidate => kernel.predicates.get(candidate) === 2);
  const build = (formula: Formula, a: Term, b: Term): Term => {
    if (formula.tag === "imp" && formula.right.tag === "bottom") return build(formula.left, b, a);
    if (formula.tag === "and") return build(formula.left, build(formula.right, a, b), b);
    if (formula.tag === "or") return build(formula.left, a, build(formula.right, a, b));
    if (formula.tag === "pred" && formula.pred === "in" && formula.args.length === 2) return app(choice, app(test, formula.args[1]!, formula.args[0]!), a, b);
    if (formula.tag === "pred" && formula.pred === lessEqual) return app(choice, app(test, app("succ", formula.args[1]!), formula.args[0]!), a, b);
    if (formula.tag === "pred" && formula.pred === less) return app(choice, app(test, formula.args[1]!, formula.args[0]!), a, b);
    // t = true for a Boolean t is the choice on t itself, as a constructor
    // test C.is(p) = true is, so it computes and split reads it back.
    const truth = resolveOptional("Bool.true", scope, candidate => kernel.functions.get(candidate) === 0);
    if (formula.tag === "eq" && truth && formula.right.tag === "app" && formula.right.fn === truth && !formula.right.args.length) {
      return app(choice, formula.left, a, b);
    }
    if (formula.tag === "eq" && singleton) return app(choice, app(test, app(singleton, formula.right), formula.left), a, b);
    // Any other proposition P is the membership of ∅ in {z ∈ {∅} | P}, a
    // set defined here over the free variables of P; a call of the
    // function being defined inside P is passed in as a value.
    if (!singleton) throw new SurfaceError(line, "if … then … else … on a proposition needs {∅}: import Grace.Cumulus.Set");
    return app(choice, app(test, conditionSet(kernel, scope, line, formula, singleton), app("empty")), a, b);
  };
  return build(condition, yes, no);
}
