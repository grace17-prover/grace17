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
import { surfaceEnvironments, surfaceState } from "./state.ts";
import { applicationProjections, classReport, notationReport } from "./environment-index.ts";
import type { SourceLine } from "./syntax.ts";
import { boundFormulaVariables } from "./structures.ts";
import { registrationTables } from "./registrations.ts";
import { shortName } from "./theorems.ts";
import type { LocalProof } from "./theorems.ts";
import { formulaMentionsSymbol } from "./tactic-engine.ts";
import type { UnfoldTransport } from "./tactic-engine.ts";
import { resolveProof } from "./proof-expressions.ts";
import { prepareCommutativeRing } from "./ring.ts";
import { scopeVisibility, visibleDeclaration, visibleInstanceNames } from "./resolution.ts";
import { displayCarriers, displayPredicates, freshSurfaceVariable, predicateSoftGuardCount } from "./binders.ts";
import { constructorClash } from "./sorts.ts";
import { displayApplications, displayFunctions, displayOperations } from "./hypothesis-notation.ts";
import { NATURAL_ADDITION } from "./term-parser.ts";

/**
 * Unfold every instance of a definition in `formula`: under every
 * connective and relation and inside arguments, the instances a rewrite
 * reaches first, then those under a ∀ or ∃ whose bound variable they
 * mention, by descending into the binder with its variable free and
 * closing the binder again. `rules` are the definition's equivalence or
 * its defining equations. Local facts serve only to discharge a rule's
 * premises and never rewrite, so the unfolding depends on the definition
 * alone and not on which equalities happen to be in context. Undefined
 * when nothing unfolds.
 */
export function unfoldThroughout(
  kernel: Kernel, formula: Formula, rules: readonly Proof[],
  assumptions: readonly Formula[], facts: readonly Proof[],
  visibility: ScopeVisibility | undefined, taken: ReadonlySet<string>,
  limit = 256,
): UnfoldTransport | undefined {
  let remaining = limit;
  const identity = (item: Formula): UnfoldTransport =>
    ({ formula: item, forward: proof => proof, backward: proof => proof });
  const compose = (
    outer: UnfoldTransport | undefined, inner: UnfoldTransport | undefined,
  ): UnfoldTransport | undefined =>
    !inner ? outer : !outer ? inner : {
      formula: inner.formula,
      forward: proof => inner.forward(outer.forward(proof)),
      backward: proof => outer.backward(inner.backward(proof)),
    };
  const reserved = new Set(taken);
  assumptions.forEach(item =>
    freeFormulaVariables(item).forEach(name => reserved.add(name)));
  // One instance, read both ways: the goal rewrite carries a proof of the
  // unfolding back, and the same rewrite of the formula taken as a
  // hypothesis, discharged by implication introduction, carries a proof
  // forward. Both select the first instance a rewrite reaches, so they
  // agree; a disagreement is treated as no unfolding.
  const once = (current: Formula, rule: Proof): UnfoldTransport | undefined => {
    let asGoal: GoalRewrite;
    let asFact: ReturnType<typeof rewriteFact>;
    try {
      asGoal = rewriteGoal(kernel, current, rule, assumptions, facts,
        false, true, undefined, visibility);
      asFact = rewriteFact(kernel, assume(current), rule,
        [...assumptions, current], facts, false, true, undefined, visibility);
    } catch { return undefined; }
    if (formulaEquals(asGoal.goal, current) ||
        !formulaEquals(asFact.formula, asGoal.goal)) return undefined;
    return { formula: asGoal.goal, backward: asGoal.lift,
      forward: proof => impElim(impIntro(current, asFact.proof), proof) };
  };
  // Every instance a rewrite reaches, each rule in turn, to a fixed point;
  // a round opens one instance at all its occurrences, so the bound is on
  // distinct instances, well above any formula met in practice.
  const flat = (start: Formula): UnfoldTransport | undefined => {
    let result: UnfoldTransport | undefined;
    for (let round = 0; round < 256 && remaining > 0; round += 1) {
      const current = result?.formula ?? start;
      let step: UnfoldTransport | undefined;
      for (const rule of rules) {
        step = once(current, rule);
        if (step) break;
      }
      if (!step) break;
      remaining -= 1;
      result = compose(result, step);
    }
    return result;
  };
  // The proof a transport carries is applied outside every assumption the
  // transport opens: it is built over the formula assumed, then applied to
  // the given proof. A proof from an earlier transport, which generalizes
  // the same internal binder names, is never checked inside this one's
  // assumptions about them.
  const hoisted = (from: Formula, transport: UnfoldTransport | undefined): UnfoldTransport | undefined => transport && {
    formula: transport.formula,
    forward: proof => impElim(impIntro(from, transport.forward(assume(from))), proof),
    backward: proof => impElim(impIntro(transport.formula, transport.backward(assume(transport.formula))), proof),
  };
  const descend = (item: Formula): UnfoldTransport | undefined => {
    const level = flat(item);
    return compose(level, under(level?.formula ?? item));
  };
  const descendHoisted = (item: Formula): UnfoldTransport | undefined => hoisted(item, descend(item));
  const under = (item: Formula): UnfoldTransport | undefined => {
    switch (item.tag) {
      case "forall":
      case "exists": {
        // The binder is opened on an internal name, which no later step
        // can introduce into the context, so the proofs built here check
        // wherever the fact is used; the result shows the bound name.
        const bound = item.variable;
        const variable = freshSurfaceVariable(`__${bound}`, new Set([...reserved, ...freeFormulaVariables(item)]));
        const body = substituteFormula(item.body, bound, v(variable));
        reserved.add(variable);
        const inner = descend(body);
        if (!inner) return undefined;
        const x = v(variable);
        const shown = freeFormulaVariables(inner.formula).has(bound)
          ? variable : bound;
        const presented = shown === variable ? inner.formula : substituteFormula(inner.formula, variable, v(bound));
        if (item.tag === "forall") {
          return { formula: forall(shown, presented),
            forward: proof => forallIntro(variable, inner.forward(forallElim(proof, x))),
            backward: proof => forallIntro(variable, inner.backward(forallElim(proof, x))) };
        }
        return { formula: exists(shown, presented),
          forward: proof => existsElim(proof, variable,
            existsIntro(shown, presented, x, inner.forward(assume(body)))),
          backward: proof => existsElim(proof, variable,
            existsIntro(bound, item.body, x, inner.backward(assume(inner.formula)))) };
      }
      case "and":
      case "or":
      case "imp":
      case "iff": {
        const left = descend(item.left);
        const right = descend(item.right);
        if (!left && !right) return undefined;
        const l = left ?? identity(item.left);
        const r = right ?? identity(item.right);
        const opened: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }> =
          { tag: item.tag, left: l.formula, right: r.formula };
        // Each direction is the same construction with the two formulas
        // exchanged: `from` is proved, `to` is wanted, and the sides cross
        // by `fl`/`fr` (the way of travel) and `bl`/`br` (the way back).
        const direction = (
          from: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }>,
          to: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }>,
          fl: (proof: Proof) => Proof, fr: (proof: Proof) => Proof,
          bl: (proof: Proof) => Proof, br: (proof: Proof) => Proof,
        ) => (proof: Proof): Proof => {
          switch (item.tag) {
            case "and": return andIntro(fl(andElimLeft(proof)), fr(andElimRight(proof)));
            case "or": return orElim(proof,
              orIntroLeft(fl(assume(from.left)), to.right),
              orIntroRight(to.left, fr(assume(from.right))));
            case "imp": return impIntro(to.left, fr(impElim(proof, bl(assume(to.left)))));
            default: return iffIntro(
              impIntro(to.left, fr(impElim(iffElimLeft(proof), bl(assume(to.left))))),
              impIntro(to.right, fl(impElim(iffElimRight(proof), br(assume(to.right))))));
          }
        };
        return { formula: opened,
          forward: direction(item, opened, l.forward, r.forward, l.backward, r.backward),
          backward: direction(opened, item, l.backward, r.backward, l.forward, r.forward) };
      }
      default:
        return undefined;
    }
  };
  return descendHoisted(formula);
}

/**
 * The equations a definition unfolds by: a definition by cases has one per
 * case under `equation.*`; any other rule stands alone.
 */
export function definitionEquations(kernel: Kernel, rule: Proof): readonly Proof[] {
  if (rule.rule !== "definition") return [rule];
  const record = kernel.definitions.get(rule.name);
  const cases = [...(record?.properties.keys() ?? [])]
    .filter(key => key.startsWith("equation.")).sort();
  return cases.length ? cases.map(property => definition(rule.name, property)) : [rule];
}

/**
 * A fact with every predicate definition among `rules` opened wherever the
 * fact mentions it, as `unfold` opens it. `simp` reaches a fact's outer
 * proposition with an equivalence; a definition named among its rules is
 * meant to be opened at depth too.
 */
export function unfoldNamedPredicates(
  kernel: Kernel, fact: LocalProof, rules: readonly Proof[],
  assumptions: readonly Formula[], facts: readonly Proof[],
  visibility: ScopeVisibility | undefined, taken: ReadonlySet<string>,
): LocalProof {
  let result = fact;
  for (const rule of rules) {
    if (!openingRule(kernel, rule, assumptions)) continue;
    const opened = unfoldThroughout(kernel, result.formula, [rule],
      assumptions, facts, visibility, taken);
    if (opened) result = { formula: opened.formula, proof: opened.forward(result.proof) };
  }
  return result;
}

/**
 * Whether a rule opens instances as a definition does: a predicate or
 * set-builder definition, or an equivalence such as a membership
 * characterization whose right side does not mention the symbol its left
 * side characterizes, so that opening every instance terminates.
 */
export function openingRule(kernel: Kernel, rule: Proof, assumptions: readonly Formula[]): boolean {
  if (rule.rule === "definition") {
    return ["predicate", "separation"].includes(kernel.definitions.get(rule.name)?.kind ?? "");
  }
  let schema: Formula;
  try { schema = kernel.checkProof(rule, assumptions); } catch { return false; }
  while (schema.tag === "forall") schema = schema.body;
  if (schema.tag !== "iff" || schema.left.tag !== "pred") return false;
  const characterized = schema.left.pred === "in" && schema.left.args[1]?.tag === "app"
    ? schema.left.args[1].fn : schema.left.pred;
  return !formulaMentionsSymbol(schema.right, characterized);
}

/**
 * The hint appended when `unfold` finds nothing for a set-builder
 * definition `f`: its definition is its membership characterization, so
 * only `x ∈ f(…)` instances open, and a formula that mentions `f(…)` only
 * as a set, on a side of `=` or `⊆`, is reasoned about through `ext`.
 */
export function setBuilderUnfoldHint(kernel: Kernel, rule: Proof, written: string, formula: Formula): string {
  if (rule.rule !== "definition" || kernel.definitions.get(rule.name)?.kind !== "separation") return "";
  if (!formulaMentionsSymbol(formula, rule.name)) return "";
  return `; ${written} is a set-builder; unfold opens x ∈ ${written}(…) instances, ` +
    `use ext to reason about ${written}(…) as a set`;
}

/**
 * A rule stating a negation, `∀ x, ¬ P(x)` such as the empty-set law
 * `x ∉ ∅`, read as the equivalence `P(x) ↔ ⊥`, so that simplification
 * rewrites the atom wherever it occurs rather than only refuting it at the
 * head. Rules of any other shape give nothing.
 */
export function negatedRuleAsEquivalence(kernel: Kernel, rule: Proof, assumptions: readonly Formula[]): Proof | undefined {
  let schema: Formula;
  try { schema = kernel.checkProof(rule, assumptions); } catch { return undefined; }
  const variables: string[] = [];
  while (schema.tag === "forall") { variables.push(schema.variable); schema = schema.body; }
  if (schema.tag !== "imp" || schema.right.tag !== "bottom" || schema.left.tag === "imp") return undefined;
  // The equivalence is stated over internal variable names, which no
  // source can write, so it generalizes in every context the search
  // extends while the rule is in use.
  const taken = new Set<string>();
  assumptions.forEach(item => freeFormulaVariables(item).forEach(name => taken.add(name)));
  const fresh = variables.map(name => {
    const chosen = freshSurfaceVariable(`__${name}`, taken);
    taken.add(chosen);
    return chosen;
  });
  let atom = schema.left;
  variables.forEach((name, index) => { atom = substituteFormula(atom, name, v(fresh[index]!)); });
  const instance = fresh.length ? at(rule, ...fresh.map(name => v(name))) : rule;
  let proof: Proof = iffIntro(
    impIntro(atom, impElim(instance, assume(atom))),
    impIntro(bottom, falseElim(atom, assume(bottom))));
  for (const name of [...fresh].reverse()) proof = forallIntro(name, proof);
  return proof;
}

/** `rules` with the equivalence form of every negation rule among them added. */
export function withNegationEquivalences(kernel: Kernel, rules: readonly Proof[], assumptions: readonly Formula[]): Proof[] {
  return rules.flatMap(rule => {
    const equivalence = negatedRuleAsEquivalence(kernel, rule, assumptions);
    return equivalence ? [rule, equivalence] : [rule];
  });
}

/**
 * Absorb `⊥` under the connectives of a formula: `⊥ ∧ P` and `P ∧ ⊥` are
 * `⊥`, `⊥ ∨ P` and `P ∨ ⊥` are `P`, and `P ↔ ⊥` and `⊥ ↔ P` are `¬P`.
 * Children are reduced first. Undefined when nothing changes.
 */
export function absorbBottom(formula: Formula): UnfoldTransport | undefined {
  const identity = (item: Formula): UnfoldTransport =>
    ({ formula: item, forward: proof => proof, backward: proof => proof });
  const compose = (outer: UnfoldTransport | undefined, inner: UnfoldTransport | undefined): UnfoldTransport | undefined =>
    !inner ? outer : !outer ? inner : {
      formula: inner.formula,
      forward: proof => inner.forward(outer.forward(proof)),
      backward: proof => outer.backward(inner.backward(proof)),
    };
  // One law at the root of `item`, whose sides are already reduced.
  const law = (item: Formula): UnfoldTransport | undefined => {
    if (item.tag !== "and" && item.tag !== "or" && item.tag !== "iff") return undefined;
    const { left, right } = item;
    const leftFalse = left.tag === "bottom";
    const rightFalse = right.tag === "bottom";
    if (!leftFalse && !rightFalse) return undefined;
    const other = leftFalse ? right : left;
    switch (item.tag) {
      case "and": return { formula: bottom,
        forward: proof => leftFalse ? andElimLeft(proof) : andElimRight(proof),
        backward: proof => falseElim(item, proof) };
      case "or": return { formula: other,
        forward: proof => leftFalse
          ? orElim(proof, falseElim(other, assume(bottom)), assume(other))
          : orElim(proof, assume(other), falseElim(other, assume(bottom))),
        backward: proof => leftFalse ? orIntroRight(bottom, proof) : orIntroLeft(proof, bottom) };
      default: return { formula: not(other),
        forward: proof => leftFalse ? iffElimRight(proof) : iffElimLeft(proof),
        backward: proof => leftFalse
          ? iffIntro(impIntro(bottom, falseElim(other, assume(bottom))), proof)
          : iffIntro(proof, impIntro(bottom, falseElim(other, assume(bottom)))) };
    }
  };
  const descend = (item: Formula): UnfoldTransport | undefined => {
    if (item.tag !== "and" && item.tag !== "or" && item.tag !== "iff" && item.tag !== "imp") return undefined;
    const left = descend(item.left);
    const right = descend(item.right);
    let level: UnfoldTransport | undefined;
    if (left || right) {
      const l = left ?? identity(item.left);
      const r = right ?? identity(item.right);
      const opened: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }> =
        { tag: item.tag, left: l.formula, right: r.formula };
      const direction = (
        from: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }>,
        to: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }>,
        fl: (proof: Proof) => Proof, fr: (proof: Proof) => Proof,
        bl: (proof: Proof) => Proof, br: (proof: Proof) => Proof,
      ) => (proof: Proof): Proof => {
        switch (item.tag) {
          case "and": return andIntro(fl(andElimLeft(proof)), fr(andElimRight(proof)));
          case "or": return orElim(proof,
            orIntroLeft(fl(assume(from.left)), to.right),
            orIntroRight(to.left, fr(assume(from.right))));
          case "imp": return impIntro(to.left, fr(impElim(proof, bl(assume(to.left)))));
          default: return iffIntro(
            impIntro(to.left, fr(impElim(iffElimLeft(proof), bl(assume(to.left))))),
            impIntro(to.right, fl(impElim(iffElimRight(proof), br(assume(to.right))))));
        }
      };
      level = { formula: opened,
        forward: direction(item, opened, l.forward, r.forward, l.backward, r.backward),
        backward: direction(opened, item, l.backward, r.backward, l.forward, r.forward) };
    }
    return compose(level, law(level?.formula ?? item));
  };
  return descend(formula);
}

/** `⊤`, read as `⊥ → ⊥`, with its proof. */
export const truth: Formula = imp(bottom, bottom);
export const truthProof = (): Proof => impIntro(bottom, assume(bottom));
export const isTruth = (formula: Formula): boolean =>
  formula.tag === "imp" && formula.left.tag === "bottom" && formula.right.tag === "bottom";

/**
 * The atoms the facts settle: `P` or `∀ x, P(x)` makes `P` true, `¬P` or
 * `∀ x, ¬P(x)` makes it false; the variables are the schema's own. A fact
 * of any other shape settles nothing.
 */
export interface AtomFact {
  readonly variables: readonly string[];
  readonly atom: Formula;
  readonly positive: boolean;
  readonly proof: Proof;
}
export function atomFacts(kernel: Kernel, facts: readonly Proof[], assumptions: readonly Formula[]): AtomFact[] {
  const result: AtomFact[] = [];
  for (const proof of facts) {
    let schema: Formula;
    try { schema = kernel.checkProof(proof, assumptions); } catch { continue; }
    const variables: string[] = [];
    while (schema.tag === "forall") { variables.push(schema.variable); schema = schema.body; }
    if (schema.tag === "pred" || schema.tag === "eq") {
      result.push({ variables, atom: schema, positive: true, proof });
    } else if (schema.tag === "imp" && schema.right.tag === "bottom" &&
        (schema.left.tag === "pred" || schema.left.tag === "eq")) {
      result.push({ variables, atom: schema.left, positive: false, proof });
    }
  }
  return result;
}

/**
 * Decide what the atoms of a formula settle, and absorb the truth values:
 * an atom a fact among `facts` proves becomes ⊤, one a fact refutes
 * becomes ⊥, `t = t` is ⊤, and a closed equation between numeral
 * expressions is evaluated; then `⊤ ∧ P` is `P`, `⊤ → P` is `P`, `P ↔ ⊤`
 * is `P`, `⊤ ∨ P` is `⊤`, `⊥ → P`, `P → P`, `P ↔ P` and `∀ x, ⊤` are `⊤`,
 * `∃ x, ⊥` is `⊥`, and the laws of `absorbBottom` apply. Binders are
 * entered on internal names, as `unfoldThroughout` enters them, so a
 * quantified fact settles the atoms beneath them too. Undefined when
 * nothing changes.
 */
/** Whether a formula quantifies anywhere. */
export function formulaHasBinder(formula: Formula): boolean {
  switch (formula.tag) {
    case "forall": case "exists": return true;
    case "imp": case "and": case "or": case "iff": return formulaHasBinder(formula.left) || formulaHasBinder(formula.right);
    default: return false;
  }
}

/**
 * The settings of one simp call, `simp (backchain := 2, work := 128,
 * compute := 100000, steps := 40000) [rules]`: recursive relief needs both
 * of its bounds; the evaluation budget and the rewrite budget stand alone.
 */
export function parseSimpSettings(text: string, line: number): {
  readonly backchain?: BackchainOptions; readonly compute?: number; readonly steps?: number;
} {
  const values = new Map<string, number>();
  for (const piece of text.split(",")) {
    const item = /^\s*([a-z]+)\s*:=\s*(\d+)\s*$/u.exec(piece);
    if (!item || !["backchain", "work", "compute", "steps"].includes(item[1]!)) {
      throw new SurfaceError(line, `simp settings are backchain := N, work := N, compute := N, and steps := N, separated by commas; found ${piece.trim()}`);
    }
    if (values.has(item[1]!)) throw new SurfaceError(line, `simp setting ${item[1]} is given twice`);
    values.set(item[1]!, Number(item[2]));
  }
  if (values.has("backchain") !== values.has("work")) {
    throw new SurfaceError(line, "simp (backchain := N, work := N) needs both bounds");
  }
  for (const name of ["compute", "steps"]) {
    const value = values.get(name);
    if (value !== undefined && (!Number.isSafeInteger(value) || value < 1)) throw new SurfaceError(line, `simp (${name} := N) needs a positive integer`);
  }
  return {
    ...(values.has("backchain") ? { backchain: { depth: values.get("backchain")!, work: values.get("work")! } } : {}),
    ...(values.has("compute") ? { compute: values.get("compute")! } : {}),
    ...(values.has("steps") ? { steps: values.get("steps")! } : {}),
  };
}

export function decideTruthValues(
  kernel: Kernel, formula: Formula, facts: readonly Proof[],
  assumptions: readonly Formula[], taken: ReadonlySet<string>, compute?: number,
): UnfoldTransport | undefined {
  const identity = (item: Formula): UnfoldTransport =>
    ({ formula: item, forward: proof => proof, backward: proof => proof });
  const compose = (outer: UnfoldTransport | undefined, inner: UnfoldTransport | undefined): UnfoldTransport | undefined =>
    !inner ? outer : !outer ? inner : {
      formula: inner.formula,
      forward: proof => inner.forward(outer.forward(proof)),
      backward: proof => outer.backward(inner.backward(proof)),
    };
  const atoms = atomFacts(kernel, facts, assumptions);
  const reserved = new Set(taken);
  assumptions.forEach(item => freeFormulaVariables(item).forEach(name => reserved.add(name)));
  const madeTrue = (evidence: () => Proof): UnfoldTransport =>
    ({ formula: truth, forward: () => truthProof(), backward: () => evidence() });
  const madeFalse = (atom: Formula, refutation: () => Proof): UnfoldTransport =>
    ({ formula: bottom, forward: proof => impElim(refutation(), proof), backward: proof => falseElim(atom, proof) });
  // The numeral expressions of a closed equation, evaluated: equal values
  // make it true by computation, distinct values refute it through the
  // distinctness of the literals.
  const evaluated = (atom: Extract<Formula, { tag: "eq" }>): UnfoldTransport | undefined => {
    if (!closedNumeralEquation(atom) || !withinComputeBudget(kernel, atom.left, atom.right, compute)) return undefined;
    const budget = compute ?? DEFAULT_COMPUTE_BUDGET;
    try {
      const left = kernel.evaluate(atom.left, budget);
      const right = kernel.evaluate(atom.right, budget);
      const leftValue = naturalValue(left);
      const rightValue = naturalValue(right);
      if (leftValue === undefined || rightValue === undefined) return undefined;
      if (leftValue === rightValue) {
        const proof = kernel.proveComputation(atom.left, atom.right, budget);
        return madeTrue(() => proof);
      }
      const distinct = proveLiteralDistinctnessGoal(kernel, imp(eq(left, right), bottom));
      if (!distinct) return undefined;
      const refutation = impIntro(atom, impElim(distinct, calc(
        symm(kernel.proveComputation(atom.left, left, budget)), assume(atom), kernel.proveComputation(atom.right, right, budget))));
      return madeFalse(atom, () => refutation);
    } catch { return undefined; }
  };
  const valueOf = (atom: Formula): UnfoldTransport | undefined => {
    if (atom.tag !== "pred" && atom.tag !== "eq") return undefined;
    if (atom.tag === "eq" && termEquals(atom.left, atom.right)) return madeTrue(() => refl(atom.left));
    // Two different constructors are never equal: cons(x, xs) = nil is ⊥.
    if (atom.tag === "eq") {
      const clash = constructorClash(kernel, atom, assume(atom));
      if (clash) return madeFalse(atom, () => impIntro(atom, clash));
    }
    for (const fact of atoms) {
      let instance: Proof;
      if (fact.variables.length === 0) {
        if (!formulaEquals(fact.atom, atom)) continue;
        instance = fact.proof;
      } else {
        const substitution = new Map<string, Term>();
        if (!matchFormula(fact.atom, atom, new Set(fact.variables), substitution) ||
            fact.variables.some(variable => !substitution.has(variable))) continue;
        instance = at(fact.proof, ...fact.variables.map(variable => substitution.get(variable)!));
        let stated: Formula;
        try { stated = kernel.checkProof(instance, assumptions); } catch { continue; }
        if (!formulaEquals(stated, fact.positive ? atom : not(atom))) continue;
      }
      return fact.positive ? madeTrue(() => instance) : madeFalse(atom, () => instance);
    }
    if (atom.tag !== "eq") return undefined;
    const closed = evaluated(atom);
    if (closed) return closed;
    // Distinct closed literals, `0 = 1`, and ordered pairs with a distinct
    // literal coordinate, `(0, e) = (1, k)`, are false in any position.
    const distinct = proveClosedDisequality(kernel, atom.left, atom.right);
    return distinct ? madeFalse(atom, () => distinct) : undefined;
  };
  // One law at the root of `item`, whose parts are already reduced.
  const law = (item: Formula): UnfoldTransport | undefined => {
    switch (item.tag) {
      case "and": case "or": case "iff": case "imp": break;
      case "forall":
        return isTruth(item.body)
          ? { formula: truth, forward: () => truthProof(), backward: () => forallIntro(item.variable, truthProof()) }
          : undefined;
      case "exists":
        return item.body.tag === "bottom"
          ? { formula: bottom, forward: proof => existsElim(proof, item.variable, assume(bottom)),
              backward: proof => falseElim(item, proof) }
          : undefined;
      default: return undefined;
    }
    const { left, right } = item;
    const leftTrue = isTruth(left);
    const rightTrue = isTruth(right);
    switch (item.tag) {
      case "and":
        if (leftTrue) return { formula: right, forward: andElimRight, backward: proof => andIntro(truthProof(), proof) };
        if (rightTrue) return { formula: left, forward: andElimLeft, backward: proof => andIntro(proof, truthProof()) };
        return absorbBottom(item);
      case "or":
        if (leftTrue) return { formula: truth, forward: () => truthProof(), backward: () => orIntroLeft(truthProof(), right) };
        if (rightTrue) return { formula: truth, forward: () => truthProof(), backward: () => orIntroRight(left, truthProof()) };
        return absorbBottom(item);
      case "imp":
        if (left.tag === "bottom") {
          if (right.tag === "bottom") return undefined;
          return { formula: truth, forward: () => truthProof(),
            backward: () => impIntro(bottom, falseElim(right, assume(bottom))) };
        }
        if (leftTrue) return { formula: right, forward: proof => impElim(proof, truthProof()), backward: proof => impIntro(truth, proof) };
        if (rightTrue) return { formula: truth, forward: () => truthProof(), backward: () => impIntro(left, truthProof()) };
        if (formulaEquals(left, right)) {
          return { formula: truth, forward: () => truthProof(), backward: () => impIntro(left, assume(left)) };
        }
        return undefined;
      default:
        if (leftTrue) return { formula: right, forward: proof => impElim(iffElimLeft(proof), truthProof()),
          backward: proof => iffIntro(impIntro(truth, proof), impIntro(right, truthProof())) };
        if (rightTrue) return { formula: left, forward: proof => impElim(iffElimRight(proof), truthProof()),
          backward: proof => iffIntro(impIntro(left, truthProof()), impIntro(truth, proof)) };
        if (formulaEquals(left, right)) {
          return { formula: truth, forward: () => truthProof(),
            backward: () => iffIntro(impIntro(left, assume(left)), impIntro(left, assume(left))) };
        }
        return absorbBottom(item);
    }
  };
  const descend = (item: Formula): UnfoldTransport | undefined => {
    switch (item.tag) {
      case "bottom": return undefined;
      case "pred":
      case "eq": return valueOf(item);
      case "forall":
      case "exists": {
        const bound = item.variable;
        const variable = freshSurfaceVariable(`__${bound}`, new Set([...reserved, ...freeFormulaVariables(item)]));
        const body = substituteFormula(item.body, bound, v(variable));
        reserved.add(variable);
        const inner = descend(body);
        if (!inner) return law(item);
        const x = v(variable);
        const shown = freeFormulaVariables(inner.formula).has(bound) ? variable : bound;
        const presented = shown === variable ? inner.formula : substituteFormula(inner.formula, variable, v(bound));
        const level: UnfoldTransport = item.tag === "forall"
          ? { formula: forall(shown, presented),
              forward: proof => forallIntro(variable, inner.forward(forallElim(proof, x))),
              backward: proof => forallIntro(variable, inner.backward(forallElim(proof, x))) }
          : { formula: exists(shown, presented),
              forward: proof => existsElim(proof, variable,
                existsIntro(shown, presented, x, inner.forward(assume(body)))),
              backward: proof => existsElim(proof, variable,
                existsIntro(bound, item.body, x, inner.backward(assume(inner.formula)))) };
        return compose(level, law(level.formula));
      }
      default: {
        const left = descend(item.left);
        const right = descend(item.right);
        let level: UnfoldTransport | undefined;
        if (left || right) {
          const l = left ?? identity(item.left);
          const r = right ?? identity(item.right);
          const opened: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }> =
            { tag: item.tag, left: l.formula, right: r.formula };
          const direction = (
            from: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }>,
            to: Extract<Formula, { tag: "and" | "or" | "imp" | "iff" }>,
            fl: (proof: Proof) => Proof, fr: (proof: Proof) => Proof,
            bl: (proof: Proof) => Proof, br: (proof: Proof) => Proof,
          ) => (proof: Proof): Proof => {
            switch (item.tag) {
              case "and": return andIntro(fl(andElimLeft(proof)), fr(andElimRight(proof)));
              case "or": return orElim(proof,
                orIntroLeft(fl(assume(from.left)), to.right),
                orIntroRight(to.left, fr(assume(from.right))));
              case "imp": return impIntro(to.left, fr(impElim(proof, bl(assume(to.left)))));
              default: return iffIntro(
                impIntro(to.left, fr(impElim(iffElimLeft(proof), bl(assume(to.left))))),
                impIntro(to.right, fl(impElim(iffElimRight(proof), br(assume(to.right))))));
            }
          };
          level = { formula: opened,
            forward: direction(item, opened, l.forward, r.forward, l.backward, r.backward),
            backward: direction(opened, item, l.backward, r.backward, l.forward, r.forward) };
        }
        return compose(level, law(level?.formula ?? item));
      }
    }
  };
  const result = descend(formula);
  return result && !formulaEquals(result.formula, formula) ? result : undefined;
}

/** The predicate symbols a formula mentions. */
export function predicateSymbols(formula: Formula, into = new Set<string>()): Set<string> {
  switch (formula.tag) {
    case "bottom":
    case "eq": return into;
    case "pred": into.add(formula.pred); return into;
    case "imp":
    case "and":
    case "or":
    case "iff":
      predicateSymbols(formula.left, into);
      return predicateSymbols(formula.right, into);
    case "forall":
    case "exists": return predicateSymbols(formula.body, into);
  }
}

export function joinTheoremClauseContinuations(block: readonly SourceLine[]): readonly SourceLine[] {
  const result: SourceLine[] = [];
  const boundary = (line: SourceLine): boolean =>
    /^(?:requires|shows)(?:\s|$)/.test(line.text) || line.text === "proof" ||
    /^induction\s+/.test(line.text) || line.text.startsWith("|");
  for (let index = 0; index < block.length;) {
    const line = block[index]!;
    const clause = /^(requires|shows)(?:\s+(.*))?$/.exec(line.text);
    if (!clause) {
      result.push(line);
      index += 1;
      continue;
    }
    const pieces = clause[2]?.trim() ? [clause[2]!.trim()] : [];
    const narratives: SourceLine[] = [];
    let cursor = index + 1;
    while (cursor < block.length && !boundary(block[cursor]!)) {
      const continuation = block[cursor]!;
      if (continuation.narrative) {
        narratives.push(continuation);
        cursor += 1;
        continue;
      }
      if (continuation.indent <= line.indent) {
        throw new SurfaceError(continuation.number,
          `${clause[1]} continuation must be indented beneath line ${line.number}`);
      }
      pieces.push(continuation.text);
      cursor += 1;
    }
    if (pieces.length === 0) {
      throw new SurfaceError(line.number, `${clause[1]} needs an indented proposition`);
    }
    result.push({ ...line, text: `${clause[1]} ${pieces.join(" ")}` }, ...narratives);
    index = cursor;
  }
  return result;
}

export function instantiateUnfoldRule(
  kernel: Kernel,
  rule: Proof,
  target: Formula,
  assumptions: readonly Formula[],
  line: number,
): { readonly proof: Proof; readonly equivalence: Extract<Formula, { tag: "iff" }> } {
  if (target.tag !== "pred") throw new SurfaceError(line, "unfold currently targets a defined predicate");
  let proof = rule;
  let formula = kernel.checkProof(proof, assumptions);
  for (const argument of target.args) {
    if (formula.tag !== "forall") break;
    proof = at(proof, argument);
    formula = kernel.checkProof(proof, assumptions);
  }
  if (formula.tag !== "iff") throw new SurfaceError(line, "unfold requires a predicate definition");
  return { proof, equivalence: formula };
}

export function unfoldFormula(
  kernel: Kernel,
  rule: Proof,
  local: LocalProof,
  assumptions: readonly Formula[],
  line: number,
): LocalProof {
  const instantiated = instantiateUnfoldRule(kernel, rule, local.formula, assumptions, line);
  if (formulaEquals(instantiated.equivalence.left, local.formula)) {
    return { formula: instantiated.equivalence.right, proof: impElim(iffElimLeft(instantiated.proof), local.proof) };
  }
  if (formulaEquals(instantiated.equivalence.right, local.formula)) {
    return { formula: instantiated.equivalence.left, proof: impElim(iffElimRight(instantiated.proof), local.proof) };
  }
  throw new SurfaceError(line, "definition does not unfold the selected local proposition");
}

export function unfoldGoal(
  kernel: Kernel,
  rule: Proof,
  goal: Formula,
  assumptions: readonly Formula[],
  line: number,
): { readonly formula: Formula; readonly fold: Proof } {
  const instantiated = instantiateUnfoldRule(kernel, rule, goal, assumptions, line);
  if (formulaEquals(instantiated.equivalence.left, goal)) {
    return { formula: instantiated.equivalence.right, fold: iffElimRight(instantiated.proof) };
  }
  if (formulaEquals(instantiated.equivalence.right, goal)) {
    return { formula: instantiated.equivalence.left, fold: iffElimLeft(instantiated.proof) };
  }
  throw new SurfaceError(line, "definition does not unfold the current goal");
}

/**
 * The rule that opens an atom one layer: a defined predicate's definition,
 * with the count of its generated carrier guards, or the membership law of
 * a set-builder definition instantiated at the atom `t ∈ f(…)`, so a
 * comprehension's membership is taken apart, projected, built, and
 * introduced through its law as a predicate is through its definition.
 * Undefined when the atom has no such rule.
 */
const membershipLawIndexes = new WeakMap<Kernel, { readonly count: number; readonly laws: Map<string, { readonly name: string; readonly variables: readonly string[]; readonly left: Formula; readonly decomposes: boolean }[]> }>();

/**
 * A proved membership law for a construction that is not a separation,
 * x ∈ ⋃(S) ↔ ∃ A ∈ S, x ∈ A or x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B: a visible theorem
 * ∀ …, x ∈ f(…) ↔ φ with no premises whose right side is an existential or
 * a disjunction, so obtain and rcases can take it apart; one named
 * f.membership first.
 */
function membershipTheoremRule(kernel: Kernel, scope: SurfaceScope, atom: Formula & { tag: "pred" }, anyLaw = false): { readonly rule: Proof; readonly guards: number } | undefined {
  const set = atom.args[1]!;
  if (set.tag !== "app") return undefined;
  let index = membershipLawIndexes.get(kernel);
  if (!index || index.count !== kernel.theorems.size) {
    const laws = new Map<string, { name: string; variables: string[]; left: Formula; decomposes: boolean }[]>();
    for (const [name, statement] of kernel.theorems) {
      const variables: string[] = [];
      let body: Formula = statement;
      while (body.tag === "forall") { variables.push(body.variable); body = body.body; }
      if (body.tag !== "iff" || body.left.tag !== "pred" || body.left.pred !== "in" || body.left.args.length !== 2) continue;
      // A law that gives something to take apart, an existential or a
      // disjunction, opens an atom anywhere; another, X ∈ 𝒫(A) ↔ X ⊆ A,
      // only where a goal must be opened to be introduced, so elsewhere the
      // membership keeps its other readings.
      const decomposes = body.right.tag === "exists" || body.right.tag === "or";
      const container = body.left.args[1]!;
      const element = body.left.args[0]!;
      if (container.tag !== "app" || element.tag !== "var" || !variables.includes(element.name)) continue;
      if (!container.args.every(argument => argument.tag === "var" && variables.includes(argument.name))) continue;
      const list = laws.get(container.fn) ?? [];
      list.push({ name, variables, left: body.left, decomposes });
      laws.set(container.fn, list);
    }
    for (const list of laws.values()) list.sort((a, b) => Number(!a.name.endsWith(".membership")) - Number(!b.name.endsWith(".membership")));
    index = { count: kernel.theorems.size, laws };
    membershipLawIndexes.set(kernel, index);
  }
  for (const law of index.laws.get(set.fn) ?? []) {
    if (!law.decomposes && !anyLaw) continue;
    if (!visibleDeclaration(law.name, scope)) continue;
    const substitution = new Map<string, Term>();
    if (!matchFormula(law.left, atom, new Set(law.variables), substitution) ||
        law.variables.some(variable => !substitution.has(variable))) continue;
    return { rule: at(theorem(law.name), ...law.variables.map(variable => substitution.get(variable)!)), guards: 0 };
  }
  return undefined;
}

export function atomOpeningRule(
  kernel: Kernel, scope: SurfaceScope, line: number, atom: Formula, anyLaw = false,
): { readonly rule: Proof; readonly guards: number } | undefined {
  if (atom.tag !== "pred" || atom.args.length === 0) return undefined;
  if (atom.pred === "in" && atom.args.length === 2) {
    const set = atom.args[1]!;
    if (set.tag !== "app") return undefined;
    const law = kernel.definitions.get(set.fn)?.properties.get("membership");
    if (!law || !visibleDeclaration(set.fn, scope)) return membershipTheoremRule(kernel, scope, atom, anyLaw);
    const variables: string[] = [];
    let body: Formula = law;
    while (body.tag === "forall") { variables.push(body.variable); body = body.body; }
    if (body.tag !== "iff") return undefined;
    const substitution = new Map<string, Term>();
    if (!matchFormula(body.left, atom, new Set(variables), substitution) ||
        variables.some(variable => !substitution.has(variable))) return undefined;
    return { rule: at(definition(set.fn, "membership"), ...variables.map(variable => substitution.get(variable)!)), guards: 0 };
  }
  try {
    return { rule: resolveProof(kernel, atom.pred, line, scope), guards: predicateSoftGuardCount(atom.pred, kernel, scope) };
  } catch {
    return undefined;
  }
}

/**
 * A fact through a defined predicate, as its body with the definition's
 * generated carrier guards peeled; undefined when the predicate has no
 * definition or the fact is not an instance of it.
 */
export function unfoldPredicateFact(
  kernel: Kernel,
  scope: SurfaceScope,
  line: number,
  fact: LocalProof,
  assumptions: readonly Formula[],
  until?: readonly Formula["tag"][],
): LocalProof | undefined {
  // With `until`, nested definitions are opened until the body has one of
  // the wanted shapes, as `Less(a, b)` opens to `LessEqual(succ(a), b)`
  // and on to its existential.
  if (until) {
    let current: LocalProof | undefined = fact;
    for (let depth = 0; depth < 4 && current; depth += 1) {
      const next = unfoldPredicateFact(kernel, scope, line, current, assumptions);
      if (!next) return undefined;
      if (until.includes(next.formula.tag)) return next;
      current = next.formula.tag === "pred" ? next : undefined;
    }
    return undefined;
  }
  if (fact.formula.tag !== "pred" || fact.formula.args.length === 0) return undefined;
  try {
    const opening = atomOpeningRule(kernel, scope, line, fact.formula);
    if (!opening) return undefined;
    let unfolded = unfoldFormula(kernel, opening.rule, fact, assumptions, line);
    const guards = opening.guards;
    for (let index = 0; index < guards && unfolded.formula.tag === "and"; index += 1) {
      unfolded = { formula: unfolded.formula.right, proof: andElimRight(unfolded.proof) };
    }
    return unfolded;
  } catch {
    return undefined;
  }
}

/**
 * A formula with every defined-predicate atom opened one layer, beneath
 * the connectives and binders, with the definitions' generated carrier
 * guards dropped: a pattern for matching only, never evidence. Undefined
 * when no atom has a definition.
 */
export function openedAtoms(
  kernel: Kernel, scope: SurfaceScope, line: number, formula: Formula, assumptions: readonly Formula[],
): Formula | undefined {
  let changed = false;
  const visit = (current: Formula): Formula => {
    switch (current.tag) {
      case "pred": {
        if (current.args.length === 0) return current;
        try {
          const rule = resolveProof(kernel, current.pred, line, scope);
          let body = unfoldGoal(kernel, rule, current, assumptions, line).formula;
          const guards = predicateSoftGuardCount(current.pred, kernel, scope);
          for (let index = 0; index < guards && body.tag === "and"; index += 1) body = body.right;
          changed = true;
          return body;
        } catch {
          return current;
        }
      }
      case "and": return and(visit(current.left), visit(current.right));
      case "or": return or(visit(current.left), visit(current.right));
      case "imp": return imp(visit(current.left), visit(current.right));
      case "iff": return iff(visit(current.left), visit(current.right));
      case "forall": return forall(current.variable, visit(current.body));
      case "exists": return exists(current.variable, visit(current.body));
      default: return current;
    }
  };
  const opened = visit(formula);
  return changed ? opened : undefined;
}

/**
 * A goal through a defined predicate, as its body: the definition's
 * generated carrier guards are supplied from the context or by soft typing,
 * and `fold` turns a proof of the body into a proof of the goal. Undefined
 * when the predicate has no definition or a guard cannot be supplied.
 */
export function unfoldPredicateGoal(
  kernel: Kernel,
  scope: SurfaceScope,
  line: number,
  goal: Formula,
  assumptions: readonly Formula[],
  locals: ReadonlyMap<string, LocalProof>,
  until?: readonly Formula["tag"][],
  anyLaw = false,
): { readonly formula: Formula; readonly fold: (proof: Proof) => Proof } | undefined {
  if (until) {
    let formula = goal;
    let fold: (proof: Proof) => Proof = proof => proof;
    for (let depth = 0; depth < 4; depth += 1) {
      const next = unfoldPredicateGoal(kernel, scope, line, formula, assumptions, locals, undefined, true);
      if (!next) return undefined;
      const outer = fold;
      fold = proof => outer(next.fold(proof));
      formula = next.formula;
      if (until.includes(formula.tag)) return { formula, fold };
      if (formula.tag !== "pred") return undefined;
    }
    return undefined;
  }
  if (goal.tag !== "pred" || goal.args.length === 0) return undefined;
  try {
    const opening = atomOpeningRule(kernel, scope, line, goal, anyLaw);
    if (!opening) return undefined;
    const unfolded = unfoldGoal(kernel, opening.rule, goal, assumptions, line);
    let reduced = unfolded.formula;
    let rebuild: (inner: Proof) => Proof = inner => inner;
    const guards = opening.guards;
    for (let index = 0; index < guards; index += 1) {
      if (reduced.tag !== "and") return undefined;
      const guard = reduced.left;
      const evidence = [...locals.values()].find(item => formulaEquals(item.formula, guard))?.proof
        ?? (assumptions.some(item => formulaEquals(item, guard)) ? assume(guard) : undefined)
        ?? (guard.tag === "pred" && guard.args.length > 0
          ? proveRefinement(kernel, guard.args.at(-1)!, guard.pred, guard.args.slice(0, -1), assumptions,
            [...locals.values()].map(item => item.proof), scopeVisibility(kernel, scope))
          : undefined);
      if (!evidence) return undefined;
      const previous = rebuild;
      rebuild = inner => previous(andIntro(evidence, inner));
      reduced = reduced.right;
    }
    return { formula: reduced, fold: proof => impElim(unfolded.fold, rebuild(proof)) };
  } catch {
    return undefined;
  }
}

/**
 * A fact stated through a defined predicate meets a goal stated by the
 * predicate's body, or the other way round: the definition's equivalence
 * bridges the two, so `x : ℚ` closes `x ∈ ℚ` and `x ∈ ℚ` closes `x : ℚ`.
 * Returns undefined when no bridge applies.
 */
/**
 * t ∈ A, or ∀ k ∈ n, t ∈ A, where A is the carrier of a ring or semiring in
 * scope: by closure under its operations, numerals, and powers, with atoms
 * from the facts; a summand written as a lambda is β-reduced first.
 */
// Each opening of ∀ k ∈ n gets its own name: proofs cached by the ring
// machinery may mention an earlier opening's assumption.

export function proveCarrierMembership(kernel: Kernel, scope: SurfaceScope, line: number,
  wanted: Formula, context: readonly Formula[], facts: readonly Proof[]): Proof | undefined {
  try {
    if (wanted.tag === "pred" && wanted.pred === "in" && wanted.args.length === 2) {
      const [element, carrier] = wanted.args as [Term, Term];
      // A sum over a commutative monoid on the carrier lies in it when its
      // summands do: bigSum.closed.
      if (element.tag === "app" && element.fn.split(".").at(-1) === "bigSum" && element.args.length === 4) {
        const [operation, unit, summand, count] = element.args as [Term, Term, Term, Term];
        const closedName = [...kernel.theorems.keys()].find(item => item.endsWith(".bigSum.closed"));
        const monoidWanted = pred([...kernel.predicates.keys()].find(item => item.endsWith(".IsCommMonoid")) ?? "IsCommMonoid",
          carrier, operation, unit);
        const monoid = facts.find(item => { try { return formulaEquals(kernel.checkProof(item, context), monoidWanted); } catch { return false; } }) ??
          (context.some(item => formulaEquals(item, monoidWanted)) ? assume(monoidWanted) : undefined) ??
          prepareInstanceProver(kernel, visibleInstanceNames(kernel, scope), context, facts, {}, scopeVisibility(kernel, scope))
            .resolve(monoidWanted.pred, monoidWanted.args)?.proof;
        const counted = prepareRefinementProver(kernel, context, facts).prove(count, "Nat");
        if (closedName && monoid && counted) {
          let proof: Proof = at(theorem(closedName), carrier, operation, unit, summand, count);
          for (let step = 0; step < 4; step += 1) {
            const statement = kernel.checkProof(proof, context);
            if (statement.tag !== "imp") break;
            const premise = statement.left;
            const evidence = premise.tag === "pred" && premise.args.length === 1 ? counted
              : premise.tag === "forall" ? proveCarrierMembership(kernel, scope, line, premise, context, facts) : monoid;
            if (!evidence) return undefined;
            proof = impElim(proof, evidence);
          }
          return formulaEquals(kernel.checkProof(proof, context), wanted) ? proof : undefined;
        }
      }
      const ring = prepareCommutativeRing(kernel, [element], context, facts, scope, line);
      if (!ring || !termEquals(ring.ring.carrier, carrier)) return undefined;
      const proof = ring.member(element);
      return proof && formulaEquals(kernel.checkProof(proof, context), wanted) ? proof : undefined;
    }
    if (wanted.tag !== "forall" || wanted.body.tag !== "imp") return undefined;
    const guard = wanted.body.left;
    const body = wanted.body.right;
    if (guard.tag !== "pred" || guard.pred !== "in" || guard.args.length !== 2 ||
        guard.args[0]!.tag !== "var" || guard.args[0]!.name !== wanted.variable) return undefined;
    if (body.tag !== "pred" || body.pred !== "in" || body.args.length !== 2) return undefined;
    const taken = new Set([...context.flatMap(item => [...freeFormulaVariables(item)]), ...freeFormulaVariables(wanted)]);
    // A name of our own: the open assumptions of the facts' proofs are not
    // all visible here, and the result is compared up to renaming.
    surfaceState.carrierMembershipNames += 1;
    let name = `${wanted.variable}_member${surfaceState.carrierMembershipNames}`;
    while (taken.has(name)) name += "'";
    const index = v(name);
    const bound = guard.args[1]!;
    const inBound = substituteFormula(guard, wanted.variable, index);
    const inner = substituteFormula(body, wanted.variable, index) as Extract<Formula, { tag: "pred" }>;
    const innerContext = [...context, inBound];
    // k ∈ n with n natural makes k natural.
    const extra: Proof[] = [];
    const memberLaw = [...kernel.theorems.keys()].find(item => item.endsWith(".natural.member"));
    const refinements = prepareRefinementProver(kernel, context, facts);
    const boundNatural = refinements.prove(bound, "Nat");
    if (memberLaw && boundNatural) {
      try {
        const natural = impElim(forallElim(impElim(at(theorem(memberLaw), bound), boundNatural), index), assume(inBound));
        kernel.checkProof(natural, innerContext);
        extra.push(natural);
      } catch { /* the bound is not a natural */ }
    }
    const innerFacts = [...facts, ...extra];
    const reduced = betaReduceTerm(kernel, inner.args[0]!, innerContext, innerFacts, scopeVisibility(kernel, scope));
    const target = pred("in", reduced.term, inner.args[1]!);
    const proved = proveCarrierMembership(kernel, scope, line, target, innerContext, innerFacts);
    if (!proved) return undefined;
    const hole = "__member";
    const transported = termEquals(reduced.term, inner.args[0]!) ? proved
      : eqElim(reduced.proof, hole, pred("in", v(hole), inner.args[1]!), proved, true);
    const result = forallIntro(name, impIntro(inBound, transported));
    const statement = kernel.checkProof(result, context);
    return formulaEquals(statement, wanted) ? result : undefined;
  } catch { return undefined; }
}

/**
 * A proof of `actual` as a proof of `wanted` when the two differ only in
 * spelling the successor add(t, 1) or succ(t), as an instance of a lemma
 * about n + c at c = 1 does: each add(t, 1) is rewritten to succ(t) by
 * add.right_one, on the proof's side forward and on the wanted side back.
 */
export function successorBridge(
  kernel: Kernel, proof: Proof, actual: Formula, wanted: Formula,
  assumptions: readonly Formula[], locals: ReadonlyMap<string, LocalProof>,
): Proof | undefined {
  const rightOne = "Grace.Core.Nat.Algebra.add.right_one";
  if (!kernel.theorems.has(rightOne)) return undefined;
  // The innermost add(t, 1) of a formula, outside binders.
  const innermost = (formula: Formula): Term | undefined => {
    let found: Term | undefined;
    const visit = (term: Term): void => {
      if (found || term.tag !== "app") return;
      term.args.forEach(visit);
      if (!found && term.fn === NATURAL_ADDITION && term.args.length === 2 && naturalValue(term.args[1]!) === 1n) found = term;
    };
    const walk = (item: Formula): void => {
      if (found) return;
      if (item.tag === "eq") { visit(item.left); visit(item.right); }
      else if (item.tag === "pred") item.args.forEach(visit);
      else if (item.tag === "imp" || item.tag === "and" || item.tag === "or" || item.tag === "iff") { walk(item.left); walk(item.right); }
    };
    walk(formula);
    return found;
  };
  // The successive formulas from f to its successor-normal form.
  const steps = (formula: Formula): { from: Formula; term: Term; to: Formula }[] => {
    const result: { from: Formula; term: Term; to: Formula }[] = [];
    let current = formula;
    for (let count = 0; count < 32; count += 1) {
      const term = innermost(current);
      if (!term || term.tag !== "app") break;
      const next = replaceFormulaTerm(current, term, app("succ", term.args[0]!));
      result.push({ from: current, term, to: next });
      current = next;
    }
    return result;
  };
  const forward = steps(actual);
  const backward = steps(wanted);
  if (!forward.length && !backward.length) return undefined;
  const normal = (list: typeof forward, start: Formula): Formula => list.at(-1)?.to ?? start;
  if (!formulaEquals(normal(forward, actual), normal(backward, wanted))) return undefined;
  const refinements = prepareRefinementProver(kernel, assumptions, [...locals.values()].map(item => item.proof));
  const equation = (term: Term): Proof | undefined => {
    if (term.tag !== "app") return undefined;
    const operand = term.args[0]!;
    const evidence = refinements.prove(operand, "Nat");
    return evidence ? impElim(at(theorem(rightOne), operand), evidence) : undefined;
  };
  const variable = freshNameFor([actual, wanted]);
  try {
    let result = proof;
    for (const step of forward) {
      const law = equation(step.term);
      if (!law) return undefined;
      result = eqElim(law, variable, replaceFormulaTerm(step.from, step.term, v(variable)), result);
    }
    for (const step of [...backward].reverse()) {
      const law = equation(step.term);
      if (!law) return undefined;
      result = eqElim(law, variable, replaceFormulaTerm(step.from, step.term, v(variable)), result, true);
    }
    return formulaEquals(kernel.checkProof(result, assumptions), wanted) ? result : undefined;
  } catch { return undefined; }
}

export function freshNameFor(formulas: readonly Formula[]): string {
  const taken = new Set(formulas.flatMap(item => [...freeFormulaVariables(item), ...boundFormulaVariables(item)]));
  let name = "__successor";
  while (taken.has(name)) name += "'";
  return name;
}

/**
 * One step by a default simp equivalence at the root of a formula: when
 * `formula` is an instance of the left side of a registered rule
 * `∀ ā, P(ā) ↔ Q(ā)` with no premises, as `A ∈ 𝒫(B) ↔ A ⊆ B` is, the
 * right side at that instance, with the implications each way. So a fact
 * `X ⊆ U` meets a requirement `X ∈ 𝒫(U)` after simp has rewritten one of
 * them.
 */
export function defaultEquivalenceStep(
  kernel: Kernel, scope: SurfaceScope, formula: Formula, assumptions: readonly Formula[],
): { readonly formula: Formula; readonly forward: (proof: Proof) => Proof; readonly backward: (proof: Proof) => Proof } | undefined {
  if (formula.tag !== "pred") return undefined;
  for (const rule of registrationTables(kernel, scope).simp) {
    let schema: Formula;
    try { schema = kernel.checkProof(rule, assumptions); } catch { continue; }
    const variables: string[] = [];
    while (schema.tag === "forall") { variables.push(schema.variable); schema = schema.body; }
    if (schema.tag !== "iff" || schema.left.tag !== "pred" || schema.left.pred !== formula.pred) continue;
    const substitution = new Map<string, Term>();
    if (!matchFormula(schema.left, formula, new Set(variables), substitution) || variables.some(name => !substitution.has(name))) continue;
    const instance = at(rule, ...variables.map(name => substitution.get(name)!));
    const equivalence = kernel.checkProof(instance, assumptions);
    if (equivalence.tag !== "iff" || !formulaEquals(equivalence.left, formula)) continue;
    return { formula: equivalence.right,
      forward: proof => impElim(iffElimLeft(instance), proof),
      backward: proof => impElim(iffElimRight(instance), proof) };
  }
  return undefined;
}

export function bridgeDefinition(
  kernel: Kernel,
  scope: SurfaceScope,
  line: number,
  proof: Proof,
  actual: Formula,
  wanted: Formula,
  assumptions: readonly Formula[],
  locals: ReadonlyMap<string, LocalProof>,
  stepped = false,
): Proof | undefined {
  const successor = successorBridge(kernel, proof, actual, wanted, assumptions, locals);
  if (successor) return successor;
  // A default simp equivalence between them, X ⊆ U for X ∈ 𝒫(U), then,
  // once, the bridges below: X ∈ 𝒫(U) meets ∀ x ∈ X, x ∈ U through ⊆.
  const actualStep = defaultEquivalenceStep(kernel, scope, actual, assumptions);
  if (actualStep && formulaEquals(actualStep.formula, wanted)) return actualStep.forward(proof);
  const wantedStep = defaultEquivalenceStep(kernel, scope, wanted, assumptions);
  if (wantedStep && formulaEquals(wantedStep.formula, actual)) return wantedStep.backward(proof);
  if (!stepped && actualStep) {
    const onward = bridgeDefinition(kernel, scope, line, actualStep.forward(proof), actualStep.formula, wanted, assumptions, locals, true);
    if (onward) return onward;
  }
  const forward = unfoldPredicateFact(kernel, scope, line, { formula: actual, proof }, assumptions);
  if (forward && formulaEquals(forward.formula, wanted)) return forward.proof;
  const backward = unfoldPredicateGoal(kernel, scope, line, wanted, assumptions, locals);
  if (backward && formulaEquals(backward.formula, actual)) return backward.fold(proof);
  // A definition nested under the connectives, `EvenSet(X) ↔ EvenSet(Y)`
  // against `Even(cardinality(X)) ↔ Even(cardinality(Y))`: the predicate
  // definitions one side mentions and the other does not are opened
  // throughout that side, as `unfold` opens them.
  const facts = [...locals.values()].map(item => item.proof);
  const taken = new Set([...freeFormulaVariables(actual), ...freeFormulaVariables(wanted)]);
  const opened = (from: Formula, to: Formula): UnfoldTransport | undefined => {
    const kept = predicateSymbols(to);
    const names = [...predicateSymbols(from)].filter(name =>
      !kept.has(name) && kernel.definitions.get(name)?.kind === "predicate");
    let result: UnfoldTransport | undefined;
    for (const name of names) {
      let rule: Proof;
      try { rule = resolveProof(kernel, name, line, scope); } catch { continue; }
      const step = unfoldThroughout(kernel, result?.formula ?? from, [rule], assumptions, facts,
        scopeVisibility(kernel, scope), taken);
      if (!step) continue;
      const previous = result;
      result = !previous ? step : { formula: step.formula,
        forward: item => step.forward(previous.forward(item)),
        backward: item => previous.backward(step.backward(item)) };
    }
    return result && formulaEquals(result.formula, to) ? result : undefined;
  };
  const openedActual = opened(actual, wanted);
  if (openedActual) return openedActual.forward(proof);
  const openedWanted = opened(wanted, actual);
  if (openedWanted) return openedWanted.backward(proof);
  return bridgeProjections(kernel, proof, actual, wanted, assumptions, [...locals.values()].map(item => item.proof));
}

/**
 * A fact and a goal that differ only in how a structure's fields are
 * reached: a projection of a constructed value, `Order.points(Order.mk(A,
 * r))` beside `A`; a projection of a named value whose field equation the
 * library has, `Order.points(powersetLattice(X))` beside `𝒫(X)`; or a
 * binary operation applied through `call2` beside the same graph applied to
 * the pair; or a definition that only chains fields, `algebraCarrier(A)`
 * beside `Ring.carrier(Algebra.ring(A))`. Both sides are rewritten to the field and the bare application,
 * the fact forward and the goal backward, and meet when they agree; every
 * step is an equation the kernel checks.
 */
export function bridgeProjections(
  kernel: Kernel, proof: Proof, actual: Formula, wanted: Formula, assumptions: readonly Formula[],
  facts: readonly Proof[] = [],
): Proof | undefined {
  const rulesFor = fieldReadingRules(kernel);
  if (!rulesFor || !rulesFor([actual, wanted]).length) return undefined;
  const fact = readFieldsInFact(kernel, { formula: actual, proof }, assumptions, rulesFor, facts);
  const goal = readFieldsInGoal(kernel, wanted, assumptions, rulesFor, facts);
  const lift = goal?.lift ?? ((item: Proof): Proof => item);
  return formulaEquals(fact.formula, goal?.goal ?? wanted) ? lift(fact.proof) : undefined;
}

/**
 * The rules that read the fields of structures through: a projection of a
 * constructor by its law, a projection of a named value by its field
 * equation, a definition that only chains fields, and `call2`. Given some
 * formulas, it answers the rules that apply somewhere in them.
 */
export function fieldReadingRules(kernel: Kernel): ((formulas: readonly Formula[]) => Proof[]) | undefined {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return undefined;
  const fields = new Map<string, { readonly constructor: string; readonly field: string }>();
  for (const record of environment.datatypes.values()) {
    const structure = record.structure;
    if (!structure) continue;
    structure.projections.forEach((projection, index) =>
      fields.set(projection, { constructor: structure.constructor, field: structure.fields[index]! }));
  }
  // A definition whose body only reaches through fields, such as
  // algebraCarrier(A) := Ring.carrier(Algebra.ring(A)), is read through.
  const chains = new Map<string, boolean>();
  const projectionChain = (name: string): boolean => {
    const known = chains.get(name);
    if (known !== undefined) return known;
    let equation = fields.has(name) ? undefined : kernel.definitions.get(name)?.properties.get("equation");
    while (equation?.tag === "forall") equation = equation.body;
    let body = equation?.tag === "eq" && equation.left.tag === "app" && equation.left.fn === name ? equation.right : undefined;
    let result = body?.tag === "app";
    while (result && body?.tag === "app") {
      result = body.args.length === 1 && fields.has(body.fn);
      body = body.args[0];
    }
    result = result && body?.tag === "var";
    chains.set(name, result);
    return result;
  };
  // Registered unfold laws, keyed by the head of their left side: the
  // function applied, or apply and the head of the function value.
  const headKey = (term: Term): string | undefined => term.tag !== "app" ? undefined
    : term.fn === "apply" && term.args[0]?.tag === "app" ? `apply:${term.args[0].fn}` : term.fn;
  const unfoldLaws = new Map<string, Proof[]>();
  for (const record of environment.registrations) {
    if (record.form !== "unfold") continue;
    for (const rule of record.rules ?? []) {
      let statement: Formula;
      try { statement = kernel.checkProof(rule, []); } catch { continue; }
      while (statement.tag === "forall") statement = statement.body;
      while (statement.tag === "imp") statement = statement.right;
      const key = statement.tag === "eq" ? headKey(statement.left) : undefined;
      if (key) unfoldLaws.set(key, [...(unfoldLaws.get(key) ?? []), rule]);
    }
  }
  const rulesFor = (formulas: readonly Formula[]): Proof[] => {
    const rules = new Map<string, Proof>();
    const visit = (term: Term): void => {
      if (term.tag !== "app") return;
      term.args.forEach(visit);
      const key = headKey(term);
      (key ? unfoldLaws.get(key) : undefined)?.forEach((law, index) => rules.set(`unfold:${key}:${index}`, law));
      if (term.args.length === 3 && shortName(term.fn) === "call2" && kernel.definitions.get(term.fn)?.properties.has("equation")) {
        rules.set(term.fn, definition(term.fn, "equation"));
        return;
      }
      if (!rules.has(term.fn) && projectionChain(term.fn)) { rules.set(term.fn, definition(term.fn, "equation")); return; }
      const field = term.args.length === 1 ? fields.get(term.fn) : undefined;
      const inner = term.args[0];
      if (!field || inner?.tag !== "app") return;
      if (inner.fn === field.constructor) { rules.set(`${term.fn}`, definition(term.fn, "equation.0")); return; }
      const name = `${inner.fn}.${field.field}`;
      let statement = kernel.theorems.get(name);
      if (!statement) return;
      while (statement.tag === "forall") statement = statement.body;
      if (statement.tag === "eq" && statement.left.tag === "app" && statement.left.fn === term.fn &&
          statement.left.args[0]?.tag === "app" && statement.left.args[0].fn === inner.fn) rules.set(name, theorem(name));
    };
    const walk = (formula: Formula): void => {
      switch (formula.tag) {
        case "bottom": return;
        case "eq": visit(formula.left); visit(formula.right); return;
        case "pred": formula.args.forEach(visit); return;
        case "forall": case "exists": walk(formula.body); return;
        default: walk(formula.left); walk(formula.right);
      }
    };
    formulas.forEach(walk);
    return [...rules.values()];
  };
  return rulesFor;
}

/** A fact with the fields of structures in it read through, as far as they go. */
export function readFieldsInFact(
  kernel: Kernel, fact: LocalProof, assumptions: readonly Formula[],
  rulesFor = fieldReadingRules(kernel), facts: readonly Proof[] = [],
): LocalProof {
  for (let step = 0; rulesFor && step < 64; step += 1) {
    let changed = false;
    for (const rule of rulesFor([fact.formula])) {
      try {
        const rewritten = rewriteFact(kernel, fact.proof, rule, assumptions, facts, false, true);
        if (formulaEquals(rewritten.formula, fact.formula)) continue;
        fact = rewritten; changed = true;
      } catch { /* the rule does not apply here */ }
    }
    if (!changed) break;
  }
  return fact;
}

/**
 * A rewrite rule with the fields of structures in its statement read
 * through. Its variables and premises are opened first, since a term that
 * mentions a bound variable cannot be rewritten under its binder; the
 * premises stay as written.
 */
export function readFieldsInRule(
  kernel: Kernel, rule: LocalProof, assumptions: readonly Formula[],
  rulesFor = fieldReadingRules(kernel),
): LocalProof {
  let schema = rule.formula;
  const variables: string[] = [];
  while (schema.tag === "forall") { variables.push(schema.variable); schema = schema.body; }
  const conditions: Formula[] = [];
  while (schema.tag === "imp") { conditions.push(schema.left); schema = schema.right; }
  // The rule's variables are opened under names the assumptions leave free.
  const taken = new Set([...variables, ...[...assumptions, rule.formula].flatMap(formula => [...freeFormulaVariables(formula)])]);
  const free = new Set(assumptions.flatMap(formula => [...freeFormulaVariables(formula)]));
  const fresh = variables.map(name => {
    if (!free.has(name)) return name;
    let renamed = name;
    while (taken.has(renamed)) renamed += "'";
    taken.add(renamed);
    return renamed;
  });
  const rename = (formula: Formula): Formula =>
    variables.reduce((item, name, index) => name === fresh[index] ? item : substituteFormula(item, name, v(fresh[index]!)), formula);
  schema = rename(schema);
  for (let index = 0; index < conditions.length; index += 1) conditions[index] = rename(conditions[index]!);
  const opened = conditions.reduce<Proof>((proof, condition) => impElim(proof, assume(condition)),
    variables.length ? at(rule.proof, ...fresh.map(name => v(name))) : rule.proof);
  const read = readFieldsInFact(kernel, { formula: schema, proof: opened }, [...assumptions, ...conditions], rulesFor);
  if (formulaEquals(read.formula, schema)) return rule;
  const proof = fresh.reduceRight<Proof>((inner, name) => forallIntro(name, inner),
    conditions.reduceRight<Proof>((inner, condition) => impIntro(condition, inner), read.proof));
  return { formula: kernel.checkProof(proof, assumptions), proof };
}

/** A goal with the fields of structures in it read through; undefined when nothing changes. */
export function readFieldsInGoal(
  kernel: Kernel, goal: Formula, assumptions: readonly Formula[],
  rulesFor = fieldReadingRules(kernel), facts: readonly Proof[] = [],
): GoalRewrite | undefined {
  let result: GoalRewrite | undefined;
  for (let step = 0; rulesFor && step < 64; step += 1) {
    let changed = false;
    for (const rule of rulesFor([result?.goal ?? goal])) {
      try {
        const previous = result;
        const rewritten = rewriteGoal(kernel, previous?.goal ?? goal, rule, assumptions, facts, false, true);
        if (formulaEquals(rewritten.goal, previous?.goal ?? goal)) continue;
        result = previous ? { goal: rewritten.goal, lift: item => previous.lift(rewritten.lift(item)) } : rewritten;
        changed = true;
      } catch { /* the rule does not apply here */ }
    }
    if (!changed) break;
  }
  return result;
}

/**
 * A premise that only types a term is routine: a carrier sort such as
 * `Nat(n)`, or any declared class such as `Ordinal(α)`. Such a guard is
 * discharged from the context or by soft typing without being named.
 */
export function routineGuardPredicate(kernel: Kernel, predicate: string): boolean {
  const leaf = predicate.slice(predicate.lastIndexOf(".") + 1);
  if (["Nat", "Integer", "Rational", "Real"].includes(leaf)) return true;
  return surfaceEnvironments.get(kernel)?.classes.has(predicate) ?? false;
}

/**
 * The printing options the goal panel uses at a proof state: the notation
 * table, the ring scopes, and the operations, predicates, functors,
 * carriers, and function forms the facts in scope supply. Built only for
 * a message, since the goal panel derives the same from the trace.
 */
export function goalDisplayOptions(
  kernel: Kernel, scope: SurfaceScope, facts: readonly Formula[], conclusions: readonly Formula[],
): PrettyOptions {
  const classNames = new Set(classReport(kernel).map(item => item.name));
  return {
    classPredicate: name => classNames.has(name),
    notations: notationReport(kernel),
    ...(scope.rings?.length ? { rings: scope.rings } : {}),
    operations: displayOperations(kernel, scope, facts, conclusions),
    predicates: displayPredicates(kernel, scope, facts),
    functors: displayApplications(kernel, scope, facts),
    applicationProjections: applicationProjections(kernel),
    carriers: displayCarriers(kernel, scope, facts, conclusions),
    functions: displayFunctions(kernel, scope, facts),
  };
}

export function tacticState(goal: Formula, assumptions: readonly Formula[], locals: ReadonlyMap<string, LocalProof>): TacticStateSnapshot {
  return {
    goals: [{
      goal,
      assumptions: [...assumptions],
      locals: [...locals].map(([name, local]) => ({ name, formula: local.formula })),
    }],
  };
}

export interface ProofExpressionContext {
  expectedConclusion?: Formula;
  /** The parameters one instance of a repeated rewrite fixes; for this application only. */
  rewriteInstance?: ReadonlyMap<string, Term>;
  /** Infer bare apply parameters while retaining its proof obligations. */
  applicationGoal?: boolean;
  localProofs?: Proof[];
  instanceProver?: InstanceProver;
  /** The conjuncts of transparent guard facts in scope, each with its proof. */
  openedGuards?: GuardFact[];
  /**
   * The goal or fact a `rw` with this application rewrites, and the
   * direction: parameters the premises leave open are fixed by the unique
   * instance of the rule's rewritten side that occurs in it.
   */
  rewriteTarget?: { readonly formula: Formula; readonly reverse: boolean; readonly name?: string };
  /**
   * Variables of the expected conclusion that stand for terms not yet
   * known: the open parameters of an outer application whose requirement
   * this nested application fills.
   */
  flexibleVariables?: ReadonlySet<string>;
  /**
   * How a partial at list followed by facts is read: its terms seed the
   * inference of the rest ("inferred"), or fill the leading binders by
   * position as a full list does ("positional"), the fallback; or seed the
   * trailing parameters ("trailing"), when the facts fix the leading ones,
   * as `GroupHom.map_mul at G.one, G.one with hom` names a and b once hom
   * has fixed f, G and H.
   */
  partialAt?: "inferred" | "positional" | "trailing";
}

/**
 * The conjuncts that transparent guards among the assumptions and local
 * facts expose: from `f : a ⟶ b`, the facts `f ∈ M`, `dom(f) = a`, and
 * `cod(f) = b`, each proved through the guard's definition.
 */
export function openedGuardFacts(
  kernel: Kernel, assumptions: readonly Formula[], locals: Iterable<LocalProof>, visibility: ScopeVisibility | undefined,
): GuardFact[] {
  return [
    ...assumptions.map(formula => ({ formula, proof: assume(formula) })),
    ...[...locals].map(item => ({ formula: item.formula, proof: item.proof })),
  ].flatMap(fact => openGuardFact(kernel, fact, visibility));
}

/** A counted star is syntax for an exact, bounded sequence of assumptions. */
export function expandCountedPremises(text: string, line: number): string {
  if (!text.includes("*{")) return text;
  return text.replace(/(\bwith\s+|,\s*)\*\{([^}]*)\}/g, (_, prefix: string, digits: string) => {
    const count = /^[0-9]+$/.test(digits) ? Number(digits) : NaN;
    if (!Number.isSafeInteger(count) || count < 1 || count > 256)
      throw new SurfaceError(line, "with *{n} expects a premise count from 1 to 256");
    return prefix + Array.from({ length: count }, () => "assumption").join(", ");
  });
}

// Containers and relation graphs are parameters, not polynomial operands.
export function polynomialArgumentIndices(formula: Extract<Formula, { tag: "pred" }>): number[] {
  if (formula.pred === "in" && formula.args.length === 2) return [0];
  if (formula.pred === "relates" && formula.args.length === 3) return [1, 2];
  return formula.args.map((_, index) => index);
}

export function resolveLocalProof(
  locals: ReadonlyMap<string, LocalProof>,
  name: string,
  line: number,
  through?: { kernel: Kernel; scope: SurfaceScope; assumptions: readonly Formula[] },
): LocalProof | undefined {
  let localReference = locals.get(name);
  if (!localReference) {
    for (let dot = name.lastIndexOf("."); dot > 0; dot = name.lastIndexOf(".", dot - 1)) {
      const root = locals.get(name.slice(0, dot));
      if (!root) continue;
      const path = name.slice(dot + 1).split(".");
      if (!path.every(part => part === "left" || part === "right")) break;
      let formula = root.formula, projected = root.proof;
      for (const part of path) {
        // A defined predicate projects through its definition.
        if (formula.tag === "pred" && through) {
          const unfolded = unfoldPredicateFact(through.kernel, through.scope, line, { formula, proof: projected }, through.assumptions, ["and"]);
          if (unfolded) { formula = unfolded.formula; projected = unfolded.proof; }
        }
        if (formula.tag !== "and") {
          throw new SurfaceError(line, `${name}: .${part} requires a conjunction, found ${formatFormula(formula)}`);
        }
        projected = part === "left" ? andElimLeft(projected) : andElimRight(projected);
        formula = part === "left" ? formula.left : formula.right;
      }
      localReference = { formula, proof: projected };
      break;
    }
  }
  return localReference;
}

/** Match only the explicitly supplied premise, with rigid quantified variables.
 * No premise search, unfolding, or cross-application substitution cache. */
/** A requirement term with the parameters inferred so far substituted. */
export function substituteNamedTerm(term: Term, inferred: ReadonlyMap<string, Term>): Term {
  if (term.tag === "var") return inferred.get(term.name) ?? term;
  if (term.tag === "nat") return term;
  return app(term.fn, ...term.args.map(argument => substituteNamedTerm(argument, inferred)));
}

/** The conjuncts of a right-nested conjunction, as `⟨a, b, c⟩` lists them. */
export function conjunctionParts(formula: Formula): Formula[] {
  return formula.tag === "and" ? [formula.left, ...conjunctionParts(formula.right)] : [formula];
}

/** How the components of an anonymous constructor are read for inference. */
export interface ConstructorComponents {
  /** The statement of a component that is a local fact; null or undefined otherwise. */
  readonly formula: (text: string) => Formula | null | undefined;
  /** The term a component denotes, when it reads as one. */
  readonly term: (text: string) => Term | undefined;
  /** How a conjunct is matched against a component's statement; structural matching by default. */
  readonly match?: (target: Formula, statement: Formula, inferred: Map<string, Term>) => boolean;
}
