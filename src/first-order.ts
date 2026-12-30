// First-order search for tauto: the propositional search of
// decision-procedures.ts, with quantified facts opened at fresh witnesses and
// instantiated at the terms in play. Untrusted: every step is a primitive
// natural-deduction rule, and the kernel checks the proof before it is used.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import {
  bottom, formulaCanonical, formulaEquals, freeFormulaVariables, not, substituteFormula, termCanonical, v,
  type Formula, type Term,
} from "./ast.ts";
import { excludedMiddle, proveTautology } from "./decision-procedures.ts";
import type { Kernel } from "./kernel.ts";
import { matchFormula } from "./tactics.ts";
import {
  andElimLeft, andElimRight, assume, dne, existsElim, existsIntro, forallElim, forallIntro, iffElimLeft, iffElimRight, impElim, impIntro, orElim, type Proof,
} from "./proof.ts";

interface Fact {
  readonly formula: Formula;
  readonly proof: Proof;
  /** A definitional law, instantiated only where its trigger matches an atom in play. */
  readonly law?: true;
}

export interface FirstOrderLimits {
  /** Witnesses opened along one branch. */
  readonly witnesses: number;
  /** Case splits on a nested quantified formula along one branch. */
  readonly splits: number;
  /** Instances of universal facts in all. */
  readonly instances: number;
  /** Search nodes in all. */
  readonly nodes: number;
  /** Terms a universal fact is instantiated at. */
  readonly terms: number;
  /** Rounds of instantiation along one branch. */
  readonly rounds: number;
}

const DEFAULT_LIMITS: FirstOrderLimits = { witnesses: 6, splits: 6, instances: 600, nodes: 400, terms: 24, rounds: 6 };

/**
 * A proof of `goal` by refutation: the goal is denied, existential facts and
 * denied universal ones are opened at fresh witnesses, universal facts and
 * denied existential ones are instantiated at the variables and witnesses in
 * play, a quantified formula nested in a connective is decided by cases, and
 * the propositional search closes each branch. Equality is an atom. Throws
 * when the search, within its limits, finds no proof.
 */
export function proveFirstOrder(
  kernel: Kernel, goal: Formula, assumptions: readonly Formula[], factProofs: readonly Proof[],
  limits: FirstOrderLimits = DEFAULT_LIMITS, lawProofs: readonly Proof[] = [],
): Proof {
  const taken = new Set<string>();
  const note = (formula: Formula): void => { for (const name of freeFormulaVariables(formula)) taken.add(name); collectBound(formula, taken); };
  const initial: Fact[] = factProofs.map(proof => ({ formula: kernel.checkProof(proof, assumptions), proof }));
  const laws: Fact[] = lawProofs.map(proof => ({ formula: kernel.checkProof(proof, assumptions), proof, law: true as const }));
  for (const formula of [goal, ...assumptions, ...initial.map(item => item.formula)]) note(formula);
  const fresh = (base: string): string => {
    const stem = base.replace(/\d+$/u, "") || "w";
    let name = `${stem}1`;
    for (let index = 2; taken.has(name); index += 1) name = `${stem}${index}`;
    taken.add(name);
    return name;
  };
  const universe: Term[] = [];
  const known = new Set<string>();
  const addTerm = (term: Term): void => {
    const key = termCanonical(term);
    if (!known.has(key)) { known.add(key); universe.push(term); }
  };
  for (const formula of [goal, ...initial.map(item => item.formula)]) for (const name of freeFormulaVariables(formula)) addTerm(v(name));
  const budget = { instances: limits.instances, nodes: limits.nodes };

  /** Conjunctions split into their parts, recursively. */
  const flatten = (fact: Fact, into: Fact[]): void => {
    if (fact.formula.tag === "and") {
      flatten({ formula: fact.formula.left, proof: andElimLeft(fact.proof) }, into);
      flatten({ formula: fact.formula.right, proof: andElimRight(fact.proof) }, into);
    } else into.push(fact);
  };

  interface State {
    readonly facts: readonly Fact[];
    readonly hypotheses: readonly Formula[];
    readonly terms: readonly Term[];
    readonly opened: ReadonlySet<string>;
    readonly instantiated: ReadonlySet<string>;
    readonly split: ReadonlySet<string>;
    readonly witnesses: number;
    readonly splits: number;
    /** Rounds of instantiation along this branch. */
    readonly rounds: number;
  }

  const withFact = (state: State, fact: Fact, hypothesis?: Formula, term?: Term): State => {
    const facts: Fact[] = [...state.facts];
    flatten(fact, facts);
    return {
      ...state, facts,
      hypotheses: hypothesis ? [...state.hypotheses, hypothesis] : state.hypotheses,
      terms: term ? [...state.terms, term] : state.terms,
    };
  };

  const search = (state: State): Proof => {
    if (budget.nodes-- <= 0) throw new Error("first-order search exhausted its node budget");
    const tracing = Boolean(process.env.G17_FO_TRACE);
    const trace = (message: () => string): void => { if (tracing) console.error(`[fo ${state.witnesses}/${state.splits}] ${message()}`); };
    const context = [...assumptions, ...state.hypotheses];
    try { return proveTautology(kernel, bottom, context, state.facts.map(item => item.proof), 4_096); } catch { /* not yet */ }
    const present = new Set(state.facts.map(item => formulaCanonical(item.formula)));
    // An existential fact, or a denied universal one, is opened at a fresh witness.
    if (state.witnesses < limits.witnesses) {
      for (const fact of state.facts) {
        const key = formulaCanonical(fact.formula);
        if (state.opened.has(key)) continue;
        const opened = new Set(state.opened).add(key);
        if (fact.formula.tag === "exists") {
          const witness = fresh(fact.formula.variable);
          const instance = substituteFormula(fact.formula.body, fact.formula.variable, v(witness));
          trace(() => `open ∃ ${witness}`);
          const next = withFact({ ...state, opened, witnesses: state.witnesses + 1, rounds: 0 }, { formula: instance, proof: assume(instance) }, instance, v(witness));
          return existsElim(fact.proof, witness, search(next));
        }
        if (fact.formula.tag === "imp" && fact.formula.right.tag === "bottom" && fact.formula.left.tag === "forall") {
          const universal = fact.formula.left;
          const witness = fresh(universal.variable);
          const instance = substituteFormula(universal.body, universal.variable, v(witness));
          const denied = not(instance);
          const next = withFact({ ...state, opened, witnesses: state.witnesses + 1, rounds: 0 }, { formula: denied, proof: assume(denied) }, denied, v(witness));
          const absurd = search(next);
          const holds = forallIntro(witness, dne(instance, impIntro(denied, absurd)));
          return impElim(fact.proof, holds);
        }
      }
    }
    // Instantiation stops after a few rounds along a branch, so terms such as
    // F(F(…)) do not grow without end.
    const instantiating = state.rounds < limits.rounds;
    // The terms in play: the variables and witnesses, and the compound terms
    // the facts mention outside any quantifier, so a universal fact meets
    // lfpSet(U, F) or F(X) where a fact names it.
    const terms = [...state.terms];
    const seenTerms = new Set(terms.map(termCanonical));
    for (const fact of state.facts) {
      for (const term of groundSubterms(fact.formula)) {
        if (terms.length >= limits.terms) break;
        const key = termCanonical(term);
        if (!seenTerms.has(key)) { seenTerms.add(key); terms.push(term); }
      }
    }
    // Universal facts, and denied existential ones, at every term in play.
    const instances: Fact[] = [];
    const instantiated = new Set(state.instantiated);
    for (const fact of instantiating ? state.facts : []) {
      if (fact.law) continue;
      const universal = fact.formula.tag === "forall" ? fact.formula : undefined;
      const deniedExistential = fact.formula.tag === "imp" && fact.formula.right.tag === "bottom" && fact.formula.left.tag === "exists"
        ? fact.formula.left : undefined;
      if (!universal && !deniedExistential) continue;
      // A guarded universal, ∀ x ∈ A, …, meets its instances through its
      // guard as a trigger: where some t ∈ A is stated.
      if (universal && universal.body.tag === "imp" && universal.body.left.tag === "pred" &&
          freeFormulaVariables(universal.body.left).has(universal.variable)) continue;
      for (const term of terms) {
        const key = `${formulaCanonical(fact.formula)}\u0000${termCanonical(term)}`;
        if (instantiated.has(key)) continue;
        instantiated.add(key);
        if (budget.instances-- <= 0) break;
        if (universal) {
          const formula = substituteFormula(universal.body, universal.variable, term);
          if (!present.has(formulaCanonical(formula))) instances.push({ formula, proof: forallElim(fact.proof, term) });
        } else {
          const existential = deniedExistential!;
          const body = substituteFormula(existential.body, existential.variable, term);
          const formula = not(body);
          if (present.has(formulaCanonical(formula))) continue;
          instances.push({ formula, proof: impIntro(body, impElim(fact.proof, existsIntro(existential.variable, existential.body, term, assume(body)))) });
        }
      }
    }
    // A universal fact is also instantiated where an atom of its body that
    // mentions all its variables matches an atom the facts state, as an
    // SMT solver's triggers do: the membership law of a set-builder meets
    // each `x ∈ f(ā)` the facts mention, at the x and ā written there.
    const atoms = new Map<string, Formula>();
    for (const fact of state.facts) groundAtoms(fact.formula, atoms);
    for (const fact of instantiating ? state.facts : []) {
      if (fact.formula.tag !== "forall") continue;
      const variables: string[] = [];
      let body: Formula = fact.formula;
      while (body.tag === "forall") { variables.push(body.variable); body = body.body; }
      const variableSet = new Set(variables);
      // A law fires on the atom it defines, its left side.
      const triggerBody = fact.law && body.tag === "iff" ? body.left : body;
      for (const trigger of triggerAtoms(triggerBody, variableSet)) {
        for (const atom of atoms.values()) {
          const substitution = new Map<string, Term>();
          if (!matchFormula(trigger, atom, variableSet, substitution) || variables.some(name => !substitution.has(name))) continue;
          const key = `${formulaCanonical(fact.formula)}\u0001${variables.map(name => termCanonical(substitution.get(name)!)).join("\u0001")}`;
          if (instantiated.has(key)) continue;
          instantiated.add(key);
          if (budget.instances-- <= 0) break;
          let proof = fact.proof;
          let formula: Formula = fact.formula;
          for (const name of variables) {
            const value = substitution.get(name)!;
            proof = forallElim(proof, value);
            formula = substituteFormula((formula as Extract<Formula, { tag: "forall" }>).body, (formula as Extract<Formula, { tag: "forall" }>).variable, value);
          }
          if (!present.has(formulaCanonical(formula))) instances.push({ formula, proof });
        }
      }
    }
    if (instances.length) {
      trace(() => `instances ${instances.length}: ${instances.slice(0, 4).map(item => JSON.stringify(item.formula).slice(0, 90)).join(" | ")}`);
      const facts: Fact[] = [...state.facts];
      for (const item of instances) flatten(item, facts);
      return search({ ...state, facts, instantiated, terms, rounds: state.rounds + 1 });
    }
    // Forward chaining: from A → B with A stated, B; from A ↔ B, the side the
    // other's statement or denial gives. It spares a case split whenever a
    // definition's instance meets a stated side.
    {
      const derived: Fact[] = [];
      const holds = (formula: Formula): Fact | undefined => state.facts.find(item => formulaEquals(item.formula, formula));
      const known = new Set(present);
      const add = (fact: Fact): void => {
        const key = formulaCanonical(fact.formula);
        if (known.has(key) || instantiated.has(`chain\u0000${key}`)) return;
        known.add(key);
        instantiated.add(`chain\u0000${key}`);
        derived.push(fact);
      };
      for (const fact of state.facts) {
        const formula = fact.formula;
        if (formula.tag === "imp" && formula.right.tag !== "bottom") {
          const premise = holds(formula.left);
          if (premise) add({ formula: formula.right, proof: impElim(fact.proof, premise.proof) });
        } else if (formula.tag === "iff") {
          const left = holds(formula.left), right = holds(formula.right);
          if (left && !right) add({ formula: formula.right, proof: impElim(iffElimLeft(fact.proof), left.proof) });
          if (right && !left) add({ formula: formula.left, proof: impElim(iffElimRight(fact.proof), right.proof) });
          const leftDenied = holds(not(formula.left)), rightDenied = holds(not(formula.right));
          if (leftDenied && !rightDenied) {
            add({ formula: not(formula.right), proof: impIntro(formula.right, impElim(leftDenied.proof, impElim(iffElimRight(fact.proof), assume(formula.right)))) });
          }
          if (rightDenied && !leftDenied) {
            add({ formula: not(formula.left), proof: impIntro(formula.left, impElim(rightDenied.proof, impElim(iffElimLeft(fact.proof), assume(formula.left)))) });
          }
        }
      }
      if (derived.length) {
        trace(() => `chained ${derived.length}`);
        const facts: Fact[] = [...state.facts];
        for (const item of derived) flatten(item, facts);
        return search({ ...state, facts, instantiated, terms });
      }
    }
    // A quantified formula inside a connective is decided by cases, so each
    // case is a fact the steps above can open or instantiate.
    if (state.splits < limits.splits) {
      // The formulas of the latest facts first: those of the denied goal and
      // of the definitions its atoms opened.
      const counts = new Map<string, { formula: Formula; count: number }>();
      for (const fact of [...state.facts].reverse()) nestedQuantified(fact.formula, true, counts);
      const candidates = [...counts.entries()]
        .filter(([key]) => !state.split.has(key) && !present.has(key) && !present.has(formulaCanonical(not(counts.get(key)!.formula))));
      if (candidates.length) {
        const [key, { formula }] = candidates[0]!;
        trace(() => `split ${JSON.stringify(formula).slice(0, 120)}`);
        const split = new Set(state.split).add(key);
        const base = { ...state, split, splits: state.splits + 1 };
        const holds = search(withFact(base, { formula, proof: assume(formula) }, formula));
        const fails = search(withFact(base, { formula: not(formula), proof: assume(not(formula)) }, not(formula)));
        return orElim(excludedMiddle(formula), holds, fails);
      }
    }
    throw new Error("first-order search found no proof");
  };

  const start: State = {
    facts: [], hypotheses: [], terms: universe, opened: new Set(), instantiated: new Set(), split: new Set(), witnesses: 0, splits: 0,
    rounds: 0,
  };
  let state: State = { ...start, facts: [...laws] };
  for (const fact of initial) state = withFact(state, fact);
  if (goal.tag === "bottom") {
    const proof = search(state);
    if (!formulaEquals(kernel.checkProof(proof, assumptions), goal)) throw new Error("first-order search proved the wrong goal");
    return proof;
  }
  const denied = not(goal);
  const absurd = search(withFact(state, { formula: denied, proof: assume(denied) }, denied));
  const proof = dne(goal, impIntro(denied, absurd));
  if (!formulaEquals(kernel.checkProof(proof, assumptions), goal)) throw new Error("first-order search proved the wrong goal");
  return proof;
}

/**
 * The compound terms a formula mentions outside its quantifiers' scope, as
 * arguments of a predicate or a side of an equation, and their compound
 * arguments: each mentions no variable the formula binds.
 */
function groundSubterms(formula: Formula): Term[] {
  const found: Term[] = [];
  const visitTerm = (term: Term): void => {
    if (term.tag !== "app" || term.args.length === 0) return;
    found.push(term);
    term.args.forEach(visitTerm);
  };
  const visit = (item: Formula): void => {
    switch (item.tag) {
      case "pred": item.args.forEach(visitTerm); return;
      case "eq": visitTerm(item.left); visitTerm(item.right); return;
      case "imp": case "and": case "or": case "iff": visit(item.left); visit(item.right); return;
      default: return;
    }
  };
  visit(formula);
  return found;
}

/** The atoms of a formula outside its quantifiers' scope, by canonical form. */
function groundAtoms(formula: Formula, into: Map<string, Formula>): void {
  switch (formula.tag) {
    case "pred": case "eq": into.set(formulaCanonical(formula), formula); return;
    case "imp": case "and": case "or": case "iff": groundAtoms(formula.left, into); groundAtoms(formula.right, into); return;
    default: return;
  }
}

/** The atoms of a body, outside nested quantifiers, that mention every one of the variables. */
function triggerAtoms(body: Formula, variables: ReadonlySet<string>): Formula[] {
  const found: Formula[] = [];
  const visit = (item: Formula): void => {
    switch (item.tag) {
      case "pred": case "eq": {
        const free = freeFormulaVariables(item);
        if ([...variables].every(name => free.has(name))) found.push(item);
        return;
      }
      case "imp": case "and": case "or": case "iff": visit(item.left); visit(item.right); return;
      default: return;
    }
  };
  visit(body);
  return found;
}

/** The bound variable names of a formula. */
function collectBound(formula: Formula, into: Set<string>): void {
  switch (formula.tag) {
    case "forall": case "exists": into.add(formula.variable); collectBound(formula.body, into); return;
    case "imp": case "and": case "or": case "iff": collectBound(formula.left, into); collectBound(formula.right, into); return;
    default: return;
  }
}

/**
 * The quantified formulas beneath a connective of a fact: not the fact
 * itself, nor a denial of one, which the opening and instantiation steps
 * read directly.
 */
function nestedQuantified(formula: Formula, top: boolean, counts: Map<string, { formula: Formula; count: number }>): void {
  if (formula.tag === "forall" || formula.tag === "exists") {
    if (!top) {
      const key = formulaCanonical(formula);
      const entry = counts.get(key);
      if (entry) entry.count += 1; else counts.set(key, { formula, count: 1 });
    }
    return;
  }
  if (formula.tag === "imp" && formula.right.tag === "bottom") { nestedQuantified(formula.left, top, counts); return; }
  if (formula.tag === "imp" || formula.tag === "and" || formula.tag === "or" || formula.tag === "iff") {
    nestedQuantified(formula.left, false, counts);
    nestedQuantified(formula.right, false, counts);
  }
}

