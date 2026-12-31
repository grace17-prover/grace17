// Linear arithmetic over the reals by Fourier-Motzkin elimination with checked certificates.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { app, formulaEquals, naturalValue, not, pred, termCanonical, termEquals, v, freeTermVariables, type Formula, type Term } from "./ast.ts";
import { andElimLeft, andElimRight, assume, dne, eqElim, impIntro, refl, type Proof } from "./proof.ts";

/**
 * Everything the engine needs from the elaborator. The engine never touches
 * the kernel directly: every lemma instance, every carrier guard, and the one
 * ring identity it uses come back as proofs that the caller has already
 * checked, and the final certificate is a proof object that the
 * kernel replays from scratch.
 */
export interface RealLinearArithmeticContext {
  readonly goal: Formula;
  readonly facts: readonly { readonly formula: Formula; readonly proof: Proof }[];
  /** Fully qualified real function symbols that are in scope. */
  readonly symbols: {
    readonly add?: string; readonly sub?: string; readonly neg?: string;
    readonly zero?: string; readonly one?: string;
    /** The graph-application symbol and the addition graph term, which is how the order laws state sums. */
    readonly call2?: string; readonly addGraph?: Term;
    /** The negation graph term, when prefix minus is a graph application. */
    readonly negGraph?: Term;
    readonly mul?: string; readonly mulGraph?: Term;
    /** A power with a natural exponent, pow(base, k), expanded for a literal k. */
    readonly pow?: string;
  };
  /** The relation graphs for strict and non-strict comparison, as terms. */
  readonly graphs?: { readonly less: Term; readonly le: Term };
  /**
   * How comparisons are written, when not as `relates` on the two graphs. A
   * presentation without a non-strict order may read its non-strict
   * comparisons as equalities, with the rule names below reinterpreted.
   */
  readonly comparison?: {
    readonly build: (strict: boolean, left: Term, right: Term) => Formula;
    readonly parse: (formula: Formula) => { strict: boolean; left: Term; right: Term } | undefined;
  };
  /** Instantiate a named library theorem, discharge its Real guards, and feed the premises. */
  readonly rule: (name: string, terms: readonly Term[], premises: readonly Proof[]) => Proof | undefined;
  /** A closed library theorem, such as realZero.lt_one. */
  readonly theoremFact: (name: string) => Proof | undefined;
  readonly isReal: (term: Term) => boolean;
  /** The value of a numeral term, which linearizes to that many ones. */
  readonly numeral?: (term: Term) => bigint | undefined;
  /** A checked proof of left = right by commutative-ring normalization, if the two sides agree. */
  readonly ringEquality: (left: Term, right: Term) => Proof | undefined;
  /**
   * Division by a numeral, t / k with k ≠ 0. The quotient stays an atom and
   * the identity t = k * (t / k), proved by the caller from the field laws
   * once 0 < k is derived here, enters as a hypothesis, so the elimination
   * reasons about t / k as the k-th part of t.
   */
  readonly quotient?: {
    readonly parse: (term: Term) => { readonly numerator: Term; readonly divisor: Term } | undefined;
    readonly identity: (numerator: Term, divisor: Term, quotient: Term, positive: Proof) => Proof | undefined;
  };
  readonly check: (proof: Proof) => Formula;
  /**
   * Formulas the certificate assumes and later discharges (the negated goal,
   * or the comparison of a negated goal). The caller must treat them as
   * active assumptions while checking intermediate proofs.
   */
  readonly extraAssumptions: Formula[];
  readonly constraintLimit?: number;
}

type LinearForm = Map<string, bigint>;

interface Hypothesis {
  readonly left: Term;
  readonly right: Term;
  readonly strict: boolean;
  /** Proves relates(graph, left, right) for the matching graph. */
  readonly proof: Proof;
}

interface Constraint {
  readonly strict: boolean;
  /** Coefficients of left - right, which the constraint asserts is < 0 or ≤ 0. */
  readonly form: LinearForm;
  /** Nonnegative integer multipliers of the original hypotheses. */
  readonly multipliers: ReadonlyMap<number, bigint>;
}

interface Comparison { readonly left: Term; readonly right: Term; readonly strict: boolean; readonly proof: Proof }

/**
 * Prove a real comparison, equality, negated comparison, or ⊥ from the
 * linear content of the local facts. Returns undefined when the facts do not
 * entail the goal linearly, so the caller may try other methods.
 */
// Diagnostics are opt-in through the environment and must not assume a Node
// global: the same module runs inside the browser Workbench worker.
const debugEnabled = typeof process !== "undefined" && Boolean(process.env?.G17_LINARITH_DEBUG);
const debug = (message: string): void => { if (debugEnabled) console.error(`[linarith] ${message}`); };

export function proveRealLinearArithmetic(context: RealLinearArithmeticContext): Proof | undefined {
  const { goal, graphs } = context;
  debug(`goal ${goal.tag} symbols ${JSON.stringify(context.symbols)}`);
  if (!graphs && !context.comparison) return undefined;
  const relation = (formula: Formula): { strict: boolean; left: Term; right: Term } | undefined => {
    if (context.comparison) return context.comparison.parse(formula);
    if (formula.tag !== "pred" || formula.pred !== "relates" || formula.args.length !== 3) return undefined;
    const graph = formula.args[0]!;
    if (termEquals(graph, graphs!.less)) return { strict: true, left: formula.args[1]!, right: formula.args[2]! };
    if (termEquals(graph, graphs!.le)) return { strict: false, left: formula.args[1]!, right: formula.args[2]! };
    return undefined;
  };
  const relates = (strict: boolean, left: Term, right: Term): Formula =>
    context.comparison
      ? context.comparison.build(strict, left, right)
      : pred("relates", strict ? graphs!.less : graphs!.le, left, right);

  if (goal.tag === "eq") {
    if (!context.isReal(goal.left) || !context.isReal(goal.right)) return undefined;
    const forward = proveRealLinearArithmetic({ ...context, goal: relates(false, goal.left, goal.right) });
    if (!forward) return undefined;
    const backward = proveRealLinearArithmetic({ ...context, goal: relates(false, goal.right, goal.left) });
    if (!backward) return undefined;
    return context.rule("realLe.antisymmetric", [goal.left, goal.right], [forward, backward]);
  }

  const hypotheses: Hypothesis[] = [];
  const addFact = (formula: Formula, proof: Proof, depth = 0): void => {
    if (depth > 8) return;
    const comparison = relation(formula);
    if (comparison) { hypotheses.push({ ...comparison, proof }); return; }
    if (formula.tag === "and") {
      addFact(formula.left, andElimLeft(proof), depth + 1);
      addFact(formula.right, andElimRight(proof), depth + 1);
      return;
    }
    if (formula.tag === "eq" && context.isReal(formula.left) && context.isReal(formula.right)) {
      const reflexive = context.rule("realLe.reflexive", [formula.left], []);
      if (!reflexive) return;
      const variable = freshVariable([formula.left, formula.right]);
      hypotheses.push({ left: formula.left, right: formula.right, strict: false,
        proof: eqElim(proof, variable, relates(false, formula.left, v(variable)), reflexive) });
      hypotheses.push({ left: formula.right, right: formula.left, strict: false,
        proof: eqElim(proof, variable, relates(false, v(variable), formula.left), reflexive) });
      return;
    }
    if (formula.tag === "imp" && formula.right.tag === "bottom") {
      const denied = relation(formula.left);
      if (!denied) return;
      // ¬(l ≤ r) gives r < l, and ¬(l < r) gives r ≤ l.
      const flipped = denied.strict
        ? context.rule("realLe.of_not_less", [denied.right, denied.left], [proof])
        : context.rule("realLess.of_not_le", [denied.left, denied.right], [proof]);
      if (flipped) hypotheses.push({ left: denied.right, right: denied.left, strict: !denied.strict, proof: flipped });
    }
  };
  for (const fact of context.facts) addFact(fact.formula, fact.proof);

  // Negate the goal and look for a contradiction.
  let finish: ((absurdity: Proof) => Proof) | undefined;
  const target = relation(goal);
  if (target) {
    context.extraAssumptions.push(not(goal));
    const negated = assume(not(goal));
    const flipped = target.strict
      ? context.rule("realLe.of_not_less", [target.right, target.left], [negated])
      : context.rule("realLess.of_not_le", [target.left, target.right], [negated]);
    if (!flipped) { debug("could not negate the goal"); return undefined; }
    hypotheses.push({ left: target.right, right: target.left, strict: !target.strict, proof: flipped });
    finish = absurdity => dne(goal, impIntro(not(goal), absurdity));
  } else if (goal.tag === "bottom") {
    finish = absurdity => absurdity;
  } else if (goal.tag === "imp" && goal.right.tag === "bottom" && relation(goal.left)) {
    const assumed = relation(goal.left)!;
    context.extraAssumptions.push(goal.left);
    hypotheses.push({ ...assumed, proof: assume(goal.left) });
    finish = absurdity => impIntro(goal.left, absurdity);
  } else {
    return undefined;
  }

  // A quotient t / k by a numeral, anywhere in a hypothesis or the goal,
  // brings the identity t = k * (t / k) as a hypothesis; the quotient itself
  // is an atom below.
  if (context.quotient && context.symbols.zero) {
    const zero = app(context.symbols.zero);
    const seen = new Set<string>();
    const visit = (term: Term): void => {
      if (term.tag !== "app") return;
      const parsed = context.quotient!.parse(term);
      const key = termCanonical(term);
      if (parsed && !seen.has(key)) {
        seen.add(key);
        const positive = proveRealLinearArithmetic({ ...context, goal: relates(true, zero, parsed.divisor), facts: [] });
        const identity = positive && context.quotient!.identity(parsed.numerator, parsed.divisor, term, positive);
        if (identity) {
          try { addFact(context.check(identity), identity); } catch { debug(`quotient identity for ${key} failed`); }
        }
      }
      term.args.forEach(visit);
    };
    for (const hypothesis of [...hypotheses]) { visit(hypothesis.left); visit(hypothesis.right); }
  }

  // Linearize over atoms. Zero is the additive identity; one is an atom with
  // the library fact 0 < 1 attached whenever it occurs.
  const atoms = new Map<string, Term>();
  const linearize = (term: Term): LinearForm => linearForm(context, term, atoms);
  const difference = (left: LinearForm, right: LinearForm): LinearForm => {
    const result = new Map(left);
    for (const [key, value] of right) {
      const next = (result.get(key) ?? 0n) - value;
      if (next === 0n) result.delete(key); else result.set(key, next);
    }
    return result;
  };
  let constraints: Constraint[] = hypotheses.map((hypothesis, index) => ({
    strict: hypothesis.strict,
    form: difference(linearize(hypothesis.left), linearize(hypothesis.right)),
    multipliers: new Map([[index, 1n]]),
  }));
  if (context.symbols.one && context.symbols.zero && atoms.has(termCanonical(app(context.symbols.one)))) {
    const positiveOne = context.theoremFact("realZero.lt_one");
    if (positiveOne) {
      const index = hypotheses.length;
      hypotheses.push({ left: app(context.symbols.zero), right: app(context.symbols.one), strict: true, proof: positiveOne });
      constraints.push({ strict: true, form: new Map([[termCanonical(app(context.symbols.one)), -1n]]), multipliers: new Map([[index, 1n]]) });
    }
  }

  debug(`${hypotheses.length} hypotheses, ${atoms.size} atoms: ${[...constraints].map(c => `${c.strict ? "<" : "≤"} ${[...c.form].map(([k, v]) => `${v}·${k.slice(0, 24)}`).join(" + ")}`).join(" ; ")}`);
  const contradiction = eliminate(constraints, context.constraintLimit ?? 16_384);
  if (!contradiction) { debug("no contradiction"); return undefined; }
  debug(`multipliers ${JSON.stringify([...contradiction.multipliers].map(([i, m]) => [i, m.toString()]))}`);

  // Certificate: scale each used hypothesis by its multiplier through
  // repeated checked addition, add the results, and normalize both sides.
  // Sums are built as the order laws state them: through the addition graph
  // for the reals, or with the addition function itself, as for ℤ.
  const { call2, addGraph, add } = context.symbols;
  const graphAdd = call2 && addGraph ? (left: Term, right: Term): Term => app(call2, addGraph, left, right) : undefined;
  const functionAdd = add ? (left: Term, right: Term): Term => app(add, left, right) : undefined;
  const addTerm = graphAdd ?? functionAdd;
  if (!addTerm) { debug("no addition symbol"); return undefined; }
  const combine = (first: Comparison, second: Comparison): Comparison | undefined => {
    const left = addTerm(first.left, second.left);
    const right = addTerm(first.right, second.right);
    let proof: Proof | undefined;
    if (!first.strict && !second.strict) {
      proof = context.rule("realLe.add", [first.left, first.right, second.left, second.right], [first.proof, second.proof]);
    } else if (first.strict && second.strict) {
      proof = context.rule("realLess.add", [first.left, first.right, second.left, second.right], [first.proof, second.proof]);
    } else if (!first.strict) {
      const shifted = context.rule("realLe.add_right", [first.left, first.right, second.left], [first.proof]);
      const raised = context.rule("realLess.add_left", [second.left, second.right, first.right], [second.proof]);
      if (shifted && raised) proof = context.rule("realLe.transitive_less",
        [left, addTerm(first.right, second.left), right], [shifted, raised]);
    } else {
      const shifted = context.rule("realLess.add_right", [first.left, first.right, second.left], [first.proof]);
      const raised = context.rule("realLe.add_left", [second.left, second.right, first.right], [second.proof]);
      if (shifted && raised) proof = context.rule("realLess.transitive_le",
        [left, addTerm(first.right, second.left), right], [shifted, raised]);
    }
    return proof ? { left, right, strict: first.strict || second.strict, proof } : undefined;
  };
  const scale = (base: Comparison, count: bigint): Comparison | undefined => {
    let result: Comparison | undefined;
    let power: Comparison | undefined = base;
    let remaining = count;
    while (remaining > 0n) {
      if (remaining & 1n) {
        result = result ? combine(result, power!) : power;
        if (!result) return undefined;
      }
      remaining >>= 1n;
      if (remaining > 0n) {
        power = combine(power!, power!);
        if (!power) return undefined;
      }
    }
    return result;
  };
  let total: Comparison | undefined;
  let copies = 0n;
  for (const [index, multiplier] of [...contradiction.multipliers].sort((a, b) => a[0] - b[0])) {
    if (multiplier <= 0n) continue;
    copies += multiplier;
    if (copies > 4_096n) return undefined;
    const hypothesis = hypotheses[index]!;
    const scaled = scale({ left: hypothesis.left, right: hypothesis.right, strict: hypothesis.strict, proof: hypothesis.proof }, multiplier);
    if (!scaled) { debug(`scaling hypothesis ${index} failed`); return undefined; }
    total = total ? combine(total, scaled) : scaled;
    if (!total) { debug(`combining hypothesis ${index} failed`); return undefined; }
  }
  if (!total || !total.strict) return undefined;
  const identity = termEquals(total.left, total.right) ? refl(total.left) : context.ringEquality(total.left, total.right);
  if (!identity) { debug("ring identity failed"); return undefined; }
  const variable = freshVariable([total.left, total.right]);
  const cycle = eqElim(identity, variable, relates(true, v(variable), total.right), total.proof);
  const absurdity = context.rule("realLess.not_self", [total.right], [cycle]);
  if (!absurdity) { debug("irreflexivity failed"); return undefined; }
  const result = finish(absurdity);
  return formulaEquals(context.check(result), goal) ? result : undefined;
}

/**
 * The linear form of a term over its atoms: sums, differences, negations,
 * and numeral multiples are interpreted, a numeral is that many ones, and
 * every other term is an atom, recorded in `atoms` by its canonical key.
 */
function linearForm(context: Pick<RealLinearArithmeticContext, "symbols" | "numeral">, term: Term, atoms: Map<string, Term>): LinearForm {
  // A polynomial over the atoms, each monomial keyed by its sorted atom
  // keys ("" for the constant): products and powers with a literal exponent
  // are expanded, so x * y and y * x, or (x + y) ^ 2 and its expansion, meet.
  // The search only finds multipliers; the certificate's ring identity checks.
  type Polynomial = Map<string, bigint>;
  const SEPARATOR = "\u0002";
  const LIMIT = 64;
  const { symbols } = context;
  const addInto = (target: Polynomial, key: string, value: bigint): void => {
    const next = (target.get(key) ?? 0n) + value;
    if (next === 0n) target.delete(key); else target.set(key, next);
  };
  const scale = (p: Polynomial, factor: bigint): Polynomial => {
    const result: Polynomial = new Map();
    if (factor !== 0n) for (const [key, value] of p) result.set(key, value * factor);
    return result;
  };
  const sum = (a: Polynomial, b: Polynomial, sign = 1n): Polynomial => {
    const result: Polynomial = new Map(a);
    for (const [key, value] of b) addInto(result, key, sign * value);
    return result;
  };
  const product = (a: Polynomial, b: Polynomial): Polynomial | undefined => {
    if (a.size * b.size > LIMIT * 4) return undefined;
    const result: Polynomial = new Map();
    for (const [left, x] of a) for (const [right, y] of b) {
      const parts = [...(left ? left.split(SEPARATOR) : []), ...(right ? right.split(SEPARATOR) : [])].sort();
      addInto(result, parts.join(SEPARATOR), x * y);
    }
    return result.size > LIMIT ? undefined : result;
  };
  const atom = (current: Term): Polynomial => {
    const key = termCanonical(current);
    atoms.set(key, current);
    return new Map([[key, 1n]]);
  };
  const factors = (current: Term): readonly [Term, Term] | undefined =>
    current.tag !== "app" ? undefined
      : current.args.length === 2 && symbols.mul && current.fn === symbols.mul ? [current.args[0]!, current.args[1]!]
      : current.args.length === 3 && current.fn.endsWith(".Algebra.call2") && symbols.mulGraph &&
        termEquals(current.args[0]!, symbols.mulGraph) ? [current.args[1]!, current.args[2]!] : undefined;
  const poly = (current: Term): Polynomial => {
    const value = context.numeral?.(current);
    if (value !== undefined && symbols.one) return value === 0n ? new Map() : new Map([["", value]]);
    if (current.tag === "app") {
      if (current.args.length === 0 && symbols.zero && current.fn === symbols.zero) return new Map();
      // One is the constant monomial, so (c + 1) * k expands to c·k + k.
      if (current.args.length === 0 && symbols.one && current.fn === symbols.one) return new Map([["", 1n]]);
      if (current.args.length === 2 && symbols.add && current.fn === symbols.add) return sum(poly(current.args[0]!), poly(current.args[1]!));
      if (current.args.length === 2 && symbols.sub && current.fn === symbols.sub) return sum(poly(current.args[0]!), poly(current.args[1]!), -1n);
      if (current.args.length === 1 && symbols.neg && current.fn === symbols.neg) return scale(poly(current.args[0]!), -1n);
      if (current.args.length === 3 && current.fn.endsWith(".Algebra.call2") && symbols.addGraph &&
          termEquals(current.args[0]!, symbols.addGraph)) return sum(poly(current.args[1]!), poly(current.args[2]!));
      if (current.args.length === 2 && current.fn === "apply" && symbols.negGraph &&
          termEquals(current.args[0]!, symbols.negGraph)) return scale(poly(current.args[1]!), -1n);
      const pair = factors(current);
      if (pair) {
        const expanded = product(poly(pair[0]), poly(pair[1]));
        if (expanded) return expanded;
      }
      // t ^ k for a literal k up to 8.
      if (current.args.length === 2 && symbols.pow && current.fn === symbols.pow) {
        const exponent = naturalValue(current.args[1]!);
        if (exponent !== undefined && exponent <= 8n) {
          const base = poly(current.args[0]!);
          let result: Polynomial | undefined = new Map([["", 1n]]);
          for (let index = 0n; index < exponent && result; index += 1n) result = product(result, base);
          if (result) return result;
        }
      }
    }
    return atom(current);
  };
  const result: LinearForm = new Map();
  const oneKey = symbols.one ? termCanonical(app(symbols.one)) : undefined;
  for (const [key, value] of poly(term)) {
    if (key === "") {
      if (!oneKey) continue;
      atoms.set(oneKey, app(symbols.one!));
      addInto(result, oneKey, value);
      continue;
    }
    if (key.includes(SEPARATOR) && !atoms.has(key)) {
      // A monomial of several atoms stands for their product.
      const parts = key.split(SEPARATOR).map(part => atoms.get(part)!);
      const times = (a: Term, b: Term): Term => symbols.mul ? app(symbols.mul, a, b)
        : symbols.mulGraph && symbols.call2 ? app(symbols.call2, symbols.mulGraph, a, b) : a;
      atoms.set(key, parts.reduce(times));
    }
    addInto(result, key, value);
  }
  return result;
}

/**
 * The atoms of the given terms, in the linear reading of
 * proveRealLinearArithmetic, that `isReal` does not place in ℝ. A failed
 * call names them, since no certificate can treat an unplaced atom as real.
 */
export function unplacedRealAtoms(
  context: Pick<RealLinearArithmeticContext, "symbols" | "numeral" | "isReal">, terms: readonly Term[],
): Term[] {
  const atoms = new Map<string, Term>();
  for (const term of terms) linearForm(context, term, atoms);
  return [...atoms.values()].filter(atom => !context.isReal(atom));
}

function freshVariable(terms: readonly Term[]): string {
  const forbidden = new Set(terms.flatMap(term => [...freeTermVariables(term)]));
  let variable = "__linarith";
  while (forbidden.has(variable)) variable += "_";
  return variable;
}

function formKey(constraint: Constraint): string {
  return `${constraint.strict ? "<" : "≤"}|${[...constraint.form].sort((a, b) => a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0)
    .map(([key, value]) => `${key}:${value}`).join(",")}`;
}

function gcd(left: bigint, right: bigint): bigint {
  let a = left < 0n ? -left : left;
  let b = right < 0n ? -right : right;
  while (b) [a, b] = [b, a % b];
  return a;
}

function scaleConstraint(constraint: Constraint, factor: bigint): Constraint {
  const form: LinearForm = new Map();
  for (const [key, value] of constraint.form) form.set(key, value * factor);
  const multipliers = new Map<number, bigint>();
  for (const [key, value] of constraint.multipliers) multipliers.set(key, value * factor);
  return { strict: constraint.strict, form, multipliers };
}

function addConstraints(first: Constraint, second: Constraint): Constraint {
  const form = new Map(first.form);
  for (const [key, value] of second.form) {
    const next = (form.get(key) ?? 0n) + value;
    if (next === 0n) form.delete(key); else form.set(key, next);
  }
  const multipliers = new Map(first.multipliers);
  for (const [key, value] of second.multipliers) multipliers.set(key, (multipliers.get(key) ?? 0n) + value);
  return { strict: first.strict || second.strict, form, multipliers };
}

/** Fourier-Motzkin elimination over the rationals; returns a derived 0 < 0 with its multipliers. */
function eliminate(input: readonly Constraint[], limit: number): Constraint | undefined {
  const deduplicate = (items: readonly Constraint[]): Constraint[] => {
    const unique = new Map<string, Constraint>();
    for (const item of items) if (!unique.has(formKey(item))) unique.set(formKey(item), item);
    return [...unique.values()];
  };
  let constraints = deduplicate(input);
  const contradiction = (): Constraint | undefined => constraints.find(item => item.strict && item.form.size === 0);
  if (contradiction()) return contradiction();
  const variables = new Set(constraints.flatMap(item => [...item.form.keys()]));
  while (variables.size > 0) {
    let selected: string | undefined;
    let selectedCost: bigint | undefined;
    for (const variable of variables) {
      let positive = 0n, negative = 0n;
      for (const item of constraints) {
        const coefficient = item.form.get(variable) ?? 0n;
        if (coefficient > 0n) positive += 1n; else if (coefficient < 0n) negative += 1n;
      }
      const cost = positive * negative;
      if (selectedCost === undefined || cost < selectedCost || (cost === selectedCost && variable < selected!)) {
        selected = variable; selectedCost = cost;
      }
    }
    const variable = selected!;
    variables.delete(variable);
    const positive = constraints.filter(item => (item.form.get(variable) ?? 0n) > 0n);
    const negative = constraints.filter(item => (item.form.get(variable) ?? 0n) < 0n);
    const next = constraints.filter(item => !item.form.has(variable));
    for (const upper of positive) for (const lower of negative) {
      const upperCoefficient = upper.form.get(variable)!;
      const lowerCoefficient = -lower.form.get(variable)!;
      const divisor = gcd(upperCoefficient, lowerCoefficient);
      const combined = addConstraints(
        scaleConstraint(upper, lowerCoefficient / divisor), scaleConstraint(lower, upperCoefficient / divisor));
      next.push(combined);
      if (next.length > limit) return undefined;
    }
    constraints = deduplicate(next);
    const found = contradiction();
    if (found) return found;
  }
  return contradiction();
}

/**
 * Integer splits the rational relaxation misses: an equality Σ cᵢ·xᵢ = d
 * over integer atoms whose coefficients share a divisor g > 1 that does not
 * divide d has no integer solution. With s = Σ (cᵢ/g)·xᵢ and q = ⌊d/g⌋, the
 * split s ≤ q or q < s (so q + 1 ≤ s) leaves each side linearly
 * contradictory: g·s = d lies strictly between g·q and g·(q + 1). The
 * caller builds s from the returned coefficients and atoms.
 */
export function integerEqualitySplits(
  context: Pick<RealLinearArithmeticContext, "symbols" | "numeral" | "isReal">,
  facts: readonly { readonly formula: Formula }[],
  /** Reads a comparison; an inequality Σ cᵢ·xᵢ ≤ d whose gcd does not divide d is tightened the same way. */
  comparison?: (formula: Formula) => { strict: boolean; left: Term; right: Term } | undefined,
): { readonly coefficients: readonly { readonly atom: Term; readonly coefficient: bigint }[]; readonly bound: bigint }[] {
  if (!context.symbols.one) return [];
  const oneKey = termCanonical(app(context.symbols.one));
  const result: { coefficients: { atom: Term; coefficient: bigint }[]; bound: bigint }[] = [];
  const equalities: Formula[] = [];
  const collect = (formula: Formula): void => {
    if (formula.tag === "and") { collect(formula.left); collect(formula.right); return; }
    if (formula.tag === "eq" && context.isReal(formula.left) && context.isReal(formula.right)) equalities.push(formula);
  };
  facts.forEach(fact => collect(fact.formula));
  // Each equality as Σ cᵢ·xᵢ - d = 0, over atoms shared by all of them.
  const atoms = new Map<string, Term>();
  const forms: LinearForm[] = [];
  for (const equality of equalities) {
    if (equality.tag !== "eq") continue;
    const form = linearForm(context, equality.left, atoms);
    for (const [key, value] of linearForm(context, equality.right, atoms)) {
      const next = (form.get(key) ?? 0n) - value;
      if (next === 0n) form.delete(key); else form.set(key, next);
    }
    forms.push(form);
  }
  // Exact elimination: an equation with a unit coefficient solves for that
  // atom, which leaves the others; every derived equation is an integer
  // combination of the given ones, so the rational core can confirm it.
  const derived: LinearForm[] = [...forms];
  // A pivot x = … (from an equation with x's coefficient ±1) removes x from
  // another form by adding a multiple of its equation.
  type Pivot = { form: LinearForm; key: string; coefficient: bigint };
  const pivots: Pivot[] = [];
  const substitute = (form: LinearForm, pivot: Pivot): LinearForm => {
    const factor = (form.get(pivot.key) ?? 0n) * pivot.coefficient;
    if (factor === 0n) return form;
    const next = new Map(form);
    for (const [key, c] of pivot.form) {
      const value = (next.get(key) ?? 0n) - factor * c;
      if (value === 0n) next.delete(key); else next.set(key, value);
    }
    return next;
  };
  let pending = forms.map(form => new Map(form));
  for (let round = 0; round < 32 && pending.length > 0; round += 1) {
    const pivotIndex = pending.findIndex(form => [...form].some(([key, c]) => key !== oneKey && (c === 1n || c === -1n)));
    if (pivotIndex < 0) break;
    const pivot = pending[pivotIndex]!;
    const [pivotKey, pivotCoefficient] = [...pivot].find(([key, c]) => key !== oneKey && (c === 1n || c === -1n))!;
    pivots.push({ form: pivot, key: pivotKey, coefficient: pivotCoefficient });
    pending = pending.filter((_, index) => index !== pivotIndex).map(form => substitute(form, pivots.at(-1)!));
    derived.push(...pending);
  }
  // Inequalities l ≤ r (and l < r, which over ℤ is l - r + 1 ≤ 0).
  const inequalities: Formula[] = [];
  const collectComparisons = (formula: Formula): void => {
    if (formula.tag === "and") { collectComparisons(formula.left); collectComparisons(formula.right); return; }
    if (comparison?.(formula)) inequalities.push(formula);
  };
  facts.forEach(fact => collectComparisons(fact.formula));
  for (const formula of inequalities) {
    const parsed = comparison!(formula)!;
    const form = linearForm(context, parsed.left, atoms);
    for (const [key, value] of linearForm(context, parsed.right, atoms)) {
      const next = (form.get(key) ?? 0n) - value;
      if (next === 0n) form.delete(key); else form.set(key, next);
    }
    if (parsed.strict) {
      const next = (form.get(oneKey) ?? 0n) + 1n;
      if (next === 0n) form.delete(oneKey); else form.set(oneKey, next);
    }
    derived.push(form);
    // With the equations' pivots substituted, as omega eliminates them.
    const substituted = pivots.reduce(substitute, form);
    if (substituted !== form) derived.push(substituted);
  }
  const seen = new Set<string>();
  for (const form of derived) {
    // Σ cᵢ·xᵢ + c·1 = 0, so Σ cᵢ·xᵢ = d with d = -c.
    const d = -(form.get(oneKey) ?? 0n);
    const variables = [...form].filter(([key]) => key !== oneKey);
    if (!variables.length) continue;
    const g = variables.reduce((acc, [, c]) => gcd(acc, c < 0n ? -c : c), 0n);
    if (g <= 1n || d % g === 0n) continue;
    const quotient = d / g;
    const floor = d < 0n && d % g !== 0n ? quotient - 1n : quotient;
    const key = `${variables.map(([atom, c]) => `${c / g}:${atom}`).sort().join(",")}|${floor}`;
    if (seen.has(key)) continue;
    seen.add(key);
    result.push({
      coefficients: variables.map(([atomKey, c]) => ({ atom: atoms.get(atomKey)!, coefficient: c / g })),
      bound: floor,
    });
  }
  return result;
}
