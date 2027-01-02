// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The Wu–Ritt characteristic-set method, as an untrusted search for a
// certificate. Wen-Tsün Wu (1978), building on J. F. Ritt's characteristic
// sets, proved equational geometry theorems by triangulating the hypothesis
// polynomials h₁, …, hₙ under a variable order and pseudo-dividing the
// conclusion g by the triangular set. A zero remainder gives
//
//   c · g = q₁ · h₁ + ⋯ + qₙ · hₙ,
//
// where c is a product of powers of the initials (leading coefficients) of
// the triangular set. Nothing here is trusted: the `wu` tactic hands the
// identity to the checked ring normalizer and cancels c by field laws.
//
// Polynomials have integer coefficients over variables 0 … n − 1, variable
// n − 1 being the highest in the order (eliminated first).

/** A sparse polynomial: exponent vectors, written as keys, to nonzero coefficients. */
export type Polynomial = ReadonlyMap<string, bigint>;

const keyOf = (exponents: readonly number[]): string => exponents.join(",");
const exponentCache = new Map<string, readonly number[]>();
/** The exponent vector of a key. */
export function exponentsOf(key: string): readonly number[] {
  let cached = exponentCache.get(key);
  if (!cached) {
    cached = key === "" ? [] : key.split(",").map(Number);
    if (exponentCache.size > 100_000) exponentCache.clear();
    exponentCache.set(key, cached);
  }
  return cached;
}

/** The size budget was exceeded: the search stops rather than grow without bound. */
export class WuBudgetError extends Error {}

/** Polynomial arithmetic over n variables, with a cap on the number of terms. */
export class PolynomialRing {
  readonly variables: number;
  readonly termLimit: number;
  constructor(variables: number, termLimit = 100_000) {
    this.variables = variables;
    this.termLimit = termLimit;
  }

  zero(): Polynomial { return new Map(); }
  constant(value: bigint): Polynomial {
    return value === 0n ? new Map() : new Map([[keyOf(Array(this.variables).fill(0)), value]]);
  }
  variable(index: number, power = 1): Polynomial {
    const exponents = Array(this.variables).fill(0);
    exponents[index] = power;
    return new Map([[keyOf(exponents), 1n]]);
  }
  monomial(exponents: readonly number[], coefficient: bigint): Polynomial {
    return coefficient === 0n ? new Map() : new Map([[keyOf(exponents), coefficient]]);
  }

  private checked(result: Map<string, bigint>): Polynomial {
    if (result.size > this.termLimit) throw new WuBudgetError(`a polynomial grew past ${this.termLimit} terms`);
    return result;
  }

  add(a: Polynomial, b: Polynomial): Polynomial {
    const result = new Map(a);
    for (const [key, value] of b) {
      const sum = (result.get(key) ?? 0n) + value;
      if (sum === 0n) result.delete(key); else result.set(key, sum);
    }
    return this.checked(result);
  }
  scale(a: Polynomial, factor: bigint): Polynomial {
    if (factor === 0n) return new Map();
    const result = new Map<string, bigint>();
    for (const [key, value] of a) result.set(key, value * factor);
    return result;
  }
  neg(a: Polynomial): Polynomial { return this.scale(a, -1n); }
  sub(a: Polynomial, b: Polynomial): Polynomial { return this.add(a, this.neg(b)); }
  /** a times the monomial coefficient · x^exponents. */
  mulTerm(a: Polynomial, exponents: readonly number[], coefficient: bigint): Polynomial {
    const result = new Map<string, bigint>();
    if (coefficient === 0n) return result;
    for (const [key, value] of a) {
      const own = exponentsOf(key);
      result.set(keyOf(own.map((power, index) => power + exponents[index]!)), value * coefficient);
    }
    return result;
  }
  mul(a: Polynomial, b: Polynomial): Polynomial {
    if (a.size === 0 || b.size === 0) return new Map();
    const [small, large] = a.size <= b.size ? [a, b] : [b, a];
    const result = new Map<string, bigint>();
    for (const [key, value] of small) {
      const own = exponentsOf(key);
      for (const [other, coefficient] of large) {
        const exponents = exponentsOf(other);
        const product = keyOf(own.map((power, index) => power + exponents[index]!));
        const sum = (result.get(product) ?? 0n) + value * coefficient;
        if (sum === 0n) result.delete(product); else result.set(product, sum);
      }
      if (result.size > this.termLimit) throw new WuBudgetError(`a polynomial grew past ${this.termLimit} terms`);
    }
    return result;
  }
  power(a: Polynomial, exponent: number): Polynomial {
    let result = this.constant(1n);
    for (let step = 0; step < exponent; step += 1) result = this.mul(result, a);
    return result;
  }
  isZero(a: Polynomial): boolean { return a.size === 0; }
  equal(a: Polynomial, b: Polynomial): boolean {
    if (a.size !== b.size) return false;
    for (const [key, value] of a) if (b.get(key) !== value) return false;
    return true;
  }
  /** The constant value of a polynomial without variables; undefined otherwise. */
  constantValue(a: Polynomial): bigint | undefined {
    if (a.size === 0) return 0n;
    if (a.size !== 1) return undefined;
    const [[key, value]] = [...a];
    return exponentsOf(key!).every(power => power === 0) ? value : undefined;
  }
  degree(a: Polynomial, variable: number): number {
    let result = 0;
    for (const key of a.keys()) result = Math.max(result, exponentsOf(key)[variable]!);
    return result;
  }
  /** The highest variable that occurs, or −1 for a constant. */
  classOf(a: Polynomial): number {
    let result = -1;
    for (const key of a.keys()) {
      const exponents = exponentsOf(key);
      for (let index = exponents.length - 1; index > result; index -= 1) {
        if (exponents[index]! > 0) { result = index; break; }
      }
    }
    return result;
  }
  /** The variables that occur. */
  variablesOf(a: Polynomial): Set<number> {
    const result = new Set<number>();
    for (const key of a.keys()) exponentsOf(key).forEach((power, index) => { if (power > 0) result.add(index); });
    return result;
  }
  /** The coefficient of x_variable^power, a polynomial in the other variables. */
  coefficient(a: Polynomial, variable: number, power: number): Polynomial {
    const result = new Map<string, bigint>();
    for (const [key, value] of a) {
      const exponents = exponentsOf(key);
      if (exponents[variable] !== power) continue;
      const lowered = [...exponents];
      lowered[variable] = 0;
      result.set(keyOf(lowered), value);
    }
    return result;
  }
  /** The initial: the leading coefficient in the polynomial's class variable. */
  initial(a: Polynomial): Polynomial {
    const variable = this.classOf(a);
    return variable < 0 ? a : this.coefficient(a, variable, this.degree(a, variable));
  }
  /** The leading term in lexicographic order, the highest variable most significant. */
  leading(a: Polynomial): { readonly exponents: readonly number[]; readonly coefficient: bigint } | undefined {
    let best: readonly number[] | undefined;
    let coefficient = 0n;
    for (const [key, value] of a) {
      const exponents = exponentsOf(key);
      if (!best || compareLex(exponents, best) > 0) { best = exponents; coefficient = value; }
    }
    return best ? { exponents: best, coefficient } : undefined;
  }
  /** The quotient a / d when d divides a with integer coefficients; undefined otherwise. */
  divide(a: Polynomial, d: Polynomial): Polynomial | undefined {
    const divisor = this.leading(d);
    if (!divisor) return undefined;
    let remainder = a;
    let quotient: Polynomial = new Map();
    for (let steps = 0; remainder.size > 0; steps += 1) {
      if (steps > this.termLimit) throw new WuBudgetError(`a division ran past ${this.termLimit} steps`);
      const lead = this.leading(remainder)!;
      if (lead.coefficient % divisor.coefficient !== 0n) return undefined;
      const exponents = lead.exponents.map((power, index) => power - divisor.exponents[index]!);
      if (exponents.some(power => power < 0)) return undefined;
      const coefficient = lead.coefficient / divisor.coefficient;
      quotient = this.add(quotient, this.monomial(exponents, coefficient));
      remainder = this.sub(remainder, this.mulTerm(d, exponents, coefficient));
    }
    return quotient;
  }
  /** The positive greatest common divisor of the coefficients. */
  content(a: Polynomial): bigint {
    let result = 0n;
    for (const value of a.values()) result = gcd(result, value < 0n ? -value : value);
    return result;
  }
  /**
   * Pseudo-division in one variable: I^e · a = q · d + r with the degree of
   * r in the variable below that of d, I the leading coefficient of d in
   * it. Where I divides the leading coefficient exactly it is divided
   * rather than multiplied in, so e counts only the multiplications needed.
   */
  pseudoDivide(a: Polynomial, d: Polynomial, variable: number): { readonly exponent: number; readonly quotient: Polynomial; readonly remainder: Polynomial } {
    const degree = this.degree(d, variable);
    const initial = this.coefficient(d, variable, degree);
    let remainder = a;
    let quotient: Polynomial = new Map();
    let exponent = 0;
    for (;;) {
      const current = this.degree(remainder, variable);
      if (remainder.size === 0 || current < degree) break;
      const lead = this.coefficient(remainder, variable, current);
      const shift = Array(this.variables).fill(0);
      shift[variable] = current - degree;
      const exact = this.divide(lead, initial);
      if (exact) {
        const term = this.mul(exact, this.monomial(shift, 1n));
        quotient = this.add(quotient, term);
        remainder = this.sub(remainder, this.mul(term, d));
      } else {
        const term = this.mul(lead, this.monomial(shift, 1n));
        quotient = this.add(this.mul(initial, quotient), term);
        remainder = this.sub(this.mul(initial, remainder), this.mul(term, d));
        exponent += 1;
      }
    }
    return { exponent, quotient, remainder };
  }
}

function compareLex(a: readonly number[], b: readonly number[]): number {
  for (let index = a.length - 1; index >= 0; index -= 1) {
    if (a[index] !== b[index]) return a[index]! - b[index]!;
  }
  return 0;
}

function gcd(a: bigint, b: bigint): bigint {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

/** A polynomial together with its cofactors over the hypotheses: poly = Σ cofactorᵢ · hᵢ. */
export interface Tracked {
  readonly polynomial: Polynomial;
  readonly cofactors: readonly Polynomial[];
}

/** One element of the triangular set: its class variable and initial. */
export interface ChainElement extends Tracked {
  readonly variable: number;
  readonly initial: Polynomial;
}

/**
 * Triangulate the hypotheses: from the highest variable down, the
 * polynomials of that class are pseudo-divided by the one of least degree
 * until one remains, which joins the chain; the remainders, consequences of
 * the hypotheses, move to lower classes. The cofactors record every
 * remainder as a combination of the original hypotheses.
 */
export function triangulate(ring: PolynomialRing, hypotheses: readonly Polynomial[]): { readonly chain: readonly ChainElement[]; readonly inconsistent?: Tracked } {
  const unit = (index: number): Polynomial[] => hypotheses.map((_, other) => ring.constant(other === index ? 1n : 0n));
  let pool: Tracked[] = hypotheses.flatMap((polynomial, index) => polynomial.size ? [{ polynomial, cofactors: unit(index) }] : []);
  const chain: ChainElement[] = [];
  for (let variable = ring.variables - 1; variable >= 0; variable -= 1) {
    let group = pool.filter(item => ring.classOf(item.polynomial) === variable);
    pool = pool.filter(item => ring.classOf(item.polynomial) !== variable);
    while (group.length > 1) {
      group.sort((a, b) => ring.degree(a.polynomial, variable) - ring.degree(b.polynomial, variable) ||
        a.polynomial.size - b.polynomial.size);
      const [divisor, ...others] = group;
      const next: Tracked[] = [divisor!];
      for (const other of others) {
        const { exponent, quotient, remainder } = ring.pseudoDivide(other.polynomial, divisor!.polynomial, variable);
        if (remainder.size === 0) continue;
        const scale = ring.power(ring.initial(divisor!.polynomial), exponent);
        const cofactors = other.cofactors.map((cofactor, index) =>
          ring.sub(ring.mul(scale, cofactor), ring.mul(quotient, divisor!.cofactors[index]!)));
        const reduced = { polynomial: remainder, cofactors };
        if (ring.classOf(remainder) === variable) next.push(reduced);
        else pool.push(reduced);
      }
      group = next;
    }
    if (group.length === 1) {
      const element = group[0]!;
      chain.push({ ...element, variable, initial: ring.initial(element.polynomial) });
    }
  }
  const inconsistent = pool.find(item => item.polynomial.size > 0);
  return inconsistent ? { chain, inconsistent } : { chain };
}

/** The outcome of reducing the goal: c · g − Σ cofactorᵢ · hᵢ = remainder. */
export interface WuReduction {
  readonly chain: readonly ChainElement[];
  /** The exponent of each chain element's initial in c, in chain order. */
  readonly exponents: readonly number[];
  readonly multiplier: Polynomial;
  readonly cofactors: readonly Polynomial[];
  readonly remainder: Polynomial;
}

/**
 * Successive pseudo-division of the goal by the chain, highest class first.
 * With remainder 0 the result is the certificate c · g = Σ qᵢ · hᵢ.
 */
export function reduceByChain(ring: PolynomialRing, hypotheses: readonly Polynomial[], goal: Polynomial, options: { readonly simplify?: boolean } = {}): WuReduction {
  const triangular = triangulate(ring, hypotheses).chain;
  const chain = options.simplify ? simplifyChain(ring, triangular) : triangular;
  let multiplier = ring.constant(1n);
  let cofactors = hypotheses.map(() => ring.zero());
  let remainder = goal;
  const exponents = chain.map(() => 0);
  chain.forEach((element, index) => {
    if (remainder.size === 0) return;
    const divided = ring.pseudoDivide(remainder, element.polynomial, element.variable);
    if (divided.exponent > 0) {
      const scale = ring.power(element.initial, divided.exponent);
      multiplier = ring.mul(scale, multiplier);
      cofactors = cofactors.map(cofactor => ring.mul(scale, cofactor));
      exponents[index] = divided.exponent;
    }
    cofactors = cofactors.map((cofactor, hypothesis) =>
      ring.add(cofactor, ring.mul(divided.quotient, element.cofactors[hypothesis]!)));
    remainder = divided.remainder;
  });
  // The identity is checked here too, so a slip in the search is reported
  // as one rather than as a failed certificate.
  const combination = cofactors.reduce((sum, cofactor, index) => ring.add(sum, ring.mul(cofactor, hypotheses[index]!)), ring.zero());
  if (!ring.equal(ring.sub(ring.mul(multiplier, goal), combination), remainder)) {
    throw new Error("internal error: the Wu certificate does not reproduce its remainder");
  }
  return { chain, exponents, multiplier, cofactors, remainder };
}

/**
 * Simplify a triangular set: each element is pseudo-reduced by the elements
 * below it, so that it no longer mentions their class variables beyond
 * their degrees, and then divided by any factor, an initial of the chain or
 * an integer, that divides it and every one of its cofactors, so that it
 * stays a combination of the hypotheses. For a system linear in the
 * dependent variables this is fraction-free Gaussian elimination: the
 * initials become the system's determinants, as Cramer's rule has them,
 * rather than the pivots the triangulation happened to divide by.
 */
export function simplifyChain(ring: PolynomialRing, chain: readonly ChainElement[]): ChainElement[] {
  const candidates: Polynomial[] = [];
  for (const element of chain) {
    const primitive = primitivePart(ring, element.initial);
    if (ring.constantValue(primitive) === undefined && !candidates.some(item => ring.equal(item, primitive))) candidates.push(primitive);
  }
  // The chain is listed highest class first; lower elements come later.
  const result: ChainElement[] = [];
  for (let index = chain.length - 1; index >= 0; index -= 1) {
    let current: Tracked = chain[index]!;
    const variable = chain[index]!.variable;
    for (const lower of [...result].reverse()) {
      if (ring.degree(current.polynomial, lower.variable) < ring.degree(lower.polynomial, lower.variable)) continue;
      const { exponent, quotient, remainder } = ring.pseudoDivide(current.polynomial, lower.polynomial, lower.variable);
      const scale = ring.power(lower.initial, exponent);
      current = {
        polynomial: remainder,
        cofactors: current.cofactors.map((cofactor, at) => ring.sub(ring.mul(scale, cofactor), ring.mul(quotient, lower.cofactors[at]!))),
      };
    }
    if (ring.classOf(current.polynomial) !== variable) { current = chain[index]!; }
    const divideAll = (divisor: Polynomial): Tracked | undefined => {
      const polynomial = ring.divide(current.polynomial, divisor);
      if (!polynomial) return undefined;
      const cofactors: Polynomial[] = [];
      for (const cofactor of current.cofactors) {
        const divided = ring.divide(cofactor, divisor);
        if (!divided) return undefined;
        cofactors.push(divided);
      }
      return { polynomial, cofactors };
    };
    for (const candidate of candidates) {
      for (let divided = divideAll(candidate); divided; divided = divideAll(candidate)) current = divided;
    }
    const content = current.cofactors.reduce((sum, cofactor) => gcd(sum, ring.content(cofactor)), ring.content(current.polynomial));
    if (content > 1n) current = divideAll(ring.constant(content)) ?? current;
    result.push({ ...current, variable, initial: ring.initial(current.polynomial) });
  }
  return result.reverse();
}

function primitivePart(ring: PolynomialRing, polynomial: Polynomial): Polynomial {
  const content = ring.content(polynomial);
  return content > 1n ? ring.divide(polynomial, ring.constant(content))! : polynomial;
}
