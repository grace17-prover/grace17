// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// `wu`: the Wu–Ritt method as a tactic. The search in ../../wu-ritt.ts is
// untrusted; what reaches the kernel is ordinary checked steps:
//
//   1. the identity P · (l − r) = Σ qᵢ · (lᵢ − rᵢ), checked by the ring
//      normalizer as `linear_combination` checks its combination, where
//      l = r is the goal, lᵢ = rᵢ the hypotheses, and P a product of the
//      initials' factors;
//   2. each factor f of P cancelled by its field law f · f⁻¹ = 1, whose
//      premise f ≠ 0 is a non-degeneracy condition;
//   3. each condition proved from a local disequality, by the numeral prover,
//      or returned to the user as a goal.

import { app, eq, formulaEquals, nat, freeTermVariables, not, substituteTerm, termCanonical, termEquals, type Formula, type Term } from "../../ast.ts";
import type { Kernel } from "../../kernel.ts";
import { assume, at, calc, congr, definition, impElim, impIntro, refl, symm, trans, type Proof } from "../../proof.ts";
import { formatFormula, formatTerm } from "../../pretty.ts";
import type { ScopeVisibility } from "../../type-system.ts";
import { exponentsOf, PolynomialRing, reduceByChain, WuBudgetError, type Polynomial, type WuReduction } from "../../wu-ritt.ts";
import { closingBracket } from "../declaration-syntax.ts";
import { ringNumeral } from "../sorts.ts";
import { SurfaceError } from "../errors.ts";
import { closeByRingCombination, fieldLawIndex, numeralNonzeroProver, prepareCommutativeRing, type RingMonomial, type RingSession } from "../ring.ts";
import type { SourceLine } from "../syntax.ts";
import { bracketed, isIdentifier, splitAtToken } from "../tactic-syntax.ts";
import { atomOpeningRule, goalDisplayOptions, unfoldGoal } from "../tactic-support.ts";
import { parseTerm, splitTopLevel } from "../term-parser.ts";
import type { LocalProof, TacticGoal } from "../theorems.ts";
import type { SurfaceScope } from "../types.ts";

/** What wuTactic reads of the tactic engine's state for the step it runs. */
export interface WuTacticContext {
  readonly close: (line: SourceLine, proof: Proof) => void;
  readonly replaceWith: (line: SourceLine, specifications: readonly { goal: Formula }[], combine: (proofs: readonly Proof[]) => Proof) => void;
  readonly current: TacticGoal;
  readonly kernel: Kernel;
  readonly line: SourceLine;
  /** The text after the head word `wu`: the options. */
  readonly rest: string;
  readonly scope: SurfaceScope;
  readonly variables: ReadonlySet<string>;
  readonly visibility: ScopeVisibility;
}

/** The normalizer's budget for `wu`: the certificate multiplies the goal by the initials. */
export const WU_DEFAULT_MONOMIALS = 4096;

interface WuOptions {
  readonly order?: readonly string[];
  readonly nondegenerate?: readonly string[];
  readonly monomials: number;
}

/** `(order := [x(o), y(o)]) (nondegenerate := [h]) (monomials := N)`, in any order. */
export function parseWuOptions(text: string, line: number): WuOptions {
  let rest = text.trim();
  let order: string[] | undefined;
  let nondegenerate: string[] | undefined;
  let monomials = WU_DEFAULT_MONOMIALS;
  const list = (value: string, name: string): string[] => {
    const inner = bracketed(value, "[");
    if (inner === undefined) throw new SurfaceError(line, `wu (${name} := …) takes a bracketed list, [a, b]`);
    return inner.trim() ? splitTopLevel(inner, ",").map(item => item.trim()) : [];
  };
  while (rest) {
    if (!rest.startsWith("(")) throw new SurfaceError(line, `wu takes options in parentheses, (order := […]), (nondegenerate := […]) or (monomials := N), not ${rest}`);
    const end = closingBracket(rest, 0);
    if (end < 0) throw new SurfaceError(line, "wu option is missing its closing parenthesis");
    const option = splitAtToken(rest.slice(1, end), ":=");
    if (!option) throw new SurfaceError(line, `wu option ${rest.slice(0, end + 1)} is not of the form (name := value)`);
    if (option.before === "order") order = list(option.after, "order");
    else if (option.before === "nondegenerate") {
      nondegenerate = list(option.after, "nondegenerate");
      const bad = nondegenerate.find(item => !isIdentifier(item));
      if (bad) throw new SurfaceError(line, `wu (nondegenerate := …) names local facts; ${bad} is not a name`);
    } else if (option.before === "monomials" && /^\d+$/u.test(option.after)) monomials = Number(option.after);
    else throw new SurfaceError(line, `unknown wu option ${option.before}; the options are order, nondegenerate and monomials`);
    rest = rest.slice(end + 1).trim();
  }
  return { order, nondegenerate, monomials };
}

/** A hypothesis of the problem: its name, equation proof, sides, and polynomial over atom keys. */
interface Hypothesis {
  readonly name: string;
  readonly proof: Proof;
  readonly left: Term;
  readonly right: Term;
  readonly polynomial: AtomPolynomial;
}

/** A polynomial over atoms, before a variable order is chosen: monomials as atom-key multisets. */
type AtomPolynomial = ReadonlyMap<string, { readonly atoms: readonly string[]; readonly coefficient: bigint }>;

/** A fact `¬(l = r)` that can discharge a factor of the initials. */
interface Witness {
  readonly name: string;
  readonly formula: Formula;
  readonly proof: Proof;
  readonly left: Term;
  readonly right: Term;
  readonly polynomial: AtomPolynomial;
}

/** A factor f of the multiplier, with how its condition ¬(f = 0) is met. */
interface Factor {
  readonly polynomial: Polynomial;
  readonly multiplicity: number;
  readonly source:
    | { readonly kind: "witness"; readonly witness: Witness }
    | { readonly kind: "numeral"; readonly value: bigint }
    | { readonly kind: "condition" };
}

export function wuTactic(context: WuTacticContext): void {
  const { close, replaceWith, current, kernel, line, scope, variables } = context;
  const options = parseWuOptions(context.rest, line.number);
  const started = performance.now();
  const debug = (message: string): void => {
    if (process.env.G17_WU_DEBUG) console.error(`[wu] line ${line.number} ${Math.round(performance.now() - started)} ms: ${message}`);
  };
  const goal = current.goal;
  if (goal.tag !== "eq") throw new SurfaceError(line.number, "wu requires an equality goal");
  const facts = [...current.locals.values()].map(item => item.proof);
  const equations = [...current.locals].filter(([, item]) => item.formula.tag === "eq") as [string, LocalProof & { formula: Formula & { tag: "eq" } }][];
  const ringOptions = { monomials: options.monomials, nonzero: numeralNonzeroProver(kernel, current, line, scope) };
  const search = prepareCommutativeRing(kernel, [goal.left, goal.right, ...equations.flatMap(([, item]) => [item.formula.left, item.formula.right])],
    current.assumptions, facts, scope, line.number, ringOptions);
  if (!search) throw new SurfaceError(line.number, "wu found no commutative ring for the goal's operations");
  const inverses = search.numeralInverses;
  const display = goalDisplayOptions(kernel, scope, [...current.locals.values()].map(item => item.formula), [goal]);

  // The atoms of the normal forms are the variables; their first
  // appearance fixes the default reading order.
  const atomTerms = new Map<string, Term>();
  const toPolynomial = (left: Term, right: Term): AtomPolynomial | undefined => {
    let sides: ReturnType<RingSession["normalize"]>;
    try { sides = search.normalize([left, right]); } catch (error) { if (error instanceof SurfaceError) return undefined; throw error; }
    if (!sides) return undefined;
    const result = new Map<string, { atoms: string[]; coefficient: bigint }>();
    const addItems = (items: readonly RingMonomial[], sign: bigint): boolean => {
      for (const item of items) {
        const atoms: string[] = [];
        for (const factor of inverses.body(item)) {
          if (inverses.numeral(factor) !== undefined) return false;
          const key = termCanonical(factor);
          if (!atomTerms.has(key)) atomTerms.set(key, factor);
          atoms.push(key);
        }
        atoms.sort();
        const key = atoms.join("\u0000");
        const value = (result.get(key)?.coefficient ?? 0n) + sign * (item.negative ? -1n : 1n) * inverses.coefficient(item);
        if (value === 0n) result.delete(key); else result.set(key, { atoms, coefficient: value });
      }
      return true;
    };
    if (!addItems(sides[0]!.items, 1n) || !addItems(sides[1]!.items, -1n)) {
      throw new SurfaceError(line.number, "wu reads equations with integer coefficients; state an equation with a division multiplied out");
    }
    return result;
  };
  const hypotheses: Hypothesis[] = [];
  for (const [name, item] of equations) {
    if (name.startsWith("__")) continue;
    const polynomial = toPolynomial(item.formula.left, item.formula.right);
    if (polynomial && polynomial.size > 0) hypotheses.push({ name, proof: item.proof, left: item.formula.left, right: item.formula.right, polynomial });
  }

  // A term is read when its normal form mentions only the problem's atoms.
  const known = (term: Term): boolean => {
    let normal: ReturnType<RingSession["normalize"]>;
    try { normal = search.normalize([term]); } catch { return false; }
    return !!normal && normal[0]!.items.every(item => inverses.body(item).every(factor => atomTerms.has(termCanonical(factor))));
  };
  // A side of the goal that applies a defined function the hypotheses never
  // mention, Collinear's directionCross(a, g, a, m), is opened by its
  // definition, so that the goal speaks of the hypotheses' coordinates.
  const openedLeft = hypotheses.length ? openTerm(kernel, current, goal.left, known) : undefined;
  const openedRight = hypotheses.length ? openTerm(kernel, current, goal.right, known) : undefined;
  const target = { left: openedLeft?.term ?? goal.left, right: openedRight?.term ?? goal.right };
  const restore = (proof: Proof): Proof => !openedLeft && !openedRight ? proof
    : calc(openedLeft?.proof ?? refl(goal.left), proof, symm(openedRight?.proof ?? refl(goal.right)));
  const goalPolynomial = toPolynomial(target.left, target.right);
  if (!goalPolynomial) throw new SurfaceError(line.number, "wu could not read the goal as a polynomial equation");
  // The disequalities that may discharge conditions: the named
  // nondegenerate facts, opened through their predicates, and every local
  // ¬(l = r) the ring reads.
  const witnesses: Witness[] = [];
  const named = new Set(options.nondegenerate ?? []);
  for (const name of named) {
    const local = current.locals.get(name);
    if (!local) throw new SurfaceError(line.number, `unknown local proof ${name}`);
    const read = disequality(kernel, scope, line, current, local);
    const opened = read && openDefinitions(kernel, current, read, known);
    if (!opened) throw new SurfaceError(line.number, `wu (nondegenerate := …) needs ${name} to say ¬(a = b), or ¬P for a predicate P defined by an equation; it says ${formatFormula(local.formula, display)}`);
    const polynomial = toPolynomial(opened.left, opened.right);
    if (!polynomial || polynomial.size === 0) throw new SurfaceError(line.number, `wu could not read ${name} as a polynomial disequality`);
    witnesses.push({ name, ...opened, polynomial });
  }
  for (const [name, item] of current.locals) {
    if (named.has(name) || name.startsWith("__")) continue;
    const opened = item.formula.tag === "imp" && item.formula.right.tag === "bottom" && item.formula.left.tag === "eq"
      ? { formula: item.formula, proof: item.proof, left: item.formula.left.left, right: item.formula.left.right } : undefined;
    if (!opened) continue;
    const unfolded = openDefinitions(kernel, current, opened, known);
    const polynomial = toPolynomial(unfolded.left, unfolded.right);
    if (polynomial && polynomial.size > 0) witnesses.push({ name, ...unfolded, polynomial });
  }

  // Only the hypotheses linked to the goal through shared atoms take part.
  const goalAtoms = atomsOf(goalPolynomial);
  const relevant: Hypothesis[] = [];
  const reached = new Set(goalAtoms);
  for (let changed = true; changed;) {
    changed = false;
    for (const hypothesis of hypotheses) {
      if (relevant.includes(hypothesis)) continue;
      const atoms = atomsOf(hypothesis.polynomial);
      if ([...atoms].some(atom => reached.has(atom))) {
        relevant.push(hypothesis);
        atoms.forEach(atom => reached.add(atom));
        changed = true;
      }
    }
  }
  // A hypothesis with an atom that nothing else mentions only constructs
  // that atom, as 3G = A + B + C constructs G for a goal without G: it is
  // left out, which only shrinks the search.
  for (let changed = true; changed;) {
    changed = false;
    for (const hypothesis of [...relevant]) {
      const others = relevant.filter(item => item !== hypothesis);
      const dangling = [...atomsOf(hypothesis.polynomial)].some(atom =>
        !goalAtoms.has(atom) && others.every(item => !atomsOf(item.polynomial).has(atom)));
      if (dangling) { relevant.splice(relevant.indexOf(hypothesis), 1); changed = true; }
    }
  }
  reached.clear();
  goalAtoms.forEach(atom => reached.add(atom));
  relevant.forEach(item => atomsOf(item.polynomial).forEach(atom => reached.add(atom)));

  // The variable orders to try: the one the user gives, or the heuristics.
  const atomsInPlay = [...atomTerms.keys()].filter(key => reached.has(key));
  const userOrder = options.order?.map(text => {
    const term = parseTerm(text, kernel, variables, line.number, scope);
    let normal: ReturnType<RingSession["normalize"]>;
    try { normal = search.normalize([term]); } catch { normal = undefined; }
    const items = normal?.[0]!.items;
    const body = items?.length === 1 && inverses.coefficient(items[0]!) === 1n && !items[0]!.negative ? inverses.body(items[0]!) : [];
    if (body.length !== 1) throw new SurfaceError(line.number, `wu (order := …) lists variables; ${text} is not an atom of the ring`);
    return termCanonical(body[0]!);
  });
  const ordersFor = (hypotheses: readonly Hypothesis[]): string[][] => userOrder
    ? [orderWithTop(atomsInPlay, hypotheses, userOrder)] : heuristicOrders(atomsInPlay, hypotheses);

  interface Attempt {
    readonly hypotheses: readonly Hypothesis[];
    readonly order: readonly string[];
    readonly ring: PolynomialRing;
    readonly reduction: WuReduction;
    readonly factors?: readonly Factor[];
  }
  let first: Attempt | undefined;
  let chosen: Attempt | undefined;
  let budget: string | undefined;
  // The order with the fewest conditions left, then the smallest ones,
  // then the smallest certificate.
  const cost = (item: Attempt): [number, number] => {
    const left = item.factors!.filter(factor => factor.source.kind === "condition");
    return [left.length, left.reduce((sum, factor) => sum + factor.polynomial.size, 0) * 1_000_000 +
      item.reduction.cofactors.reduce((sum, cofactor) => sum + cofactor.size, item.reduction.multiplier.size)];
  };
  const better = (found: Attempt): boolean => !chosen || cost(found)[0] < cost(chosen)[0] ||
    (cost(found)[0] === cost(chosen)[0] && cost(found)[1] < cost(chosen)[1]);
  // Each order is tried with the plain triangulation first, and with the
  // simplified chain when the plain one leaves a condition. When every
  // attempt leaves one, the search tries again without each hypothesis in
  // turn: an extra equation can steer the triangulation to a pivot that is
  // not needed, as a proved x(h) = … does for the y-coordinate.
  const attemptWith = (hypotheses: readonly Hypothesis[], orders: readonly (readonly string[])[]): boolean => {
    let leftOver = true;
    for (const [order, simplify] of orders.flatMap(order => [[order, false], [order, true]] as const)) {
      if (simplify && !leftOver) continue;
      // A polynomial of the search past the normalizer's budget could not be
      // checked within it, so the search stops there too.
      const ring = new PolynomialRing(order.length, options.monomials);
      const index = new Map(order.map((key, position) => [key, position] as const));
      const convert = (polynomial: AtomPolynomial): Polynomial | undefined => {
        let result = ring.zero();
        for (const { atoms, coefficient } of polynomial.values()) {
          const exponents = Array(order.length).fill(0);
          for (const atom of atoms) {
            const position = index.get(atom);
            if (position === undefined) return undefined;
            exponents[position] += 1;
          }
          result = ring.add(result, ring.monomial(exponents, coefficient));
        }
        return result;
      };
      leftOver = true;
      let reduction: WuReduction;
      try {
        reduction = reduceByChain(ring, hypotheses.map(item => convert(item.polynomial)!), convert(goalPolynomial)!, { simplify });
      } catch (error) {
        if (error instanceof WuBudgetError) { budget ??= error.message; continue; }
        throw error;
      }
      debug(`attempt ${hypotheses.map(item => item.name).join(",")} simplify=${simplify}: remainder ${reduction.remainder.size} terms, multiplier ${
        reduction.multiplier.size}, cofactors ${reduction.cofactors.map(item => item.size).join("/")}`);
      const attempt: Attempt = { hypotheses, order, ring, reduction };
      first ??= attempt;
      if (reduction.remainder.size > 0) continue;
      const witnessPolynomials = witnesses.flatMap(item => {
        const polynomial = convert(item.polynomial);
        return polynomial ? [{ witness: item, polynomial }] : [];
      });
      const found: Attempt = { ...attempt, factors: factorInitials(ring, reduction, witnessPolynomials) };
      leftOver = cost(found)[0] > 0;
      if (better(found)) chosen = found;
      if (!leftOver) return true;
    }
    return false;
  };
  if (!attemptWith(relevant, ordersFor(relevant)) && relevant.length > 1) {
    for (const dropped of relevant) {
      const fewer = relevant.filter(item => item !== dropped);
      if (attemptWith(fewer, ordersFor(fewer).slice(0, 1))) break;
    }
  }
  const atomText = (key: string): string => formatTerm(atomTerms.get(key)!, display);
  // A polynomial shown to the user as an equation of its positive and
  // negative parts, A = B, with the numerals and products as written.
  const readable = (polynomial: Polynomial, order: readonly string[]): [Term, Term] => {
    const part = (sign: bigint): Term => displayTerm(search, order, atomTerms, new Map([...polynomial]
      .filter(([, value]) => value * sign > 0n).map(([key, value]) => [key, value * sign] as const)),
    value => ringNumeral(kernel, scope, nat(value), search.ring, line.number));
    return [part(1n), part(-1n)];
  };
  if (!chosen) {
    if (!first) throw new SurfaceError(line.number, `wu stopped: ${budget}; raise the budget with wu (monomials := N)`);
    const ordered = first.order.map(atomText).join(" < ");
    const [left, right] = readable(first.reduction.remainder, first.order);
    const names = first.hypotheses.map(item => item.name).join(", ");
    throw new SurfaceError(line.number, `wu: the goal is not a consequence of ${names || "the local equations"
    } by Wu's method: in the order ${ordered}, the goal reduces to ${formatFormula(eq(left, right), display)
    }, which is not an identity${userOrder ? "" : "; if it should follow, give the dependent variables with wu (order := […])"}`);
  }
  const { ring, order, reduction } = chosen;
  const used = chosen.hypotheses;
  debug(`order ${chosen.order.map(atomText).join(" < ")}; multiplier terms ${reduction.multiplier.size}; factors ${
    chosen.factors!.map(factor => `${factor.source.kind}^${factor.multiplicity}`).join(" ")}`);
  const factors = chosen.factors!;
  const termOf = (polynomial: Polynomial): Term => polynomialTerm(search, order, atomTerms, polynomial);

  // The conditions left over are goals, unless the numeral prover closes
  // them; with (nondegenerate := …) given, they are an error.
  const conditions = factors.filter(factor => factor.source.kind === "condition").map(factor => {
    const [left, right] = readable(factor.polynomial, order);
    return { factor, left, right, formula: not(eq(left, right)) };
  });
  const prover = numeralNonzeroProver(kernel, current, line, scope);
  const open = conditions.filter(condition => {
    const local = [...current.locals.values()].find(item => formulaEquals(item.formula, condition.formula));
    const proof = local?.proof ?? prover(condition.formula);
    if (proof) (condition as { proof?: Proof }).proof = proof;
    return !proof;
  });
  if (options.nondegenerate && open.length) {
    throw new SurfaceError(line.number, `wu needs a non-degeneracy condition: ${open.map(item => formatFormula(item.formula, display)).join(", ")
    } ${open.length === 1 ? "is" : "are"} not implied by ${[...named].join(", ") || "the listed facts"}`);
  }

  // The proof, under the assumptions ¬(f = 0) for every factor f.
  const ops = search.operations;
  const zero = search.ring.zero;
  const plus = (a: Term, b: Term): Term => app(ops.call2, ops.add, a, b);
  const times = (a: Term, b: Term): Term => app(ops.call2, ops.mul, a, b);
  const minus = (a: Term): Term => app(ops.call1, ops.neg, a);
  const expanded = factors.flatMap(factor => Array.from({ length: factor.multiplicity }, () => factor));
  const factorTerms = factors.map(factor => factor.source.kind === "numeral"
    ? ringNumeral(kernel, scope, nat(factor.source.value), search.ring, line.number) : termOf(factor.polynomial));
  const nonzero = factorTerms.map(term => not(eq(term, zero)));
  const assumed = nonzero.filter((formula, index) => factors[index]!.source.kind !== "numeral" &&
    !current.assumptions.some(item => formulaEquals(item, formula)));
  const assumptions = [...current.assumptions, ...assumed];
  const session = prepareCommutativeRing(kernel, [target.left, target.right, ...used.flatMap(item => [item.left, item.right])],
    assumptions, facts, scope, line.number, { monomials: options.monomials, nonzero: premise => {
      const index = assumed.findIndex(formula => formulaEquals(formula, premise));
      return index >= 0 ? assume(assumed[index]!) : ringOptions.nonzero(premise);
    } });
  if (!session) throw new SurfaceError(line.number, "wu found no commutative ring for the goal's operations");
  const product = expanded.reduce((result, factor) => ring.mul(result, factor.polynomial), ring.constant(1n));
  const scale = ring.constantValue(ring.divide(product, reduction.multiplier) ?? ring.constant(0n));
  if (!scale) throw new Error("internal error: the factors of the initials do not divide their product");
  const combination = used.flatMap((hypothesis, index) => {
    const cofactor = ring.scale(reduction.cofactors[index]!, scale);
    return cofactor.size ? [congr(ops.call2, refl(ops.mul), refl(polynomialTerm(search, order, atomTerms, cofactor, true)), hypothesis.proof)] : [];
  });
  const sides = (index: number): [Term, Term] => {
    let left = target.left;
    let right = target.right;
    for (let at = expanded.length - 1; at >= index; at -= 1) {
      const term = factorTerms[factors.indexOf(expanded[at]!)]!;
      left = times(term, left);
      right = times(term, right);
    }
    return [left, right];
  };
  const budgetNote = `; raise the budget with wu (monomials := N), now ${options.monomials}`;
  let proof: Proof | undefined;
  {
    const [left, right] = sides(0);
    if (combination.length === 0) {
      const normal = session.normalize([left, right]);
      if (normal && termEquals(normal[0]!.term, normal[1]!.term)) proof = calc(normal[0]!.proof, symm(normal[1]!.proof));
    } else {
      proof = closeByRingCombination(kernel, session, left, right, balancedSum(combination, (a, b) => congr(ops.call2, refl(ops.add), a, b)), assumptions);
    }
    if (!proof) throw new SurfaceError(line.number, `wu's certificate did not check by ring${budgetNote}`);
  }
  debug("certificate checked");
  const cancellationLaws = fieldLawIndex(kernel, ops.call2).cancellation;
  const inverseLaws = new Map<number, { readonly inverse: Term; readonly law: Proof }>();
  const inverseOf = (index: number): { readonly inverse: Term; readonly law: Proof } => {
    const cached = inverseLaws.get(index);
    if (cached) return cached;
    const divisor = factorTerms[index]!;
    const source = factors[index]!.source;
    if (source.kind === "numeral") {
      // A numeral's inverse comes from dividing by it, as linear_combination
      // reads (1:R) / (k:R); its law k · k⁻¹ = 1 needs k ≠ 0 from the
      // numeral prover.
      for (const law of fieldLawIndex(kernel, ops.call2).division) {
        const operation = law.left.args[0]!;
        if (freeTermVariables(operation).size > 0) continue;
        try { session.normalize([app(ops.call2, operation, session.ring.one, divisor)]); } catch { continue; }
        const pair = session.numeralInverses.of(source.value);
        const cancellation = session.numeralInverses.cancellation(source.value);
        if (pair && cancellation) {
          const result = { inverse: pair.inverse, law: cancellation };
          inverseLaws.set(index, result);
          return result;
        }
      }
    }
    for (const law of cancellationLaws) {
      if (context.visibility && !context.visibility.declaration(law.name)) continue;
      const [x, y] = [law.left.args[1]!, law.left.args[2]!];
      const [pattern, base] = x.tag === "app" ? [x, y] : [y, x];
      if (base.tag !== "var" || pattern.tag !== "app") continue;
      if ([...freeTermVariables(pattern)].some(name => name !== base.name && law.variableSet.has(name))) continue;
      const inverse = substituteTerm(pattern, base.name, divisor);
      const found = session.numeralInverses.inverseLaw(inverse);
      if (found?.proof && termEquals(found.divisor, divisor)) {
        const result = { inverse, law: found.proof };
        inverseLaws.set(index, result);
        return result;
      }
    }
    throw new SurfaceError(line.number, `wu found no inverse law f · f⁻¹ = 1 in scope to cancel ${formatTerm(divisor, display)}; it needs a field`);
  };
  for (let index = 0; index < expanded.length; index += 1) {
    const { inverse, law } = inverseOf(factors.indexOf(expanded[index]!));
    const [left, right] = sides(index + 1);
    const difference = minus(plus(left, minus(right)));
    const combined = congr(ops.call2, refl(ops.add),
      congr(ops.call2, refl(ops.mul), refl(inverse), proof!),
      congr(ops.call2, refl(ops.mul), refl(difference), law));
    proof = closeByRingCombination(kernel, session, left, right, combined, assumptions);
    if (!proof) throw new SurfaceError(line.number, `wu could not cancel ${formatTerm(factorTerms[factors.indexOf(expanded[index]!)]!, display)}${budgetNote}`);
  }

  debug("initials cancelled");
  // Discharge ¬(f = 0) for each factor: from a witness ¬(l = r), from the
  // numeral prover, or from a condition ¬(A = B) proved or left as a goal.
  const fromDisequality = (factorTerm: Term, left: Term, right: Term, disequality: Proof): Proof | undefined => {
    const vanishes = eq(factorTerm, zero);
    const equal = closeByRingCombination(kernel, search, left, right, assume(vanishes), [...current.assumptions, vanishes]);
    return equal && impIntro(vanishes, impElim(disequality, equal));
  };
  const discharge = (body: Proof, supplied: ReadonlyMap<number, Proof>): Proof => {
    let result = body;
    factors.forEach((factor, index) => {
      const formula = nonzero[index]!;
      if (!assumed.includes(formula)) return;
      let evidence: Proof | undefined;
      if (factor.source.kind === "witness") {
        const witness = factor.source.witness;
        evidence = fromDisequality(factorTerms[index]!, witness.left, witness.right, witness.proof);
      } else {
        const condition = conditions.find(item => item.factor === factor)!;
        const given = supplied.get(index) ?? (condition as { proof?: Proof }).proof;
        evidence = given && fromDisequality(factorTerms[index]!, condition.left, condition.right, given);
      }
      if (!evidence) throw new SurfaceError(line.number, `wu could not prove ${formatFormula(formula, display)}`);
      result = impElim(impIntro(formula, result), evidence);
    });
    return result;
  };
  if (open.length === 0) {
    close(line, restore(discharge(proof!, new Map())));
    return;
  }
  const body = proof!;
  replaceWith(line, open.map(condition => ({ goal: condition.formula })), proofs => {
    const supplied = new Map<number, Proof>();
    open.forEach((condition, index) => supplied.set(factors.indexOf(condition.factor), proofs[index]!));
    return restore(discharge(body, supplied));
  });
}

function atomsOf(polynomial: AtomPolynomial): Set<string> {
  return new Set([...polynomial.values()].flatMap(item => item.atoms));
}

/**
 * The default variable orders, lowest first. A hypothesis `t = p`, with the
 * atom t alone in one monomial and nowhere else, defines t, as
 * distanceSquared(o, a) = (x(a) − x(o))² + ⋯ does: defined atoms go
 * highest, and elsewhere stand for the atoms of their definitions. Of the
 * rest, an atom in fewer hypotheses is more likely constructed than free,
 * so it goes higher; ties go by first appearance, later higher. Further
 * orders use first appearance alone, and the ties reversed.
 */
function heuristicOrders(atoms: readonly string[], hypotheses: readonly Hypothesis[]): string[][] {
  const definitions = new Map<string, Set<string>>();
  const defining = new Set<Hypothesis>();
  for (const hypothesis of hypotheses) {
    for (const [key, { atoms: factors, coefficient }] of hypothesis.polynomial) {
      if (factors.length !== 1 || (coefficient !== 1n && coefficient !== -1n)) continue;
      const atom = factors[0]!;
      if (definitions.has(atom)) continue;
      const elsewhere = [...hypothesis.polynomial].some(([other, item]) => other !== key && item.atoms.includes(atom));
      if (elsewhere) continue;
      definitions.set(atom, new Set([...hypothesis.polynomial.values()].flatMap(item => item.atoms).filter(other => other !== atom)));
      defining.add(hypothesis);
      break;
    }
  }
  const expand = (atom: string, seen = new Set<string>()): string[] => {
    const body = definitions.get(atom);
    if (!body || seen.has(atom)) return [atom];
    seen.add(atom);
    return [...body].flatMap(other => expand(other, seen));
  };
  const count = new Map<string, number>();
  const first = new Map<string, number>();
  let position = 0;
  hypotheses.forEach(hypothesis => {
    for (const atom of orderedAtoms(hypothesis.polynomial)) if (!first.has(atom)) first.set(atom, position++);
    if (defining.has(hypothesis)) return;
    for (const atom of new Set(orderedAtoms(hypothesis.polynomial).flatMap(item => expand(item)))) count.set(atom, (count.get(atom) ?? 0) + 1);
  });
  const appearance = (atom: string): number => first.get(atom) ?? -1;
  const free = atoms.filter(atom => !definitions.has(atom));
  const defined = atoms.filter(atom => definitions.has(atom));
  const byCount = [...free].sort((a, b) => (count.get(b) ?? Infinity) - (count.get(a) ?? Infinity) || appearance(a) - appearance(b));
  const reversedTies = [...free].sort((a, b) => (count.get(b) ?? Infinity) - (count.get(a) ?? Infinity) || appearance(b) - appearance(a));
  const byAppearance = [...atoms].sort((a, b) => appearance(a) - appearance(b));
  // The same counts with every hypothesis counted as written.
  const plain = new Map<string, number>();
  hypotheses.forEach(hypothesis => new Set(orderedAtoms(hypothesis.polynomial)).forEach(atom => plain.set(atom, (plain.get(atom) ?? 0) + 1)));
  const plainCount = [...atoms].sort((a, b) => (plain.get(b) ?? Infinity) - (plain.get(a) ?? Infinity) || appearance(a) - appearance(b));
  const plainReversed = [...atoms].sort((a, b) => (plain.get(b) ?? Infinity) - (plain.get(a) ?? Infinity) || appearance(b) - appearance(a));
  const seen = new Set<string>();
  return [[...byCount, ...defined], [...reversedTies, ...defined], plainCount, plainReversed, byAppearance].filter(order => {
    const key = order.join("\u0001");
    if (seen.has(key)) return false;
    seen.add(key);
    return true;
  });
}

/** The atoms of a hypothesis in the order the normal form lists them. */
function orderedAtoms(polynomial: AtomPolynomial): string[] {
  const result: string[] = [];
  for (const item of polynomial.values()) for (const atom of item.atoms) if (!result.includes(atom)) result.push(atom);
  return result;
}

/** The user's dependent variables last, in the order given; the rest by the heuristic below them. */
function orderWithTop(atoms: readonly string[], hypotheses: readonly Hypothesis[], top: readonly string[]): string[] {
  const below = heuristicOrders(atoms, hypotheses)[0]!.filter(atom => !top.includes(atom));
  return [...below, ...top.filter((atom, index) => top.indexOf(atom) === index)];
}

/**
 * The factors of the multiplier c = Π Iⱼ^eⱼ: each initial is divided by the
 * witnesses' polynomials as often as they divide it; what is left is a
 * numeral, or a numeral times a polynomial that becomes a condition.
 */
function factorInitials(
  ring: PolynomialRing, reduction: WuReduction,
  witnesses: readonly { readonly witness: Witness; readonly polynomial: Polynomial }[],
): Factor[] {
  const factors: Factor[] = [];
  const add = (polynomial: Polynomial, multiplicity: number, source: Factor["source"]): void => {
    const existing = factors.findIndex(factor => ring.equal(factor.polynomial, polynomial) ||
      ring.equal(factor.polynomial, ring.neg(polynomial)));
    if (existing >= 0) {
      factors[existing] = { ...factors[existing]!, multiplicity: factors[existing]!.multiplicity + multiplicity };
      return;
    }
    factors.push({ polynomial, multiplicity, source });
  };
  const primitive = witnesses.map(item => {
    const content = ring.content(item.polynomial);
    return { ...item, primitive: divideContent(ring, item.polynomial, content) };
  }).filter(item => ring.constantValue(item.primitive) === undefined);
  reduction.chain.forEach((element, index) => {
    const exponent = reduction.exponents[index]!;
    if (exponent === 0) return;
    let rest = element.initial;
    for (const item of primitive) {
      for (;;) {
        const quotient = ring.divide(rest, item.primitive);
        if (!quotient) break;
        rest = quotient;
        add(item.polynomial, exponent, { kind: "witness", witness: item.witness });
      }
    }
    const value = ring.constantValue(rest);
    if (value !== undefined) {
      const magnitude = value < 0n ? -value : value;
      if (magnitude !== 1n) add(ring.constant(magnitude), exponent, { kind: "numeral", value: magnitude });
      return;
    }
    const content = ring.content(rest);
    if (content !== 1n) add(ring.constant(content), exponent, { kind: "numeral", value: content });
    add(divideContent(ring, rest, content), exponent, { kind: "condition" });
  });
  return factors;
}

function divideContent(ring: PolynomialRing, polynomial: Polynomial, content: bigint): Polynomial {
  if (content <= 1n) return polynomial;
  return new Map([...polynomial].map(([key, value]) => [key, value / content] as const));
}

/**
 * A polynomial as a ring term, in the normal form's own monomials: the
 * terms with the highest variables first.
 */
function polynomialTerm(session: RingSession, order: readonly string[], atoms: ReadonlyMap<string, Term>, polynomial: Polynomial, balanced = false): Term {
  const ops = session.operations;
  // Factors and monomials in the order the atoms were first read, so that
  // x(a) comes before y(c) as the statement wrote them.
  const rank = new Map([...atoms.keys()].map((key, index) => [key, index] as const));
  const monomials = [...polynomial].map(([key, value]) => {
    const factors = exponentsOf(key).flatMap((power, index) => Array.from({ length: power }, () => order[index]!))
      .sort((a, b) => rank.get(a)! - rank.get(b)!);
    return { factors, value };
  }).sort((a, b) => {
    for (let index = 0; index < Math.min(a.factors.length, b.factors.length); index += 1) {
      const difference = rank.get(a.factors[index]!)! - rank.get(b.factors[index]!)!;
      if (difference) return difference;
    }
    return b.factors.length - a.factors.length;
  }).map(({ factors, value }) =>
    session.numeralInverses.monomial(value < 0n ? -value : value, factors.map(key => atoms.get(key)!), value < 0n));
  if (monomials.length === 0) return session.ring.zero;
  return balanced ? balancedSum(monomials, (a, b) => app(ops.call2, ops.add, a, b))
    : monomials.reduce((a, b) => app(ops.call2, ops.add, a, b));
}

/**
 * A sum as a balanced tree: the normalizer merges sorted polynomials, and
 * merging a long sum pairwise costs far less than one summand at a time.
 */
function balancedSum<T>(items: readonly T[], combine: (a: T, b: T) => T): T {
  if (items.length === 1) return items[0]!;
  const middle = Math.floor(items.length / 2);
  return combine(balancedSum(items.slice(0, middle), combine), balancedSum(items.slice(middle), combine));
}

/**
 * A fact read as ¬(l = r): directly, or ¬P(…) for a predicate P whose
 * definition is an equation, opened through the definition.
 */
function disequality(kernel: Kernel, scope: SurfaceScope, line: SourceLine, current: TacticGoal, local: LocalProof):
  { readonly formula: Formula; readonly proof: Proof; readonly left: Term; readonly right: Term } | undefined {
  const formula = local.formula;
  if (formula.tag !== "imp" || formula.right.tag !== "bottom") return undefined;
  const inner = formula.left;
  if (inner.tag === "eq") return { formula, proof: local.proof, left: inner.left, right: inner.right };
  const opening = atomOpeningRule(kernel, scope, line.number, inner);
  if (!opening) return undefined;
  let unfolded: { readonly formula: Formula; readonly fold: Proof };
  try { unfolded = unfoldGoal(kernel, opening.rule, inner, current.assumptions, line.number); } catch { return undefined; }
  if (unfolded.formula.tag !== "eq") return undefined;
  const body = unfolded.formula;
  const opened = not(body);
  // ¬P and (body → P) give ¬body.
  const proof = impIntro(body, impElim(local.proof, impElim(unfolded.fold, assume(body))));
  return { formula: opened, proof, left: body.left, right: body.right };
}

type Disequality = { readonly formula: Formula; readonly proof: Proof; readonly left: Term; readonly right: Term };

/**
 * A disequality whose sides apply defined functions, ¬(directionCross(a, b,
 * a, c) = 0), with those sides opened by their definitions, a few layers
 * deep, until they are polynomials in the problem's atoms. The definition's
 * typing premises are met by local facts; a side that cannot be opened
 * stays as it is.
 */
function openDefinitions(kernel: Kernel, current: TacticGoal, fact: Disequality, known: (term: Term) => boolean): Disequality {
  const left = openTerm(kernel, current, fact.left, known);
  const right = openTerm(kernel, current, fact.right, known);
  if (!left && !right) return fact;
  const newLeft = left?.term ?? fact.left;
  const newRight = right?.term ?? fact.right;
  const opened = eq(newLeft, newRight);
  // ¬(l = r) and l = l', r = r' give ¬(l' = r').
  const toOld = trans(left ? left.proof : refl(fact.left), trans(assume(opened), right ? symm(right.proof) : refl(fact.right)));
  return { formula: not(opened), proof: impIntro(opened, impElim(fact.proof, toOld)), left: newLeft, right: newRight };
}

/**
 * A term that applies a defined function and mentions atoms the problem
 * does not know, opened by the function's definition a few layers deep:
 * the opened term and the proof that the two are equal. The definition's
 * typing premises are met by local facts; undefined when nothing opens.
 */
function openTerm(kernel: Kernel, current: TacticGoal, term: Term, known: (term: Term) => boolean): { readonly term: Term; readonly proof: Proof } | undefined {
  const once = (item: Term): { readonly term: Term; readonly proof: Proof } | undefined => {
    if (item.tag !== "app" || known(item)) return undefined;
    const record = kernel.definitions.get(item.fn);
    if (!record || record.kind !== "function" || record.parameters.length !== item.args.length) return undefined;
    let proof: Proof = at(definition(item.fn), ...item.args);
    for (;;) {
      let statement: Formula;
      try { statement = kernel.checkProof(proof, current.assumptions); } catch { return undefined; }
      if (statement.tag === "eq") return termEquals(statement.left, item) ? { term: statement.right, proof } : undefined;
      if (statement.tag !== "imp") return undefined;
      const premise = statement.left;
      const local = [...current.locals.values()].find(fact => formulaEquals(fact.formula, premise));
      const evidence = local?.proof ?? (current.assumptions.some(fact => formulaEquals(fact, premise)) ? assume(premise) : undefined);
      if (!evidence) return undefined;
      proof = impElim(proof, evidence);
    }
  };
  let result: { term: Term; proof: Proof } | undefined;
  for (let depth = 0; depth < 3; depth += 1) {
    const next = once(result?.term ?? term);
    if (!next) break;
    result = { term: next.term, proof: result ? trans(result.proof, next.proof) : next.proof };
  }
  return result;
}

/**
 * A polynomial with nonnegative coefficients as the user would write it:
 * numerals in the ring's notation and products associated to the left.
 */
function displayTerm(session: RingSession, order: readonly string[], atoms: ReadonlyMap<string, Term>, polynomial: Polynomial, numeral: (value: bigint) => Term): Term {
  const ops = session.operations;
  const rank = new Map([...atoms.keys()].map((key, index) => [key, index] as const));
  const monomials = [...polynomial].map(([key, value]) => ({
    factors: exponentsOf(key).flatMap((power, index) => Array.from({ length: power }, () => order[index]!))
      .sort((a, b) => rank.get(a)! - rank.get(b)!),
    value,
  })).sort((a, b) => {
    for (let index = 0; index < Math.min(a.factors.length, b.factors.length); index += 1) {
      const difference = rank.get(a.factors[index]!)! - rank.get(b.factors[index]!)!;
      if (difference) return difference;
    }
    return b.factors.length - a.factors.length;
  }).map(({ factors, value }) => {
    const terms = [...(value === 1n && factors.length ? [] : [numeral(value)]), ...factors.map(key => atoms.get(key)!)];
    return terms.reduce((a, b) => app(ops.call2, ops.mul, a, b));
  });
  if (monomials.length === 0) return session.ring.zero;
  return monomials.reduce((a, b) => app(ops.call2, ops.add, a, b));
}
