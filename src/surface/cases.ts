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
import type { Binder, SourceLine } from "./syntax.ts";
import { parseInductionBranch, shortName, splitTacticLine, successorCasePresentation } from "./theorems.ts";
import type { LocalProof, ParsedRequirement, TacticGoal } from "./theorems.ts";
import { elaborateTacticTheorem } from "./tactic-engine.ts";
import { atomOpeningRule, unfoldThroughout } from "./tactic-support.ts";
import { naturalLinearArithmeticPresentation } from "./natural-arithmetic.ts";
import { defaultSimpRules, resolveOptional } from "./resolution.ts";

export function elaborateCase(
  kernel: Kernel,
  line: SourceLine,
  scriptLines: readonly SourceLine[],
  goal: Formula,
  motive: Formula,
  inductionVariable: string,
  outerAssumptions: readonly Formula[],
  requirements: readonly ParsedRequirement[],
  outerBinders: readonly Binder[],
  datatype: DatatypeRecord,
  parameters: readonly Term[],
  scope: SurfaceScope,
): { readonly case: Extract<Proof, { rule: "induction" }>["cases"][number]; readonly trace: TacticTrace } {
  const branch = parseInductionBranch(kernel, line, datatype, scope);
  const branchTerm = app(branch.constructor.name, ...branch.fields.map(v));
  const constructorGoal = substituteFormula(goal, inductionVariable, branchTerm);
  const sugar = branch.successorSugar
    ? successorCasePresentation(kernel, line.number, scope, goal, inductionVariable, branch.fields[0]!, datatype.predicate) : undefined;
  const branchGoal = sugar?.goal ?? constructorGoal;
  const recursive = branch.constructor.recursiveFields.map((fieldIndex, index) => ({
    field: branch.fields[fieldIndex]!, name: branch.hypotheses[index]!,
    formula: substituteFormula(motive, inductionVariable, v(branch.fields[fieldIndex]!)),
  }));
  const inductionAssumptions = branch.fields.flatMap((field, fieldIndex) => {
    const recursiveIndex = branch.constructor.recursiveFields.indexOf(fieldIndex);
    if (recursiveIndex >= 0) {
      const hypothesis = recursive[recursiveIndex]!;
      return [pred(datatype.predicate, ...parameters, v(field)), hypothesis.formula];
    }
    const parameterField = branch.constructor.parameterFields?.find(item => item.field === fieldIndex);
    return parameterField ? [pred("in", v(field), parameters[parameterField.parameter]!)] : [];
  });
  const assumptions = [...inductionAssumptions, ...outerAssumptions];
  const locals = new Map<string, LocalProof>();
  requirements.forEach((requirement, index) => {
    const name = requirement.name ?? `requirement${index + 1}`;
    locals.set(name, { formula: requirement.formula, proof: assume(requirement.formula) });
  });
  recursive.forEach(item => {
    let proof: Proof = assume(item.formula);
    let formula = item.formula;
    for (const assumption of outerAssumptions) {
      if (formula.tag !== "imp" || !formulaEquals(formula.left, assumption)) {
        throw new SurfaceError(line.number, `internal induction motive mismatch for ${item.name}`);
      }
      proof = impElim(proof, assume(assumption));
      formula = formula.right;
    }
    locals.set(item.name, { formula, proof });
  });
  branch.fields.forEach((field, fieldIndex) => {
    const typeFormula = inductionAssumptions.find(formula => formula.tag === "pred" &&
      formula.args.some(argument => argument.tag === "var" && argument.name === field));
    if (typeFormula) {
      let localName = `h_${field}`;
      while (locals.has(localName)) localName += "_";
      locals.set(localName, { formula: typeFormula, proof: assume(typeFormula) });
    }
  });
  try {
    const script = elaborateTacticTheorem(kernel, "", [], [], [], branchGoal, scriptLines, scope, {
      assumptions,
      locals,
      variables: new Set([...outerBinders.map(item => item.name), ...branch.fields]),
    })!;
    return { case: {
      constructor: branch.constructor.name,
      fields: [...branch.fields],
      proof: outerAssumptions.reduceRight<Proof>(
        (result, assumption) => impIntro(assumption, result),
        sugar ? sugar.transport(script.proof) : script.proof,
      ),
    }, trace: script.trace };
  } catch (error) {
    if (error instanceof SurfaceError) throw error;
    throw new SurfaceError(line.number, error instanceof Error ? error.message : String(error));
  }
}

/**
 * The local facts the arithmetic tactics hand the refinement prover so an
 * opaque atom such as cardinality(X) can be typed from context: predicate
 * facts, Nat(t), t ∈ ℕ or Finite(X), and conjunctions of them. The prover
 * indexes these directly and feeds them to library typing rules such as
 * cardinality.nat. The proofs are the stored local proof objects, so the
 * prepared prover is found in its cache on every later call in the goal.
 */
/**
 * The goal and the facts of `tauto` with every set-builder membership atom
 * they mention opened one layer by its membership law, and membership in
 * compound sets by the default laws; undefined when nothing opens. The
 * lift turns a proof of the opened goal into one of the goal.
 */
/**
 * The conjuncts a set-builder's definition states for each membership fact
 * in it: x ∈ H ∩ K gives x ∈ H and x ∈ K, and ε ∈ ℝ⁺ gives ε ∈ ℝ and
 * 0 < ε, each with its proof through the membership law.
 */
export function openedMembershipFacts(
  kernel: Kernel, scope: SurfaceScope, line: number, locals: ReadonlyMap<string, LocalProof>, assumptions: readonly Formula[],
): LocalProof[] {
  const opened: LocalProof[] = [];
  const conjuncts = (proof: Proof, formula: Formula): void => {
    if (formula.tag === "and") {
      conjuncts(andElimLeft(proof), formula.left);
      conjuncts(andElimRight(proof), formula.right);
    } else if (formula.tag === "pred") opened.push({ formula, proof });
  };
  for (const local of locals.values()) {
    if (local.formula.tag !== "pred" || local.formula.pred !== "in") continue;
    const opening = atomOpeningRule(kernel, scope, line, local.formula);
    if (!opening || opening.guards) continue;
    try {
      const law = kernel.checkProof(opening.rule, assumptions);
      if (law.tag !== "iff" || !formulaEquals(law.left, local.formula) || law.right.tag !== "and") continue;
      conjuncts(impElim(iffElimLeft(opening.rule), local.proof), law.right);
    } catch { /* not a law at this fact */ }
  }
  // A member of a subset is a member of the larger set: x ∈ S under
  // S ∈ 𝒫(ℝ) or S ⊆ ℝ gives x ∈ ℝ, as the notation reads x.
  const known: LocalProof[] = [...locals.values(), ...assumptions.map(formula => ({ formula, proof: assume(formula) })), ...opened];
  const powersetLaw = resolveOptional("powerset.membership_iff", scope, candidate => kernel.theorems.has(candidate));
  const subsets: { readonly set: Term; readonly superset: Term; readonly proof: Proof }[] = [];
  for (const fact of known) {
    const formula = fact.formula;
    if (formula.tag !== "pred" || formula.args.length !== 2) continue;
    if (shortName(formula.pred) === "Subset") subsets.push({ set: formula.args[0]!, superset: formula.args[1]!, proof: fact.proof });
    else if (powersetLaw && formula.pred === "in" && formula.args[1]!.tag === "app" && shortName(formula.args[1]!.fn) === "powerset" &&
        formula.args[1]!.args.length === 1) {
      try {
        const proof = impElim(iffElimLeft(at(theorem(powersetLaw), formula.args[0]!, formula.args[1]!.args[0]!)), fact.proof);
        subsets.push({ set: formula.args[0]!, superset: formula.args[1]!.args[0]!, proof });
      } catch { /* not the library's powerset */ }
    }
  }
  if (subsets.length) for (const fact of known) {
    const formula = fact.formula;
    if (formula.tag !== "pred" || formula.pred !== "in" || formula.args.length !== 2) continue;
    for (const subset of subsets) {
      if (!termEquals(subset.set, formula.args[1]!)) continue;
      try {
        const subsetFormula = kernel.checkProof(subset.proof, assumptions);
        if (subsetFormula.tag !== "pred") continue;
        const law = at(definition(subsetFormula.pred), ...subsetFormula.args);
        const proof = impElim(forallElim(impElim(iffElimLeft(law), subset.proof), formula.args[0]!), fact.proof);
        const result = kernel.checkProof(proof, assumptions);
        if (result.tag === "pred" && result.pred === "in") opened.push({ formula: result, proof });
      } catch { /* not the subset law */ }
    }
  }
  return opened;
}

/** The predicate symbols the goal and the facts mention. */
export function predicatesInPlay(current: TacticGoal): Set<string> {
  const names = new Set<string>();
  const scan = (formula: Formula): void => {
    switch (formula.tag) {
      case "pred": names.add(formula.pred); break;
      case "and": case "or": case "imp": case "iff": scan(formula.left); scan(formula.right); break;
      case "forall": case "exists": scan(formula.body); break;
      default: break;
    }
  };
  scan(current.goal);
  for (const local of current.locals.values()) scan(local.formula);
  return names;
}

/** The set-builder definitions with a membership law that the goal or a fact mentions. */
export function setBuilderNames(kernel: Kernel, current: TacticGoal): Set<string> {
  const names = new Set<string>();
  const scanTerm = (term: Term): void => {
    if (term.tag !== "app") return;
    const record = kernel.definitions.get(term.fn);
    if (record?.kind === "separation" && record.properties.has("membership")) names.add(term.fn);
    term.args.forEach(scanTerm);
  };
  const scanFormula = (formula: Formula): void => {
    switch (formula.tag) {
      case "pred": formula.args.forEach(scanTerm); break;
      case "eq": scanTerm(formula.left); scanTerm(formula.right); break;
      case "and": case "or": case "imp": case "iff": scanFormula(formula.left); scanFormula(formula.right); break;
      case "forall": case "exists": scanFormula(formula.body); break;
      default: break;
    }
  };
  scanFormula(current.goal);
  for (const local of current.locals.values()) scanFormula(local.formula);
  return names;
}

export function tautologyOpening(
  kernel: Kernel, current: TacticGoal, line: SourceLine, scope: SurfaceScope, visibility: ScopeVisibility | undefined,
): { readonly goal: Formula; readonly facts: Proof[]; readonly rules: Proof[]; readonly lift: (proof: Proof) => Proof } | undefined {
  const names = new Set<string>();
  const scanTerm = (term: Term): void => {
    if (term.tag !== "app") return;
    const record = kernel.definitions.get(term.fn);
    if (record?.kind === "separation" && record.properties.has("membership")) names.add(term.fn);
    term.args.forEach(scanTerm);
  };
  const scanFormula = (formula: Formula): void => {
    switch (formula.tag) {
      case "pred": formula.args.forEach(scanTerm); break;
      case "eq": scanTerm(formula.left); scanTerm(formula.right); break;
      case "and": case "or": case "imp": case "iff": scanFormula(formula.left); scanFormula(formula.right); break;
      case "forall": case "exists": scanFormula(formula.body); break;
      default: break;
    }
  };
  scanFormula(current.goal);
  for (const local of current.locals.values()) scanFormula(local.formula);
  const rules = [...[...names].map(name => definition(name, "membership")), ...defaultSimpRules(kernel, scope)];
  if (rules.length === 0) return undefined;
  const facts = [...current.locals.values()].map(item => item.proof);
  const taken = new Set([...current.variables, ...freeFormulaVariables(current.goal)]);
  const goal = unfoldThroughout(kernel, current.goal, rules, current.assumptions, facts, visibility, taken);
  let changed = Boolean(goal);
  const openedFacts: Proof[] = [];
  for (const local of current.locals.values()) {
    const step = unfoldThroughout(kernel, local.formula, rules, current.assumptions, facts, visibility, taken);
    if (step) { changed = true; openedFacts.push(step.forward(local.proof)); } else openedFacts.push(local.proof);
  }
  if (!changed) return undefined;
  return {
    goal: goal?.formula ?? current.goal, facts: openedFacts, rules,
    lift: proof => goal ? goal.backward(proof) : proof,
  };
}

/**
 * One disequality split for `arith` on ⊥: the first local `a ≠ b` whose
 * sides are literals or atoms of the local bounds, not yet split, is opened
 * by `Less.trichotomy` into `a < b ∨ a = b ∨ b < a`, the equal case closed
 * by the disequality and the strict cases refuted with `budget` further
 * splits. Undefined when no such disequality is typed as natural, or the
 * lemma is not in scope.
 */
export function arithDisequalitySplit(
  kernel: Kernel, current: TacticGoal, line: SourceLine, scope: SurfaceScope,
  visibility: ScopeVisibility | undefined, budget: number,
): Proof | undefined {
  const trichotomy = resolveOptional("Less.trichotomy", scope, candidate => kernel.theorems.has(candidate));
  if (!trichotomy) return undefined;
  const presentation = naturalLinearArithmeticPresentation(kernel, line.number, scope);
  const atoms = new Set<string>();
  const strict = new Set<string>();
  for (const local of current.locals.values()) {
    let formula = local.formula;
    if (formula.tag === "imp" && formula.right.tag === "bottom") formula = formula.left;
    if (formula.tag === "pred" && formula.args.length === 2 &&
        (formula.pred === presentation.less || formula.pred === presentation.lessEqual)) {
      formula.args.forEach(argument => atoms.add(termCanonical(argument)));
      if (formula === local.formula && formula.pred === presentation.less) strict.add(formulaCanonical(formula));
    } else if (formula.tag === "eq" && formula === local.formula) {
      atoms.add(termCanonical(formula.left));
      atoms.add(termCanonical(formula.right));
    }
  }
  const eligible = (term: Term): boolean => naturalValue(term) !== undefined || atoms.has(termCanonical(term));
  let refinements: RefinementProver | undefined;
  for (const [name, local] of current.locals) {
    const formula = local.formula;
    if (formula.tag !== "imp" || formula.right.tag !== "bottom" || formula.left.tag !== "eq") continue;
    const { left, right } = formula.left;
    if (!eligible(left) || !eligible(right)) continue;
    if (naturalValue(left) !== undefined && naturalValue(right) !== undefined) continue;
    if (strict.has(formulaCanonical(pred(presentation.less, left, right))) ||
        strict.has(formulaCanonical(pred(presentation.less, right, left)))) continue;
    refinements ??= prepareRefinementProver(kernel, current.assumptions, [
      ...arithmeticTypingFacts(current.locals),
      ...orderTypingFacts(kernel, current.locals, current.assumptions, visibility, scope),
    ], visibility);
    let instance: Proof = at(theorem(trichotomy), left, right);
    let typed = true;
    for (let premise = 0; premise < 2; premise += 1) {
      const stated = kernel.checkProof(instance, current.assumptions);
      if (stated.tag !== "imp" || stated.left.tag !== "pred" || stated.left.args.length !== 1) break;
      const evidence = refinements.prove(stated.left.args[0]!, stated.left.pred);
      if (!evidence) { typed = false; break; }
      instance = impElim(instance, evidence);
    }
    if (!typed) continue;
    const cases = kernel.checkProof(instance, current.assumptions);
    if (cases.tag !== "or") continue;
    const tag = `${budget}_${name}`;
    const locals = new Map(current.locals);
    locals.set(`__arithSplit${tag}`, { formula: cases, proof: instance });
    const script = [
      `rcases __arithSplit${tag} with __arithLess${tag} | __arithEqual${tag} | __arithGreater${tag}`,
      `. __arith_refute${budget}`,
      `. exact ${name} with __arithEqual${tag}`,
      `. __arith_refute${budget}`,
    ];
    const scriptLines = script.map(text => ({ number: line.number, text, indent: line.indent + 2 })).flatMap(splitTacticLine);
    try {
      return elaborateTacticTheorem(kernel, "", [], [], [], current.goal, scriptLines, scope,
        { assumptions: current.assumptions, locals, variables: current.variables })!.proof;
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
    }
  }
  return undefined;
}

export function arithmeticTypingFacts(locals: ReadonlyMap<string, LocalProof>): Proof[] {
  const facts: Proof[] = [];
  for (const item of locals.values()) {
    if (item.formula.tag === "pred" || item.formula.tag === "and") facts.push(item.proof);
  }
  return facts;
}

/**
 * The right side of a natural bound is a natural number once its left side
 * is one: from `a ≤ b` or `a < b` with Nat(a) provable, Nat(b) by
 * LessEqual.natural_right or Less.natural_right, so a bounded opaque atom
 * such as cardinality(X) is typed without a Finite fact. Bounds are chased
 * in rounds, so `k ≤ a` and `a ≤ b` type both a and b. The derived proofs
 * are kept per local proof object: the prepared prover is then found in its
 * cache on every later call in the goal.
 */
export function orderTypingFacts(
  kernel: Kernel, locals: ReadonlyMap<string, LocalProof>, assumptions: readonly Formula[],
  visibility: ScopeVisibility | undefined, scope: SurfaceScope,
): Proof[] {
  const lessEqualName = resolveOptional("LessEqual", scope, candidate => kernel.predicates.has(candidate));
  const lessName = resolveOptional("Less", scope, candidate => kernel.predicates.has(candidate));
  const rules = {
    lessEqual: lessEqualName && kernel.theorems.has("Grace.Core.Nat.Order.LessEqual.natural_right")
      ? theorem("Grace.Core.Nat.Order.LessEqual.natural_right") : undefined,
    less: lessName && kernel.theorems.has("Grace.Core.Nat.Order.Less.natural_right")
      ? theorem("Grace.Core.Nat.Order.Less.natural_right") : undefined,
  };
  if (!rules.lessEqual && !rules.less) return [];
  const bounds = [...locals.values()].filter(item => item.formula.tag === "pred" && item.formula.args.length === 2 &&
    ((rules.lessEqual && item.formula.pred === lessEqualName) || (rules.less && item.formula.pred === lessName)));
  if (bounds.length === 0) return [];
  const base = arithmeticTypingFacts(locals);
  const derived: Proof[] = [];
  const typedKeys = new Set<string>();
  let pending = bounds;
  for (let round = 0; pending.length > 0 && round < bounds.length; round += 1) {
    const prover = prepareRefinementProver(kernel, assumptions, [...base, ...derived], visibility);
    const remaining: LocalProof[] = [];
    for (const bound of pending) {
      const [left, right] = (bound.formula as Extract<Formula, { readonly tag: "pred" }>).args as [Term, Term];
      const rightKey = termCanonical(right);
      if (typedKeys.has(rightKey) || right.tag === "nat" || prover.prove(right, "Nat")) { typedKeys.add(rightKey); continue; }
      const typedLeft = prover.prove(left, "Nat");
      if (!typedLeft) { remaining.push(bound); continue; }
      let proof = orderTypingProofs.get(bound.proof);
      if (!proof) {
        const rule = bound.formula.tag === "pred" && bound.formula.pred === lessName ? rules.less! : rules.lessEqual!;
        proof = impElim(impElim(at(rule, left, right), typedLeft), bound.proof);
        orderTypingProofs.set(bound.proof, proof);
      }
      derived.push(proof);
      typedKeys.add(rightKey);
    }
    if (remaining.length === pending.length) break;
    pending = remaining;
  }
  return derived;
}
export const orderTypingProofs = new WeakMap<Proof, Proof>();
/**
 * Receives the facts the steps before an `induction` clause proved, from the
 * internal `__keep_facts` step, and returns the proof that closes the goal.
 */

/**
 * `formula` with every occurrence of `source` replaced by `target`, outside
 * any binder whose variable `source` mentions.
 */
export function replaceFormulaSubterm(formula: Formula, source: Term, target: Term): Formula {
  switch (formula.tag) {
    case "bottom": return formula;
    case "eq": return eq(replaceSubterm(formula.left, source, target), replaceSubterm(formula.right, source, target));
    case "pred": return pred(formula.pred, ...formula.args.map(argument => replaceSubterm(argument, source, target)));
    case "imp": return imp(replaceFormulaSubterm(formula.left, source, target), replaceFormulaSubterm(formula.right, source, target));
    case "and": return and(replaceFormulaSubterm(formula.left, source, target), replaceFormulaSubterm(formula.right, source, target));
    case "or": return or(replaceFormulaSubterm(formula.left, source, target), replaceFormulaSubterm(formula.right, source, target));
    case "iff": return iff(replaceFormulaSubterm(formula.left, source, target), replaceFormulaSubterm(formula.right, source, target));
    case "forall":
      return freeTermVariables(source).has(formula.variable) ? formula : forall(formula.variable, replaceFormulaSubterm(formula.body, source, target));
    case "exists":
      return freeTermVariables(source).has(formula.variable) ? formula : exists(formula.variable, replaceFormulaSubterm(formula.body, source, target));
  }
}

/** `term` with every occurrence of `source` replaced by `target`. */
export function replaceSubterm(term: Term, source: Term, target: Term): Term {
  if (termEquals(term, source)) return target;
  if (term.tag !== "app") return term;
  const args = term.args.map(argument => replaceSubterm(argument, source, target));
  return args.every((argument, index) => argument === term.args[index]) ? term : app(term.fn, ...args);
}
