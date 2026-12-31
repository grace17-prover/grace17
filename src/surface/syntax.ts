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

export interface SourceLine {
  /** A line a definition by a measure generated: the last source line of that definition. */
  readonly origin?: number;
  /** What a generated theorem stands for, which a failure of its proof is reported with. */
  readonly failureContext?: string;
  readonly parsedFormula?: Formula;
  /** A generated theorem header's binders, resolved already. */
  readonly parsedBinders?: readonly Binder[];
  readonly number: number;
  readonly text: string;
  readonly indent: number;
  /** The step began a bullet, `. rw h`, so it opens a branch of its own. */
  readonly bullet?: true;
  readonly columnStart?: number;
  readonly columnEnd?: number;
  readonly narrative?: ProofNarrativeEntry;
}
export interface Binder {
  readonly name: string;
  readonly type: string;
  readonly typeArguments?: readonly Term[];
  readonly implicit?: boolean;
  /** A guard written with a mixfix notation after the colon, as in `(f : A → B)` for FunctionBetween(f, A, B). */
  readonly guard?: Formula;
}

export const SIMPLE_IDENTIFIER = /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u;
// A name may end in ⁺ or ⁻ after a blackboard-bold letter alone, ℝ⁺ and
// ℚ⁻, so that superscript arithmetic such as xⁿ⁺¹ is read as before.
export const QUALIFIED_IDENTIFIER = /^(?:[ℕℤℚℝℂ][⁺⁻]|[\p{L}_][\p{L}\p{M}\p{N}_']*(?:\.[\p{L}_][\p{L}\p{M}\p{N}_']*)*)$/u;

export function malformedIdentifier(kind: string, name: string): string {
  if (/[\p{L}\p{M}\p{N}_']-[\p{L}\p{M}\p{N}_']|-[\p{L}\p{N}_]/u.test(name)) {
    return `hyphens are not permitted in ${kind} identifiers; use ${name.replaceAll("-", "_")}`;
  }
  return `malformed ${kind} name`;
}

export function surfaceType(name: string): string {
  return name === "ℕ" ? "Nat" : name;
}

export function surfaceSymbol(name: string): string {
  // Glyphs stand for declared names in every segment of a dotted reference,
  // so Grace.Cumulus.Real.Rationals.ℚ and Rationals.ℚ resolve like bare ℚ.
  if (name.includes(".") && name !== "ε₀.less") {
    const segments = name.split(".");
    const mapped = segments.map(surfaceSymbol);
    return mapped.every((segment, index) => segment === segments[index]) ? name : mapped.join(".");
  }
  if (name === "ℕ") return "omega";
  if (name === "ℤ") return "integers";
  if (name === "ℚ") return "rationals";
  if (name === "ℝ") return "reals";
  if (name === "ℂ") return "complexes";
  if (name === "ω") return "omega";
  if (name === "𝒫") return "powerset";
  if (name === "ε₀") return "epsilon0";
  if (name === "ε₀.less") return "epsilon0.less";
  return name;
}

/** Parse, elaborate, and kernel-check a small executable GRACE17 module. */
export interface ElaborateModuleOptions {
  /** The qualified name the module's file denotes, which qualifies a bare `module Name`. */
  readonly moduleName?: string;
  /**
   * Called with each theorem, lemma, or instance whose elaboration failed
   * when the module is to go on to its next declaration instead of
   * stopping: the failed declaration is left out, the rest are checked,
   * and every failure is reported. A failure elsewhere, in a definition,
   * a notation, or a section clause, still stops the module.
   */
  readonly onTheoremFailure?: (failure: TheoremFailure) => void;
}

export interface TheoremFailure {
  readonly line: number;
  readonly error: SurfaceError | KernelError;
}
