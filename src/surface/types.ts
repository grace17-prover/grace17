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
import type { Binder } from "./syntax.ts";
import type { ReceiverUses } from "./structures.ts";
import { privateDeclarations } from "./resolution.ts";

export interface ElaboratedModule {
  readonly definitions: readonly string[];
  readonly theorems: readonly string[];
  /** Exact source spans for proof-producing declarations, keyed by elaborated name. */
  readonly theoremLocations: readonly SurfaceTheoremLocation[];
  readonly evaluations: readonly SurfaceEvaluation[];
  readonly sorries: readonly SurfaceSorry[];
  /** What the module checks but a reader may want to change: a section hypothesis a theorem's proof does not use. */
  readonly warnings: readonly SurfaceWarning[];
}

export interface SurfaceWarning {
  readonly theorem: string;
  readonly line: number;
  readonly message: string;
}

export interface SurfaceTheoremLocation {
  readonly name: string;
  readonly lineStart: number;
  readonly lineEnd: number;
}

/** A deliberately admitted proof obligation, retained as visible provenance. */
export interface SurfaceSorry {
  readonly theorem: string;
  readonly axiom: string;
  readonly line: number;
  readonly goal: Formula;
}

export interface SurfaceEvaluation {
  readonly line: number;
  readonly expression: string;
  readonly value: string;
  readonly stats: EvaluationStats;
  readonly kind: "term" | "proposition";
  /** The computed value as the kernel holds it, when it is shown otherwise: integerClass(0, 63) for -63. */
  readonly elaborated?: string;
}

export interface SurfaceModuleRecord {
  readonly name: string;
  readonly imports: readonly string[];
  /** Curated namespaces automatically opened by clients of this module. */
  readonly exportedOpens: readonly string[];
  readonly namespaces?: readonly string[];
  readonly definitions: readonly string[];
  readonly theorems: readonly string[];
  /** The declarations written `private`: usable in this module only. */
  readonly privateDeclarations?: readonly string[];
}

export interface SurfaceClassRecord {
  readonly name: string;
  readonly element: string;
  readonly parameters: readonly string[];
  readonly parameterTypes: readonly ("Nat" | "Set" | "Class")[];
}

export interface SurfaceNotationRecord {
  readonly token: string;
  readonly precedence: number;
  /** Omitted for the original infix notation format; an alias is a function name spelled differently. */
  readonly fixity?: "prefix" | "postfix" | "numeral" | "alias" | "binder" | "mixfix" | "constant" | "function" | "sequence" | "coercion" | "scoped";
  readonly associativity: "left" | "right" | "none";
  readonly kind: "function" | "predicate";
  readonly reversed: boolean;
  readonly target: string;
  /** A `notation coercion` form: the sort the target produces from an operand of `operandType`. */
  readonly resultType?: string;
  /**
   * A `notation sequence` form: the value of the graph target at its
   * parameters and index, written out as the body of a big operator.
   */
  readonly template?: Term;
  readonly parameters?: readonly string[];
  readonly index?: string;
  /** User-facing definition selected by instance synthesis, when distinct from the generic target. */
  readonly definitionTarget?: string;
  /** Instance-synthesized arguments supplied before the displayed operands. */
  readonly leadingArguments?: readonly Term[];
  /** Optional soft type selecting one implementation of an overloaded token. */
  readonly operandType?: string;
  /** Optional left and right soft types for a heterogeneous infix notation. */
  readonly leftOperandType?: string;
  readonly rightOperandType?: string;
  /** A `via hypothesis` notation: the operation is read off a matching hypothesis in scope. */
  readonly hypothesis?: HypothesisPattern;
  /** A `notation guard` form: the target predicate is a transparent guard. */
  readonly transparent?: boolean;
  /**
   * A mixfix form whose target names its own argument order,
   * `IntegerCongruent($3, $1, $2)`: the placeholder (from 0) at each target
   * position. Omitted when the placeholders are taken in order.
   */
  readonly order?: readonly number[];
  /**
   * A `notation scoped` form: the target's arguments, each a written
   * parameter passed through or a piece of a parameter naming a ring scope.
   */
  readonly expansion?: readonly ScopedArgument[];
  readonly module?: string;
}

/**
 * A `register` declaration, which tells the elaborator how the values of a
 * structure are read and printed. Like a notation, a registration is
 * declared in the module beside the structure it is about, inherited by the
 * modules that import it, and never proves anything: it decides how source
 * is read, and the kernel checks what results.
 *
 * `register kinds Category object obj morphism mor`: a structure's values
 * have kinds of element, each the field named.
 *
 * `register application Functor(F, C, D) over C object obj morphism map`:
 * under a fact of the predicate, the first pattern variable applies to a
 * term by the field of the term's kind, the kinds being those of the
 * pattern variable named by `over`.
 *
 * `register facts Morphism(C, f, a, b) gives f ∈ C.mor ∧ a ∈ C.obj ∧ b ∈ C.obj`:
 * a fact matching the pattern places its terms as the formula says; a
 * `with` clause names facts that must also be in scope, which bind the
 * variables the pattern leaves free.
 *
 * `register simp union2.membership`: the law joins the default rewrite set
 * of `simp` and the membership opening of `tauto` wherever the declaring
 * module is visible; its orientation and guards are read off its statement.
 *
 * `register ring (A, add, zero, neg, mul, one) ⧸ I := (…)`: a ring scope
 * `Q := R ⧸ J` is the six terms on the right at the pieces of `R` and the
 * operand; the form after the pieces is an infix token and an operand, or
 * `[I]` for the bracket form `R[I]`.
 *
 * `register largecardinal TarskiGrothendieck "every set lies in a Grothendieck universe"`:
 * the predicate states a large cardinal hypothesis. A result that relies on
 * it is labelled so in audits and in the Workbench (src/large-cardinals.ts);
 * the registration changes no statement and no proof.
 */
export interface SurfaceRegistrationRecord {
  readonly form: "kinds" | "application" | "facts" | "simp" | "unfold" | "equation" | "ring" | "largecardinal" | "arith";
  /** `largecardinal`: what the hypothesis says, in words. */
  readonly label?: string;
  /**
   * The declaration the registration is about: a structure predicate; for
   * `facts`, the head symbol of the pattern; for `simp`, the rule's
   * declaration; for `ring`, the form's token, `⧸`, `↾`, or `[]`.
   */
  readonly predicate: string;
  readonly arity: number;
  /** `application`: the pattern variables, the applied structure first. */
  readonly names?: readonly string[];
  /** `application`: the position of the pattern variable whose kinds classify the argument. */
  readonly over?: number;
  /** `kinds` and `application`: each kind by name, with the projection of the field that carries it. */
  readonly kinds?: readonly { readonly name: string; readonly projection: string }[];
  /** `facts`: the pattern, its variables, the facts it is read with, and what it gives. */
  readonly pattern?: Formula;
  readonly variables?: readonly string[];
  readonly with?: readonly Formula[];
  readonly gives?: readonly Formula[];
  /** `simp`: the rule proofs the declaration resolves to, as a rule named in `simp [...]` does. */
  readonly rules?: readonly Proof[];
  /** `ring`: the six terms of the result over `names`, the pieces of the base presentation and then the operand. */
  readonly terms?: readonly Term[];
  readonly module?: string;
}

/**
 * `notation infixr 70 "∘" => call2(comp(C), _, _) via hypothesis Category(C) for mor(C)`:
 * a hypothesis `predicate(...)` in scope binds its pattern variables to its
 * arguments, the operation is the template `output` at those arguments, and
 * the first carrier is the set whose members the operands must be when
 * several hypotheses supply different operations. Templates are terms over
 * the pattern variables.
 */
export interface HypothesisPattern {
  readonly predicate: string;
  readonly arity: number;
  /** The pattern variable at each argument position of the hypothesis. */
  readonly names: readonly string[];
  /** The operation of an infix notation, a template over the pattern variables. */
  readonly output?: Term;
  /**
   * The carriers, templates over the pattern variables: the operand set of an
   * infix operation; the objects and then the morphisms of a mixfix form.
   */
  readonly carriers: readonly Term[];
  /**
   * For a mixfix predicate notation supplied by a hypothesis, such as
   * `_ : _ ⟶ _` for `Morphism(C, _, _, _)` via `Category(C)`: the target
   * arguments filled from the hypothesis, each as the target position and the
   * template it is read from. The remaining target positions are the
   * placeholders, in order.
   */
  readonly fixed?: readonly { readonly target: number; readonly template: Term }[];
  /**
   * An infix form whose left operand is the structure itself, `G ⧸ N` for
   * `quotientGroup(G, N)` via `Group(G) for G`: the target takes the
   * structure and the right operand, and the form is read only when the
   * left operand is a term a hypothesis in scope makes such a structure.
   */
  readonly structureOperand?: true;
  /**
   * A function form written with an identifier, `ker(f)` for
   * `ringKernel(f, R, S.zero)` via `RingHom(f, R, S)`: the written
   * arguments, in order. A parameter named as a pattern variable is that
   * argument of the hypothesis, so `ker(f)` is read off the hypothesis about
   * `f`; any other parameter is a free placeholder of the template.
   */
  readonly parameters?: readonly string[];
}

/** A pattern template at the arguments of a matching hypothesis. */
export function instantiatePattern(
  template: Term, pattern: HypothesisPattern, fact: Extract<Formula, { readonly tag: "pred" }>,
): Term {
  let result = template;
  pattern.names.forEach((name, index) => { result = substituteTerm(result, name, v(`$pattern${index}`)); });
  pattern.names.forEach((_, index) => { result = substituteTerm(result, `$pattern${index}`, fact.args[index]!); });
  return result;
}

export interface SurfaceTacticRecord {
  readonly name: string;
  readonly parameters: readonly string[];
  readonly body: string;
  readonly line?: number;
  readonly module?: string;
}

export interface SurfaceInstanceRecord {
  readonly name: string;
  readonly module?: string;
}

export interface SurfaceDatatypeRecord {
  readonly name: string;
  readonly predicate: string;
  readonly parameters: readonly string[];
  readonly constructors: readonly {
    readonly name: string;
    readonly fields: readonly { readonly name: string; readonly type: string }[];
  }[];
  /** Present when the datatype was declared as a `structure`. */
  readonly structure?: SurfaceStructureRecord;
}

/** The surface of a `structure`: its predicate, parameters, fields, and projections. */
export interface SurfaceStructureRecord {
  /** The predicate `S(self, …)` that conjoins the shape, the field typing, and the laws. */
  readonly predicate: string;
  readonly parameters: readonly string[];
  readonly fields: readonly string[];
  /** The projection function of each field, in field order. */
  readonly projections: readonly string[];
  readonly constructor: string;
  /** For each field, the structure its soft type names, or null. */
  readonly fieldStructures: readonly (string | null)[];
  /** The type of each field as written, `carrier × carrier → carrier`, for a child declared with `extends`. */
  readonly fieldTypes?: readonly string[];
  /** The parents declared with `extends`, in order. */
  readonly parents?: readonly SurfaceStructureParent[];
}

/**
 * A parent of a structure, `extends AbelianGroup as additive (mul := add, …)`:
 * the parent predicate, the structure it is over, the function `Ring.additive`
 * giving the parent value, and the child field each parent field became.
 */
export interface SurfaceStructureParent {
  readonly name: string;
  readonly predicate: string;
  readonly structure: string;
  readonly function: string;
  /** For each parent field in order, the child field it is, or null when fixed to a term. */
  readonly fields: readonly (string | null)[];
}

export interface SurfaceEnvironment {
  readonly modules: Map<string, SurfaceModuleRecord>;
  readonly namespaces: Set<string>;
  readonly classes: Map<string, SurfaceClassRecord>;
  readonly classDefinitions: Map<string, SurfaceClassDefinition>;
  readonly notations: SurfaceNotationRecord[];
  readonly registrations: SurfaceRegistrationRecord[];
  readonly tactics: SurfaceTacticRecord[];
  readonly instances: SurfaceInstanceRecord[];
  readonly datatypes: Map<string, SurfaceDatatypeRecord>;
  /** Untrusted elaboration metadata. Kernel declarations retain full arity. */
  readonly signatures: Map<string, SurfaceSignature>;
  captureTacticTraces: boolean;
}

export interface SurfaceSignature {
  readonly kind: "function" | "predicate" | "theorem";
  readonly parameters: readonly Binder[];
  /** Number of source requires clauses; excludes generated binder guards. */
  readonly requirementCount?: number;
  readonly resultType?: string;
  readonly resultTypeArguments?: readonly Term[];
  /** A result annotated as a guard binder is, `: R` or `: A → B`: the typing of the value named by `variable`. */
  readonly resultGuard?: ResultGuard;
  /** The sort of a graph's values, `f(x)` under `defgraph f (x ∈ ℕ) : ℝ`. */
  readonly valueSort?: string;
  /** The sort a graph places its index in, `x` in `f(x)` under `defgraph f (x ∈ ℕ) : ℝ`. */
  readonly indexSort?: string;
}

export interface ResultGuard {
  readonly variable: string;
  readonly formula: Formula;
}

export interface SurfaceClassDefinition {
  readonly elementType: "Nat" | "Set";
  readonly parameterTypes: readonly ("Nat" | "Set" | "Class")[];
  readonly body: Formula;
  readonly predicateBacked: boolean;
}

export interface SurfaceEnvironmentIndex {
  readonly format: "grace17.surface-index";
  readonly version: 4;
  readonly module: string;
  readonly moduleDigest: string;
  readonly kernelEnvironment: string;
  readonly modules: readonly SurfaceModuleRecord[];
  readonly namespaces: readonly string[];
  readonly classes: readonly SurfaceClassRecord[];
  readonly classDefinitions: readonly {
    readonly name: string;
    readonly elementType: "Nat" | "Set";
    readonly parameterTypes: readonly ("Nat" | "Set" | "Class")[];
    readonly body: Formula;
    readonly predicateBacked: boolean;
  }[];
  /** Declaration order is significant when equal-precedence notation overlaps. */
  readonly notations: readonly SurfaceNotationRecord[];
  /** The `register` declarations, in declaration order; absent in an index written before they existed. */
  readonly registrations?: readonly SurfaceRegistrationRecord[];
  /** Declaration order is retained for deterministic tactic shadowing checks. */
  readonly tactics: readonly SurfaceTacticRecord[];
  /** Proof-producing instance declarations; declaration order has no priority. */
  readonly instances: readonly SurfaceInstanceRecord[];
  readonly datatypes: readonly SurfaceDatatypeRecord[];
  readonly signatures: readonly {
    readonly name: string;
    readonly kind: "function" | "predicate" | "theorem";
    readonly parameters: readonly Binder[];
    readonly requirementCount?: number;
    readonly resultType?: string;
    readonly resultTypeArguments?: readonly Term[];
    readonly resultGuard?: ResultGuard;
    readonly valueSort?: string;
  }[];
  /** Retained for format compatibility and empty: annotations are not exported. */
  readonly annotations: readonly (readonly [module: string, entries: readonly (readonly [string, string])[]])[];
  readonly digest: string;
}

/**
 * The surface metadata one module adds to its import closure. A module store
 * keeps one delta per module and merges deltas in import order, so an editor
 * or checker loads only the modules it needs. Like the complete index, a
 * delta carries no logical authority.
 */
export interface SurfaceEnvironmentDelta {
  readonly format: "grace17.surface-delta";
  readonly version: 1;
  readonly module: string;
  readonly moduleDigest: string;
  readonly modules: readonly SurfaceModuleRecord[];
  readonly namespaces: readonly string[];
  readonly classes: readonly SurfaceClassRecord[];
  readonly classDefinitions: SurfaceEnvironmentIndex["classDefinitions"];
  readonly notations: readonly SurfaceNotationRecord[];
  /** The `register` declarations the module adds; absent in a delta written before they existed. */
  readonly registrations?: readonly SurfaceRegistrationRecord[];
  readonly tactics: readonly SurfaceTacticRecord[];
  readonly instances: readonly SurfaceInstanceRecord[];
  readonly datatypes: readonly SurfaceDatatypeRecord[];
  readonly signatures: SurfaceEnvironmentIndex["signatures"];
  /** Retained for format compatibility and empty: annotations are not exported. */
  readonly annotations: readonly (readonly [term: string, carrier: string])[];
  readonly digest: string;
}

/** Opaque record of a kernel's surface metadata before one module elaborates. */
export interface SurfaceBaseline {
  readonly modules: ReadonlySet<string>;
  readonly namespaces: ReadonlySet<string>;
  readonly classes: ReadonlySet<string>;
  readonly classDefinitions: ReadonlySet<string>;
  readonly notations: number;
  readonly registrations: number;
  readonly tactics: number;
  readonly instances: number;
  readonly datatypes: ReadonlySet<string>;
  readonly signatures: ReadonlySet<string>;
}

export type SurfaceClassExpression =
  | { readonly tag: "named"; readonly name: string; readonly arguments: readonly (Term | SurfaceClassExpression)[] }
  | { readonly tag: "parameter"; readonly name: string }
  | { readonly tag: "set"; readonly term: Term };

export const CLASS_PARAMETER_PREFIX = "$class:";

export interface SurfaceScope {
  readonly rings?: readonly RingNotation[];
  readonly ringAliases?: readonly RingNotation[];
  readonly moduleName?: string;
  readonly namespaces: readonly string[];
  readonly opens: readonly string[];
  readonly imports: readonly string[];
  readonly pendingFunction?: string;
  readonly resolution?: NameResolutionIndex;
  readonly visibleModules?: ReadonlySet<string>;
  readonly line?: number;
  /** The theorems the module declares, by name as written, with their header lines: a forward reference is reported as such. */
  readonly laterDeclarations?: ReadonlyMap<string, number>;
  /** How the current declaration's text uses each receiver: the fields written on it and the applications it is an argument of. */
  readonly dottedFields?: ReadonlyMap<string, ReceiverUses>;
  readonly binderTypes?: ReadonlyMap<string, Binder>;
  /** The sort a lambda written here reads its body in: Real for an argument a predicate requires to be a real sequence. */
  readonly lambdaCodomain?: string;
  /** The domain a lambda written without one takes from its position, ℕ for a sequence. */
  readonly lambdaDomain?: Term;
  /** Current checked proof-state formulas, used only to disambiguate surface notation. */
  readonly localFormulas?: () => readonly Formula[];
  /**
   * Facts a generated theorem reads its statement under for the notation
   * alone, beside its own binders and requirements: fst(p) ∈ A for the
   * value of a graph of two arguments at the pair p.
   */
  readonly notationFacts?: readonly Formula[];
  /** The current goal, used only to disambiguate a short name among declarations of several arities. */
  readonly goal?: () => Formula | undefined;
  /** The hypotheses of the open sections, which a bare `apply` discharges among a theorem's requirements. */
  readonly sectionHypotheses?: () => readonly Formula[];
  /**
   * The definitions of the open sections, each with the section variables
   * it takes as leading parameters, dropped at its uses inside the section.
   */
  readonly sectionDefinitions?: ReadonlyMap<string, readonly string[]>;
  /** The variables and hypotheses the open sections bind, with their lines. */
  readonly sectionBindings?: () => readonly TacticScopeEntry[];
}
