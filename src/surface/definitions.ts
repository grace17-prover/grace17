// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { requiresClause, requiresName, parseDeclarationHeading } from "./declaration-syntax.ts";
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
import type { SurfaceEnvironment, SurfaceEvaluation, SurfaceScope, SurfaceSignature, SurfaceWarning } from "./types.ts";
import { surfaceEnvironments } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, surfaceSymbol, surfaceType } from "./syntax.ts";
import type { SourceLine } from "./syntax.ts";
import { elaborateTheorem, shortName } from "./theorems.ts";
import { joinTheoremClauseContinuations, tacticState } from "./tactic-support.ts";
import { qualifyDeclaration, resolveOptional, scopeVisibility } from "./resolution.ts";
import { binderAssumptions, freshSurfaceVariable, isGuardBinder, parseBinderGroups, parseBinders, resolveBinderTypes, resolvedResultType, scopedBinders } from "./binders.ts";
import { collectPatternBindings, findTopLevel, parseFormula, parsePattern } from "./formula-parser.ts";
import { boundSortName, integerValues } from "./sorts.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

export function elaborateEvaluation(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): SurfaceEvaluation {
  const line = block[0]!;
  if (block.length !== 1) throw new SurfaceError(block[1]!.number, "eval commands must fit on one line");
  const expression = line.text.slice("eval ".length).trim();
  if (!expression) throw new SurfaceError(line.number, "eval needs an expression");
  try {
    // Propositions are evaluated by proof search; the kernel has no Boolean
    // oracle. A displayed `true` therefore comes with a
    // kernel-checkable proof; `false` means the negation was proved.
    let formula: Formula | undefined;
    try { formula = parseFormula(expression, kernel, new Set(), line.number, scope); }
    catch (error) { if (!(error instanceof SurfaceError)) throw error; }
    if (formula) {
      const rules = evaluationRules(kernel);
      const settleStats: SettleStats = { rules: 0, termsVisited: 0, candidatesConsidered: 0, rewrites: 0 };
      let value: "true" | "false" | "unknown";
      try {
        settle(kernel, formula, { using: rules, stats: settleStats, fuel: 20_000, visibility: scopeVisibility(kernel, scope) });
        value = "true";
      } catch {
        try {
          settle(kernel, not(formula), { using: rules, stats: settleStats, fuel: 20_000, visibility: scopeVisibility(kernel, scope) });
          value = "false";
        } catch { value = "unknown"; }
      }
      return {
        line: line.number, expression, value, kind: "proposition",
        stats: { calls: settleStats.termsVisited, reductions: settleStats.rewrites, cacheHits: 0 },
      };
    }
    const term = parseTerm(expression, kernel, new Set(), line.number, scope);
    const evaluated = evaluateNative(kernel, term);
    // The value as read, -63, and as the kernel holds it, integerClass(0, 63).
    const computed = nativeValueToTerm(evaluated.value);
    const value = formatTerm(integerValues(computed));
    const elaborated = formatTerm(computed);
    return { line: line.number, expression, value, ...(elaborated !== value ? { elaborated } : {}), stats: evaluated.stats, kind: "term" };
  } catch (error) {
    if (error instanceof SurfaceError) throw error;
    throw new SurfaceError(line.number, error instanceof Error ? error.message : String(error));
  }
}

export function evaluationRules(kernel: Kernel): Proof[] {
  const result: Proof[] = [];
  // A small deterministic evaluation simp-set. Feeding every theorem to the
  // logical saturator is both slower and less predictable than an explicit
  // computational vocabulary.
  for (const name of ["set.empty", "set.pairing", "set.union", "set.powerset", "nat.zero", "nat.succ"]) {
    if (kernel.axioms.has(name)) result.push(axiom(name));
  }
  for (const [name, record] of kernel.definitions) {
    for (const property of record.properties.keys()) {
      // Elimination/no-confusion schemas are excellent explicit proof rules,
      // but they are not computation rules. Feeding them to proposition eval
      // creates irrelevant case splits and destroys the small evaluator's
      // predictability.
      if (property === "cases" || property.startsWith("injective.") || property.startsWith("disjoint.")) continue;
      result.push(definition(name, property));
    }
  }
  return result;
}

export function elaborateClassDefinition(
  kernel: Kernel,
  block: readonly SourceLine[],
  scope: SurfaceScope,
  environment: SurfaceEnvironment,
): string {
  const header = block[0]!;
  const declaration = joinDeclarationLines(block);
  const match = /^class\s+([^\s(]+)(?:\s*\(([^)]*)\))?\s*:=\s*(.+)$/u.exec(declaration);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) throw new SurfaceError(header.number, "malformed class definition");
  const name = qualifyDeclaration(surfaceSymbol(match[1]!), scope);
  const headerBinders = match[2]?.trim() ? parseBinders(match[2], header.number) : [];
  const rhs = match[3]!.trim();
  const comprehension = /^\{\s*([\p{L}_][\p{L}\p{M}\p{N}_']*)(?:\s*:\s*(\S+))?\s*\|\s*(.+)\s*\}$/u.exec(rhs);
  let binders = headerBinders;
  let bodySource = rhs;
  if (comprehension) {
    const element = comprehension[1]!;
    const explicitType = comprehension[2] ? surfaceType(comprehension[2]) : undefined;
    const matchingHeaderElement = headerBinders[0]?.name === element ? headerBinders[0] : undefined;
    if (!explicitType && !matchingHeaderElement) {
      throw new SurfaceError(header.number, `class comprehension variable ${element} needs a type, as in \`{ ${element} : Set | ... }\``);
    }
    if (explicitType && matchingHeaderElement && matchingHeaderElement.type !== explicitType) {
      throw new SurfaceError(header.number, `class comprehension variable ${element} has conflicting types ${matchingHeaderElement.type} and ${explicitType}`);
    }
    if (!matchingHeaderElement) binders = [{ name: element, type: explicitType! }, ...headerBinders];
    bodySource = comprehension[3]!.trim();
  } else if (rhs.startsWith("{")) {
    throw new SurfaceError(header.number, "expected an unbounded class comprehension such as `{ x : Set | condition }`");
  }
  if (binders.length === 0) throw new SurfaceError(header.number, "a class needs an element binder");
  if (new Set(binders.map(item => item.name)).size !== binders.length) {
    throw new SurfaceError(header.number, "class binders must be distinct");
  }
  if (!(["Nat", "Set"] as string[]).includes(binders[0]!.type)) {
    throw new SurfaceError(header.number, "a class element binder must be Nat or Set");
  }
  if (binders.slice(1).some(item => !["Nat", "Set", "Class"].includes(item.type))) {
    throw new SurfaceError(header.number, "class parameters must be Nat, Set, or Class");
  }
  const classParameters = new Set(binders.filter(item => item.type === "Class").map(item => item.name));
  const body = parseFormula(bodySource, kernel,
    new Set(binders.filter(item => item.type !== "Class").map(item => item.name)), header.number, scope, classParameters);
  const predicateBacked = classParameters.size === 0;
  if (predicateBacked) {
    try { kernel.definePredicate(name, binders.map(item => item.name), body); }
    catch (error) { throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error)); }
  }
  const parameterTypes = binders.slice(1).map(item => item.type as "Nat" | "Set" | "Class");
  environment.classes.set(name, {
    name,
    element: binders[0]!.name,
    parameters: binders.slice(1).map(item => item.name),
    parameterTypes,
  });
  environment.classDefinitions.set(name, {
    elementType: binders[0]!.type as "Nat" | "Set",
    parameterTypes,
    body,
    predicateBacked,
  });
  return name;
}

/** The typing a result annotation states of a value, `List(A, value)` or `value ∈ R.carrier`. */
export function resultTypeGoal(signature: SurfaceSignature, value: Term): Formula {
  if (signature.resultGuard) return substituteFormula(signature.resultGuard.formula, signature.resultGuard.variable, value);
  return pred(signature.resultType!, ...(signature.resultTypeArguments ?? []), value);
}

/** Whether a function declares a result beyond the kernel sort, so that `f.type` is owed. */
export function hasResultAnnotation(signature: SurfaceSignature): boolean {
  return signature.resultGuard !== undefined || (signature.resultType !== undefined && signature.resultType !== "Set");
}

/** Refinement search for a predicate goal whose last argument is the subject, `List(A, xs)` or `x ∈ A`. */
export function proveGoalByRefinement(
  kernel: Kernel, goal: Formula, assumptions: readonly Formula[], visibility: ScopeVisibility | undefined,
): Proof | undefined {
  if (goal.tag !== "pred" || goal.args.length === 0) return undefined;
  return proveRefinement(kernel, goal.args.at(-1)!, goal.pred, goal.args.slice(0, -1), assumptions, [], visibility);
}

/**
 * Result annotations become ordinary checked theorems, never typing axioms.
 * A definition in a section owes its `.type` under the section hypotheses,
 * which precede the conclusion as a section theorem's premises do.
 */
export function elaborateDefinitionType(
  kernel: Kernel, name: string, line: SourceLine, scope: SurfaceScope,
  proofLines?: readonly SourceLine[], hypotheses: readonly SourceLine[] = [],
): "proved" | "pending" | "set" {
  const environment = surfaceEnvironments.get(kernel)!;
  const signature = environment.signatures.get(name)!;
  if (!hasResultAnnotation(signature)) {
    if (proofLines) throw new SurfaceError(line.number, "Set is the kernel sort and needs no result-type proof");
    return "set";
  }
  const binders = signature.parameters;
  const premises = hypotheses.flatMap(item => item.parsedFormula ? [item.parsedFormula] : []);
  const assumptions = [...binderAssumptions(binders), ...premises];
  const args = binders.map(item => v(item.name));
  const term = app(name, ...args);
  const goal = resultTypeGoal(signature, term);
  let statement = assumptions.reduceRight<Formula>((body, assumption) => imp(assumption, body), goal);
  for (const binder of [...binders].reverse()) statement = forall(binder.name, statement);
  const theoremName = `${name}.type`;
  const existing = kernel.theorems.get(theoremName);
  if (existing) {
    if (!formulaEquals(existing, statement)) throw new SurfaceError(line.number,
      `${theoremName} does not establish the declared result type`);
    return "proved";
  }
  const theoremSignature: SurfaceSignature = { kind: "theorem", parameters: binders, requirementCount: premises.length };
  const prefix = scope.namespaces.join(".");
  const localName = prefix ? theoremName.slice(prefix.length + 1) : theoremName;
  // The generated theorem carries its binders and conclusion resolved: a
  // guard such as `(leading ∈ A)` or a carrier result `: R` has no spelling
  // the header could be re-read from.
  const header: SourceLine = { ...line, text: `theorem ${localName}`, parsedBinders: binders };
  const conclusion: SourceLine = { ...line, text: `shows ${formatFormula(goal)}`, parsedFormula: goal };
  if (proofLines) {
    if (!proofLines.length) throw new SurfaceError(line.number, "empty definition result-type proof");
    elaborateTheorem(kernel, [header, ...hypotheses, conclusion, { ...line, text: "proof" }, ...proofLines], scope);
    return "proved";
  }
  const visibility = scopeVisibility(kernel, scope);
  let evidence: Proof | undefined;
  const body = kernel.functionBodies.get(name)?.body;
  if (body) {
    const bodyEvidence = proveGoalByRefinement(kernel, resultTypeGoal(signature, body), assumptions, visibility);
    if (bodyEvidence) {
      const variable = freshSurfaceVariable("result", new Set(binders.map(item => item.name)));
      evidence = eqElim(at(definition(name, "equation"), ...args), variable,
        resultTypeGoal(signature, v(variable)), bodyEvidence, true);
    }
  }
  evidence ??= proveGoalByRefinement(kernel, goal, assumptions, visibility);
  if (!evidence) {
    const recursive = kernel.recursiveFunctions.get(name);
    if (recursive?.admission === "structural") {
      const datatype = kernel.datatypes.get(recursive.datatype)!;
      const decreasing = binders[recursive.decreasingParameter]!;
      const others = binders.filter(item => item !== decreasing && !item.implicit);
      const forbidden = new Set(binders.map(item => item.name));
      const fresh = (base: string): string => {
        const value = freshSurfaceVariable(base, forbidden);
        forbidden.add(value);
        return value;
      };
      const script = ["proof",
        `  induction ${decreasing.name}${others.length ? ` generalizing ${others.map(item => item.name).join(" ")}` : ""}`];
      for (const constructor of datatype.constructors) {
        const fields = Array.from({ length: constructor.arity }, (_, i) => fresh(`__field${i}`));
        const inductionHypotheses = constructor.recursiveFields.map((_, i) => fresh(`__ih${i}`));
        script.push(`  | ${constructor.name}${fields.length ? `(${fields.join(", ")})` : ""}${inductionHypotheses.length ? ` using ${inductionHypotheses.join(", ")}` : ""} =>`);
        // Generalized binders have kernel guards in the motive.
        const introductions = others.flatMap(item => [item.name, ...(isGuardBinder(item) ? [fresh(`__${item.name}_type`)] : [])]);
        if (introductions.length) script.push(`    intros ${introductions.join(" ")}`);
        script.push(`    rw ${name}`, "    typecheck");
      }
      const lines: SourceLine[] = [header, ...hypotheses, conclusion, ...script.map((text, index) =>
        ({ number: line.number + index, text: text.trim(), indent: text.length - text.trimStart().length }))];
      try {
        elaborateTheorem(kernel, lines, scope);
        if (environment.captureTacticTraces) kernel.setTheoremTacticTrace(theoremName, {
          initial: tacticState(goal, assumptions, new Map()),
          steps: [{ line: line.number, command: "typecheck", before: tacticState(goal, assumptions, new Map()), after: { goals: [] } }],
        });
        return "proved";
      }
      catch (error) {
        if (!(error instanceof SurfaceError)) throw error;
        environment.signatures.delete(theoremName);
      }
    }
    return "pending";
  }
  let proof = assumptions.reduceRight<Proof>((body, assumption) => impIntro(assumption, body), evidence);
  for (const binder of [...binders].reverse()) proof = forallIntro(binder.name, proof);
  kernel.addTheorem(theoremName, statement, proof);
  environment.signatures.set(theoremName, theoremSignature);
  if (environment.captureTacticTraces) kernel.setTheoremTacticTrace(theoremName, {
    initial: tacticState(goal, assumptions, new Map()),
    steps: [{ line: line.number, command: "typecheck", before: tacticState(goal, assumptions, new Map()), after: { goals: [] } }],
  });
  return "proved";
}

export function elaborateExplicitDefinition(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string {
  const header = block[0]!;
  const match = /^def\s+(\S+)\s+(.+)$/.exec(joinDeclarationLines(block));
  if (!match) throw new SurfaceError(header.number, "malformed explicit definition");
  const [, rawName, tail] = match;
  if (!QUALIFIED_IDENTIFIER.test(rawName!)) throw new SurfaceError(header.number, "malformed definition name");
  const parsedHeader = parseBinderGroups(tail!, header.number);
  // The result annotation runs to the top-level `:=`, so that it may carry
  // arguments with spaces, `: polynomialRing(R, I)`, as a binder's type may.
  const result = /^:\s*(.+?)\s*:=\s*(.+)$/.exec(parsedHeader.rest);
  if (!result) throw new SurfaceError(header.number, "expected `def f {A : Set} (x : T(A)) : Set := ...`");
  const [, rawResultType, rhs] = result;
  const name = qualifyDeclaration(surfaceSymbol(rawName!), scope, { kernel, kind: "function", arity: parsedHeader.binders.length });
  const binders = resolveBinderTypes(parsedHeader.binders, kernel, scope, header.number);
  scope = scopedBinders(scope, binders);
  const rawType = surfaceType(rawResultType!);
  const variables = new Set(binders.map(item => item.name));
  const resultDescriptor = resolvedResultType(rawType, kernel, scope, header.number, binders);
  const resultType = resultDescriptor.type;
  const environment = surfaceEnvironments.get(kernel)!;
  environment.signatures.set(name, {
    kind: "function", parameters: binders, resultType,
    ...(resultDescriptor.arguments ? { resultTypeArguments: resultDescriptor.arguments } : {}),
    ...(resultDescriptor.guard ? { resultGuard: resultDescriptor.guard } : {}),
  });
  // A bounded separation `{ x ∈ A | φ }` defined under `target`.
  const defineSeparation = (target: string, binderSource: string, conditionSource: string,
    membership: readonly [string, number]): void => {
    const [operator, index] = membership;
    const element = binderSource.slice(0, index).trim();
    if (!SIMPLE_IDENTIFIER.test(element)) throw new SurfaceError(header.number, "malformed comprehension variable");
    const bound = parseTerm(binderSource.slice(index + operator.length), kernel, variables, header.number, scope);
    const conditionVariables = new Set(variables);
    conditionVariables.add(element);
    const boundFormula = pred("in", v(element), bound);
    const conditionScope = {
      ...scope,
      localFormulas: () => [...(scope.localFormulas?.() ?? []), boundFormula],
    };
    const condition = parseFormula(conditionSource, kernel, conditionVariables, header.number, conditionScope);
    kernel.defineSubset(target, binders.map(item => item.name), element, bound, condition);
  };
  const boundedMembership = (binderSource: string): readonly [string, number] | undefined =>
    [" in ", "∈"].map(operator => [operator, findTopLevel(binderSource, operator)] as const)
      .find(([, index]) => index >= 0);
  const comprehension = /^\{\s*(.+)\s*\}$/.exec(rhs!.trim());
  const comprehensionPieces = comprehension ? splitTopLevel(comprehension[1]!, "|") : [];
  try {
    // A comprehension standing as an argument, as in `⋃({ X ∈ P | v ∈ X })`,
    // is a helper set definition `name.family` over the same parameters,
    // with its membership property, and the body applies it.
    let body = rhs!;
    if (!(comprehension && comprehensionPieces.length === 2)) {
      let count = 0;
      for (let open = body.indexOf("{"); open >= 0; open = body.indexOf("{", open + 1)) {
        let depth = 0;
        let close = -1;
        for (let index = open; index < body.length; index += 1) {
          const character = body[index];
          if (character === "{" || character === "(" || character === "[") depth += 1;
          else if (character === "}" || character === ")" || character === "]") { depth -= 1; if (depth === 0) { close = index; break; } }
        }
        if (close < 0) break;
        const pieces = splitTopLevel(body.slice(open + 1, close), "|");
        const membership = pieces.length === 2 ? boundedMembership(pieces[0]!) : undefined;
        if (!membership) continue;
        count += 1;
        const helperRaw = `${rawName}.family${count > 1 ? count : ""}`;
        const helper = qualifyDeclaration(surfaceSymbol(helperRaw), scope, { kernel, kind: "function", arity: binders.length });
        environment.signatures.set(helper, {
          kind: "function", parameters: binders, resultType: "Set", resultTypeArguments: undefined,
        });
        defineSeparation(helper, pieces[0]!, pieces[1]!, membership);
        const application = `${helperRaw}(${binders.map(item => item.name).join(", ")})`;
        body = `${body.slice(0, open)}${application}${body.slice(close + 1)}`;
        open += application.length - 1;
      }
    }
    if (comprehension && comprehensionPieces.length === 2) {
      if (resultType !== "Set") throw new SurfaceError(header.number, "a set comprehension must have result type Set");
      const pieces = comprehensionPieces;
      const binderSource = pieces[0]!;
      const membership = boundedMembership(binderSource);
      if (membership) {
        defineSeparation(name, binderSource, pieces[1]!, membership);
      } else {
        // Replacement image: `{ expression | x in A }`. The functionality
        // certificate is generated from equality and replayed by the kernel.
        const imageBinder = pieces[1]!;
        const imageMembership = [" in ", "∈"].map(operator => [operator, findTopLevel(imageBinder, operator)] as const)
          .find(([, index]) => index >= 0);
        if (!imageMembership) throw new SurfaceError(header.number,
          "expected a bounded separation `{x in A | P}` or image `{f(x) | x in A}`");
        const [operator, index] = imageMembership;
        const input = imageBinder.slice(0, index).trim();
        if (!SIMPLE_IDENTIFIER.test(input) || variables.has(input)) {
          throw new SurfaceError(header.number, "image binder must be a fresh identifier");
        }
        const bound = parseTerm(imageBinder.slice(index + operator.length), kernel, variables, header.number, scope);
        const imageVariables = new Set(variables); imageVariables.add(input);
        const expression = parseTerm(pieces[0]!, kernel, imageVariables, header.number, scope);
        const output = freshSurfaceVariable("imageValue", imageVariables);
        const other = freshSurfaceVariable("otherImageValue", new Set([...imageVariables, output]));
        const relation = eq(expression, v(output));
        let functionality: Proof = impIntro(pred("in", v(input), bound), existsIntro(
          output, and(relation, forall(other, imp(eq(expression, v(other)), eq(v(other), v(output))))), expression,
          andIntro(refl(expression), forallIntro(other, impIntro(eq(expression, v(other)),
            symm(assume(eq(expression, v(other))))))),
        ));
        functionality = forallIntro(input, functionality);
        for (const parameter of binders.map(item => item.name).reverse()) functionality = forallIntro(parameter, functionality);
        kernel.defineReplacement({
          name, parameters: binders.map(item => item.name), domain: bound,
          input, output, relation, functionality,
        });
      }
    } else {
      kernel.defineFunction(name, binders.map(item => item.name), parseTerm(body, kernel, variables, header.number, scope));
    }
  } catch (error) {
    if (error instanceof SurfaceError) throw error;
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  return name;
}

/** Bounded witness definitions. Unique values use union in ZF; arbitrary values use Choice.
 * Every selection law is derived as a checked theorem. */
export function elaborateChosenDefinition(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope,
): { readonly definitions: readonly string[]; readonly theorems: readonly string[] } {
  const header = block[0]!;
  const uniqueMode = header.text.startsWith("defunique ");
  const kind = uniqueMode ? "defunique" : "defchoose";
  const uniqueMarker = block.findIndex(line => line.text === "uniqueness");
  if (uniqueMode && uniqueMarker < 0) throw new SurfaceError(header.number, "defunique needs a uniqueness proof");
  const proofMarker = block.findIndex(line => line.text === "proof");
  if (proofMarker < 0) throw new SurfaceError(header.number, `${kind} needs an existence proof`);
  if (uniqueMode && uniqueMarker <= proofMarker) throw new SurfaceError(header.number, "uniqueness must follow the existence proof");
  const headerEnd = block.findIndex(line => line.text.startsWith("requires ") || line.text === "proof");
  const heading = joinDeclarationLines(block.slice(0, headerEnd));
  // `defunique f (parameters) (x ∈ A) := predicate`: the last group binds
  // the value, the groups before it are the parameters.
  const parsed = parseDeclarationHeading(heading);
  const valueGroup = parsed.groups.at(-1);
  if (!parsed.name || !QUALIFIED_IDENTIFIER.test(parsed.name.text) || valueGroup?.open !== "(" ||
      valueGroup.member?.names.length !== 1 || parsed.groups.length < 2 || parsed.between || parsed.resultType || !parsed.value?.text) {
    throw new SurfaceError(header.number, `expected \`${kind} f (parameters) (x ∈ A) := predicate\` followed by an existence proof`);
  }
  const name = parsed.name.text;
  const parameterSource = heading.slice(parsed.name.end, valueGroup.whole.start).trim();
  const variable = valueGroup.member.names[0]!;
  const domain = valueGroup.member.domain.text;
  const condition = parsed.value.text;
  const parameters = parseBinderGroups(parameterSource!, header.number);
  // A typed binder, `(cs : List(A))`, is a set parameter with its typing as
  // a premise of the laws, as it is for a theorem; an implicit binder has
  // no place in the laws' `at` lists.
  if (parameters.rest || parameters.binders.some(binder => binder.implicit || binder.name === variable)) {
    throw new SurfaceError(header.number, `${kind} parameters must be distinct explicit binders, ` +
      "(x : Set), (n : Nat), or (cs : List(A)); an implicit binder {A : Set} is not accepted, " +
      "so make A explicit or state the typing as a requires clause");
  }
  const requirementLines = joinTheoremClauseContinuations(block.slice(headerEnd, proofMarker))
    .filter(line => line.text && !line.narrative);
  const requirements = requirementLines.map(line => {
    const parsed = requiresClause(line.text);
    if (!parsed?.name || !parsed.formula) throw new SurfaceError(line.number, "expected `requires name : proposition`");
    return { name: parsed.name, source: line.text, formula: parsed.formula };
  });
  const body = block.slice(proofMarker + 1, uniqueMode ? uniqueMarker : undefined).filter(line => line.text);
  if (!body.length) throw new SurfaceError(header.number, `${kind} ${name} needs an existence proof body`);
  const parameterNames = parameters.binders.map(binder => binder.name);
  const params = parameterNames.join(", ");
  const at = (last: string): string => [params, last].filter(Boolean).join(", ");
  const candidate = `${name}.candidates`;
  const candidateTerm = parameterNames.length ? `${candidate}(${params})` : candidate;
  const chosenTerm = parameterNames.length ? `${name}(${params})` : name!;
  const typedEvidence = parameters.binders.filter(isGuardBinder).map(() => "assumption");
  const evidence = [...typedEvidence, ...requirements.map(item => item.name)].join(", ");
  const required = requirements.map(item => `  ${item.source}`).join("\n");
  const asLines = (source: string): SourceLine[] => source.split("\n").map((raw, offset) => ({
    number: header.number + offset, text: raw.trim(), indent: raw.length - raw.trimStart().length,
  }));
  const candidates = elaborateExplicitDefinition(kernel,
    asLines(`def ${candidate} ${parameterSource} : Set := { ${variable} ∈ ${domain} | ${condition} }`), scope);
  const chosen = elaborateExplicitDefinition(kernel,
    asLines(`def ${name} ${parameterSource} : Set := ${uniqueMode ? "union" : "choose"}(${candidateTerm})`), scope);
  const environment = surfaceEnvironments.get(kernel)!;
  // The bound of the value, `(m ∈ ℕ)`, places the value in the bound's
  // sort for the notation around it, as a declared result sort does, with
  // the selection law as the evidence the proofs must supply.
  const valueSort = boundSortName(kernel, scope, parameters.binders, domain!, header.number);
  if (valueSort) environment.signatures.set(chosen, { ...environment.signatures.get(chosen)!, resultType: valueSort });
  const previousTraces = environment.captureTacticTraces;
  environment.captureTacticTraces = false;
  try {
    const existsSource = `theorem ${name}.exists ${parameterSource}
${required}
  shows ∃ ${variable} ∈ ${domain}, ${condition}`;
    // The existence and uniqueness proofs are authored: they keep their
    // original lines and the caller's tracing mode, so a failing step is
    // reported at its line with the proof state reached, as a theorem's is.
    const authored = (headerSource: string, marker: SourceLine, steps: readonly SourceLine[], what: string): string => {
      try {
        environment.captureTacticTraces = previousTraces;
        return elaborateTheorem(kernel, [
          ...asLines(headerSource).map(line => ({ ...line, number: header.number })),
          { ...marker, text: "proof" }, ...steps,
        ], scope);
      } catch (error) {
        if (!(error instanceof SurfaceError)) throw error;
        throw new SurfaceError(error.line,
          `${kind} ${name} needs a checked ${what} proof: ${error.message.replace(/^line \d+:\s*/, "")}`,
          error.partialTrace);
      } finally {
        environment.captureTacticTraces = false;
      }
    };
    const exists = authored(existsSource, block[proofMarker]!, body, "existence");
    if (uniqueMode) {
      const occupied = new Set(block.flatMap(line => line.text.match(/[\p{L}_][\p{L}\p{M}\p{N}_']*/gu) ?? []));
      let other = "uniqueOther";
      while (occupied.has(other)) other += "Next";
      const replaceValue = (value: string): string => condition!.replace(
        new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_])${variable}(?![\\p{L}\\p{M}\\p{N}_])`, "gu"), value);
      const unique = authored(`theorem ${name}.unique ${parameterSource}
${required}
  shows ∀ ${variable} ∈ ${domain}, (${condition}) → ∀ ${other} ∈ ${domain}, (${replaceValue(other)}) → ${variable} = ${other}`,
        block[uniqueMarker]!, block.slice(uniqueMarker + 1).filter(line => line.text), "uniqueness");
      // Generated proof locals must not capture user parameters or requirements.
      const local: Record<string, string> = {};
      for (const base of ["sourceMember", "property", "uniqueLaw", "candidateData", "candidateMember", "value", "element", "member", "unionData", "shape", "item", "itemMember", "elementMember", "itemData", "itemDomain", "itemProperty", "firstUnique", "same"]) {
        let fresh = base;
        while (occupied.has(fresh)) fresh += "Next";
        occupied.add(fresh);
        local[base] = fresh;
      }
      const selected = elaborateTheorem(kernel, asLines(`theorem ${name}.selected ${parameterSource}
${required}
  shows ${chosenTerm} ∈ ${domain} ∧ (${replaceValue(chosenTerm!)})
proof
  obtain ⟨${variable}, ${local.sourceMember}, ${local.property}⟩ := ${name}.exists at ${params}${evidence ? ` with ${evidence}` : ""}
  have ${local.uniqueLaw} := ${name}.unique at ${params}${evidence ? ` with ${evidence}` : ""}
  have ${local.candidateData} : ${variable} ∈ ${domain} ∧ (${condition})
    constructor
    . exact ${local.sourceMember}
    . exact ${local.property}
  have ${local.candidateMember} := ${candidate}.membership.backward at ${at(variable!)} with ${local.candidateData}
  have ${local.value} : union(${candidateTerm}) = ${variable}
    apply set.extensionality at union(${candidateTerm}), ${variable}
    intro ${local.element}
    constructor
    . intro ${local.member}
      have ${local.unionData} := set.union at ${candidateTerm}, ${local.element}
      have ${local.shape} : ∃ ${local.item}, ${local.item} ∈ ${candidateTerm} ∧ ${local.element} ∈ ${local.item}
        tauto
      obtain ⟨${local.item}, ${local.itemMember}, ${local.elementMember}⟩ := ${local.shape}
      have ${local.itemData} := ${candidate}.membership.forward at ${at(local.item!)} with ${local.itemMember}
      rcases ${local.itemData} with ⟨${local.itemDomain}, ${local.itemProperty}⟩
      have ${local.firstUnique} := ${local.uniqueLaw} at ${variable} with ${local.sourceMember}, ${local.property}
      have ${local.same} := ${local.firstUnique} at ${local.item} with ${local.itemDomain}, ${local.itemProperty}
      cc
    . intro ${local.member}
      have ${local.unionData} := set.union at ${candidateTerm}, ${local.element}
      have ${local.shape} : ∃ ${local.item}, ${local.item} ∈ ${candidateTerm} ∧ ${local.element} ∈ ${local.item}
        refine ⟨${variable}, ${local.candidateMember}, ${local.member}⟩
      tauto
  rw under ${name}
  rw under ${local.value}
  exact ${local.candidateData}`), scope);
      return { definitions: [candidates, chosen], theorems: [exists, unique, selected] };
    }
    const selectedSource = `theorem ${name}.selected ${parameterSource}
${required}
  shows ${chosenTerm} ∈ ${domain} ∧ (${condition.replace(
    new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_])${variable}(?![\\p{L}\\p{M}\\p{N}_])`, "gu"), chosenTerm)})
proof
  obtain ⟨${variable}, sourceMember, property⟩ := ${name}.exists at ${params}${evidence ? ` with ${evidence}` : ""}
  have candidateData : ${variable} ∈ ${domain} ∧ (${condition})
    constructor
    . exact sourceMember
    . exact property
  have candidateMember := ${candidate}.membership.backward at ${at(variable!)} with candidateData
  have nonempty : Nonempty(${candidateTerm})
    unfold Nonempty
    witness ${variable}
    exact candidateMember
  have picked := choose.member at ${candidateTerm} with nonempty
  have result := ${candidate}.membership.forward at ${at(`choose(${candidateTerm})`)} with picked
  rcases result with ⟨inDomain, chosenProperty⟩
  constructor
  . rw ${name}
    exact inDomain
  . rw under ← ${name} at chosenProperty
    exact chosenProperty`;
    let selected: string;
    try {
      selected = elaborateTheorem(kernel, asLines(selectedSource), scope);
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      throw new SurfaceError(header.number, `${kind} ${name} could not derive selection: ${error.message}`);
    }
    return { definitions: [candidates, chosen], theorems: [exists, selected] };
  } finally {
    environment.captureTacticTraces = previousTraces;
  }
}

/**
 * `defimage F (parameters) := {y | x ∈ A, R(x, y)}`: the Replacement schema
 * by a formula. The `proof` block shows that R is functional on A, at most
 * one y for each x ∈ A, as the ZF schema asks:
 *
 *     ∀ x ∈ A, ∀ y, R(x, y) → ∀ y', R(x, y') → y = y'
 *
 * The kernel's Replacement event asks for exactly one value on its domain,
 * so the image is taken over the inputs that have one, `F.domain`, a
 * Separation of A: the functionality proof supplies uniqueness there and
 * the Separation existence. `F.membership` states the membership law over
 * A itself. No kernel rule is added: every law is a checked proof.
 */
export function elaborateImageDefinition(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope,
): { readonly definitions: readonly string[]; readonly theorems: readonly string[] } {
  const header = block[0]!;
  const expected = "expected `defimage F (parameters) := {y | x ∈ A, R(x, y)}` followed by a functionality proof";
  const proofMarker = block.findIndex(line => line.text === "proof");
  const requirement = block.slice(0, proofMarker < 0 ? block.length : proofMarker).find(line => line.text.startsWith("requires "));
  if (requirement) throw new SurfaceError(requirement.number, "a defimage takes no requires clauses: Replacement is " +
    "admitted for every value of the parameters, so state a hypothesis inside the relation, as R(x, y) ∧ H");
  if (proofMarker < 0) throw new SurfaceError(header.number, `${expected}; the proof block is missing`);
  const heading = joinDeclarationLines(block.slice(0, proofMarker));
  const match = /^defimage\s+(\S+)\s*(.*)$/u.exec(heading);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) throw new SurfaceError(header.number, expected);
  const rawName = match[1]!;
  const parsedHeader = parseBinderGroups(match[2]!, header.number);
  const value = /^(?::\s*Set\s*)?:=\s*\{(.*)\}\s*$/u.exec(parsedHeader.rest.trim());
  if (!value) throw new SurfaceError(header.number, expected);
  if (parsedHeader.binders.some(binder => binder.implicit || binder.type !== "Set")) {
    throw new SurfaceError(header.number, "defimage parameters are sets, (x y : Set): Replacement is admitted for every " +
      "value of the parameters, so a typing of one belongs inside the relation");
  }
  const bar = findTopLevel(value[1]!, "|");
  const output = bar < 0 ? "" : value[1]!.slice(0, bar).trim();
  const afterBar = bar < 0 ? "" : value[1]!.slice(bar + 1);
  const comma = findTopLevel(afterBar, ",");
  const binderSource = comma < 0 ? "" : afterBar.slice(0, comma);
  const relationSource = comma < 0 ? "" : afterBar.slice(comma + 1).trim();
  const membership = [" in ", "∈"].map(operator => [operator, findTopLevel(binderSource, operator)] as const)
    .find(([, index]) => index >= 0);
  if (!output || !membership || !relationSource) throw new SurfaceError(header.number, expected);
  const input = binderSource.slice(0, membership[1]).trim();
  const binders = resolveBinderTypes(parsedHeader.binders, kernel, scope, header.number);
  const parameters = binders.map(item => item.name);
  for (const variable of [input, output]) {
    if (!SIMPLE_IDENTIFIER.test(variable) || parameters.includes(variable)) {
      throw new SurfaceError(header.number, `the image variable ${variable} must be an identifier distinct from the parameters`);
    }
  }
  if (input === output) throw new SurfaceError(header.number, "the input and the value of a defimage need distinct names");
  const name = qualifyDeclaration(surfaceSymbol(rawName), scope, { kernel, kind: "function", arity: binders.length });
  const domainName = qualifyDeclaration(surfaceSymbol(`${rawName}.domain`), scope, { kernel, kind: "function", arity: binders.length });
  const innerScope = scopedBinders(scope, binders);
  let bound: Term, relation: Formula;
  try {
    bound = parseTerm(binderSource.slice(membership[1] + membership[0].length), kernel, new Set(parameters), header.number, innerScope);
    const boundMember = pred("in", v(input), bound);
    relation = parseFormula(relationSource, kernel, new Set([...parameters, input, output]), header.number,
      { ...innerScope, localFormulas: () => [...(innerScope.localFormulas?.() ?? []), boundMember] });
  } catch (error) {
    if (error instanceof SurfaceError) throw error;
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  const inputMember = pred("in", v(input), bound);
  const occupied = new Set([...parameters, input, output, ...freeFormulaVariables(relation), ...freeTermVariables(bound),
    ...(heading.match(/[\p{L}_][\p{L}\p{M}\p{N}_']*/gu) ?? [])]);
  let other = `${output}'`;
  while (occupied.has(other)) other += "'";
  const relationAt = (term: Term): Formula => substituteFormula(relation, output, term);
  // ∀ x ∈ A, ∀ y, R(x, y) → ∀ y', R(x, y') → y = y'
  const functionalGoal = forall(input, imp(inputMember, forall(output, imp(relation,
    forall(other, imp(relationAt(v(other)), eq(v(output), v(other))))))));
  const environment = surfaceEnvironments.get(kernel)!;
  const prefix = scope.namespaces.join(".");
  const local = (qualified: string): string => prefix && qualified.startsWith(`${prefix}.`) ? qualified.slice(prefix.length + 1) : qualified;
  const steps = block.slice(proofMarker + 1).filter(line => line.text);
  if (!steps.length) throw new SurfaceError(block[proofMarker]!.number, `defimage ${rawName} needs a functionality proof body`);
  let functional: string;
  try {
    functional = elaborateTheorem(kernel, [
      { ...header, text: `theorem ${local(name)}.functional`, parsedBinders: binders },
      { ...header, text: `shows ${formatFormula(functionalGoal)}`, parsedFormula: functionalGoal },
      { ...block[proofMarker]!, text: "proof" }, ...steps,
    ], scope);
  } catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
    throw new SurfaceError(error.line,
      `defimage ${rawName} needs a checked functionality proof: ${error.message.replace(/^line \d+:\s*/, "")}`,
      error.partialTrace);
  }
  const previousTraces = environment.captureTacticTraces;
  environment.captureTacticTraces = false;
  try {
    const args = parameters.map(item => v(item));
    const closeOver = (proof: Proof): Proof => parameters.reduceRight<Proof>((inner, parameter) => forallIntro(parameter, inner), proof);
    const closeFormula = (formula: Formula): Formula => parameters.reduceRight<Formula>((inner, parameter) => forall(parameter, inner), formula);
    if (!formulaEquals(kernel.theorems.get(functional)!, closeFormula(functionalGoal))) {
      throw new SurfaceError(header.number, `defimage ${rawName}: ${functional} does not state the functionality of the relation`);
    }
    // The inputs with a value: F.domain = {x ∈ A | ∃ y, R(x, y)}.
    kernel.defineSubset(domainName, parameters, input, bound, exists(output, relation));
    const setSignature: SurfaceSignature = { kind: "function", parameters: binders, resultType: "Set", resultTypeArguments: undefined };
    environment.signatures.set(domainName, setSignature);
    const domain = app(domainName, ...args);
    const domainMember = pred("in", v(input), domain);
    const domainLaw = at(definition(domainName, "membership"), ...args, v(input));
    // x ∈ F.domain → x ∈ A ∧ ∃ y, R(x, y)
    const domainData = (evidence: Proof): Proof => impElim(iffElimLeft(domainLaw), evidence);
    // From x ∈ A, R(x, y), and R(x, y'): y = y'.
    const unique = (inputEvidence: Proof, first: Term, firstEvidence: Proof, second: Term, secondEvidence: Proof): Proof =>
      impElim(forallElim(impElim(forallElim(impElim(at(theorem(functional), ...args, v(input)), inputEvidence), first), firstEvidence), second), secondEvidence);
    // The kernel's certificate: each x ∈ F.domain has exactly one value.
    const otherValue = freshSurfaceVariable(`${output}_other`, occupied);
    const otherRelation = relationAt(v(otherValue));
    const totality = closeOver(forallIntro(input, impIntro(domainMember, existsElim(
      andElimRight(domainData(assume(domainMember))), output,
      existsIntro(output, and(relation, forall(otherValue, imp(otherRelation, eq(v(otherValue), v(output))))), v(output),
        andIntro(assume(relation), forallIntro(otherValue, impIntro(otherRelation, symm(
          unique(andElimLeft(domainData(assume(domainMember))), v(output), assume(relation), v(otherValue), assume(otherRelation)))))))))));
    kernel.defineReplacement({ name, parameters, domain, input, output, relation, functionality: totality });
    environment.signatures.set(name, setSignature);
    // F.membership: y ∈ F(ā) ↔ ∃ x, x ∈ A ∧ R(x, y).
    const imageMember = pred("in", v(output), app(name, ...args));
    const overA = exists(input, and(inputMember, relation));
    const imageLaw = at(definition(name, "membership"), ...args, v(output));
    const onDomain = and(domainMember, relation), onA = and(inputMember, relation);
    const forward = impIntro(imageMember, existsElim(impElim(iffElimLeft(imageLaw), assume(imageMember)), input,
      existsIntro(input, onA, v(input), andIntro(
        andElimLeft(domainData(andElimLeft(assume(onDomain)))), andElimRight(assume(onDomain))))));
    const backward = impIntro(overA, existsElim(assume(overA), input,
      impElim(iffElimRight(imageLaw), existsIntro(input, onDomain, v(input), andIntro(
        impElim(iffElimRight(domainLaw), andIntro(andElimLeft(assume(onA)),
          existsIntro(output, relation, v(output), andElimRight(assume(onA))))),
        andElimRight(assume(onA)))))));
    const membershipName = qualifyDeclaration(`${local(name)}.membership`, scope);
    kernel.addTheorem(membershipName, closeFormula(forall(output, iff(imageMember, overA))),
      closeOver(forallIntro(output, iffIntro(forward, backward))));
    environment.signatures.set(membershipName, {
      kind: "theorem", parameters: [...binders, { name: output, type: "Set", implicit: false }], requirementCount: 0,
    });
    // `unfold F`, `rw F`, and `simp [F]` open F by the law over A.
    environment.registrations.push({
      form: "equation", predicate: name, arity: 0, rules: [theorem(membershipName)], ...(scope.moduleName ? { module: scope.moduleName } : {}),
    });
    return { definitions: [domainName, name], theorems: [functional, membershipName] };
  } catch (error) {
    if (error instanceof SurfaceError) throw error;
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  } finally {
    environment.captureTacticTraces = previousTraces;
  }
}

/** Expand a typed bounded graph into Replacement and ordinary checked laws.
 * The type of each value is a proof obligation, discharged by `typecheck`;
 * neither graph functionality nor application is added as a kernel rule.
 */
export function elaborateGraphDefinition(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope,
): { readonly definition: string; readonly theorems: readonly string[] } {
  const header = block[0]!;
  const headingEnd = block.findIndex(line => line.text.startsWith("requires ") || line.text === "proof");
  const heading = joinDeclarationLines(block.slice(0, headingEnd < 0 ? block.length : headingEnd));
  const parsedHeading = parseDeclarationHeading(heading);
  if (parsedHeading.value && parsedHeading.groups.some(group => group.member)) {
    const paired = pairedGraphHeading(heading);
    if (paired) return elaboratePairedGraphDefinition(kernel, block, scope, paired);
    return elaborateBoundedGraphDefinition(kernel, block, scope);
  }
  // The short form, `defgraph f (n : Nat) : Real := value`, has one typed
  // index and no proof.
  const declaration = parseDeclarationHeading(joinDeclarationLines(block));
  const indexGroup = declaration.groups[0];
  const sort = (text: string | undefined): "Nat" | "Real" | undefined => text === "Nat" || text === "Real" ? text : undefined;
  if (!declaration.name || !QUALIFIED_IDENTIFIER.test(declaration.name.text) || declaration.groups.length !== 1 ||
      indexGroup?.open !== "(" || indexGroup.typed?.names.length !== 1 || !sort(indexGroup.typed.type.text) ||
      declaration.between || !sort(declaration.resultType?.text) || !declaration.value?.text) {
    throw new SurfaceError(header.number, "expected `defgraph f (n : Nat) : Real := expression` (Nat and Real carriers are supported)");
  }
  const name = declaration.name.text;
  const index = indexGroup.typed.names[0]!;
  const inputType = sort(indexGroup.typed.type.text)!;
  const outputType = sort(declaration.resultType!.text)!;
  const value = declaration.value.text;
  const carrier = inputType === "Nat" ? "ℕ" : "ℝ";
  const codomain = outputType === "Nat" ? "ℕ" : "ℝ";
  const indexPattern = new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_])${index}(?![\\p{L}\\p{M}\\p{N}_])`, "gu");
  const valueAt = (variable: string): string => value!.replace(indexPattern, variable);
  const inputMember = inputType === "Nat"
    ? `have indexMember : ${index} ∈ ℕ\n    settle with Nat`
    : `have indexMember : ${index} ∈ ℝ\n    settle with Real`;
  const typeFromMember = (variable: string, member: string, indent: string): string => inputType === "Nat"
    ? `have typedIndex : Nat(${variable})\n${indent}  exact nat.omega.backward at ${variable} with ${member}`
    : `have typedIndex : Real(${variable})\n${indent}  unfold Real\n${indent}  exact ${member}`;
  const outputMember = (term: string): string => outputType === "Nat"
    ? `have valueMember := nat.omega.forward at ${term} with typedValue`
    : `unfold Real at typedValue`;
  const outputEvidence = outputType === "Nat" ? "valueMember" : "typedValue";
  const asLines = (source: string): SourceLine[] => source.split("\n").map((raw, offset) => ({
    number: header.number + offset,
    text: raw.trim(),
    indent: raw.length - raw.trimStart().length,
  }));
  const graph = elaborateExplicitDefinition(kernel,
    asLines(`def ${name} : Set := { (${index} ↦ ${value}) | ${index} ∈ ${carrier} }`), scope);
  const graphEnvironment = surfaceEnvironments.get(kernel)!;
  const valueSort = boundSortName(kernel, scope, [], codomain, header.number);
  const indexSort = boundSortName(kernel, scope, [], carrier, header.number);
  if (valueSort || indexSort) graphEnvironment.signatures.set(graph, {
    ...graphEnvironment.signatures.get(graph)!, ...(valueSort ? { valueSort } : {}), ...(indexSort ? { indexSort } : {}),
  });
  // These proofs have generated tactic lines, not source lines. Keep their
  // kernel certificates while suppressing misleading editor step locations.
  const environment = surfaceEnvironments.get(kernel)!;
  const previousTraces = environment.captureTacticTraces;
  environment.captureTacticTraces = false;
  try {
  const closedSource = `theorem ${name}.closed (${index} : ${inputType})
  shows ${outputType}(${value})
proof
  typecheck`;
  let closed: string;
  try {
    closed = elaborateTheorem(kernel, asLines(closedSource), scope);
  } catch (error) {
    if (!(error instanceof SurfaceError)) throw error;
    throw new SurfaceError(header.number,
      `defgraph ${name} needs a checked ${outputType} value for ${value}: ${error.message}`);
  }
  const relatesSource = `theorem ${name}.relates (${index} : ${inputType})
  shows relates(${name}, ${index}, ${value})
proof
  ${inputMember}
  unfold relates
  apply ${name}.membership.backward at (${index} ↦ ${value})
  witness ${index}
  refine ⟨indexMember, rfl⟩`;
  const functionSource = `theorem ${name}.function
  shows FunctionBetween(${name}, ${carrier}, ${codomain})
proof
  unfold FunctionBetween
  constructor
  . unfold RelationBetween
    unfold Subset
    intros p member
    have data := ${name}.membership.forward at p with member
    rcases data with ⟨sourceIndex, sourceMember, shape⟩
    rw ← shape
    ${typeFromMember("sourceIndex", "sourceMember", "    ")}
    have typedValue := ${name}.closed at sourceIndex with typedIndex
    ${outputMember(valueAt("sourceIndex"))}
    exact product.pair at sourceIndex, ${valueAt("sourceIndex")}, ${carrier}, ${codomain} with sourceMember, ${outputEvidence}
  . constructor
    . unfold Functional
      intros graphInput graphFirst graphInputFirst graphSecond graphInputSecond
      unfold relates at graphInputFirst
      have first := ${name}.membership.forward at (graphInput ↦ graphFirst) with graphInputFirst
      rcases first with ⟨firstIndex, firstMember, firstShape⟩
      unfold relates at graphInputSecond
      have second := ${name}.membership.forward at (graphInput ↦ graphSecond) with graphInputSecond
      rcases second with ⟨secondIndex, secondMember, secondShape⟩
      have firstCoordinates := orderedPair.injective at
        firstIndex, ${valueAt("firstIndex")}, graphInput, graphFirst with firstShape
      have secondCoordinates := orderedPair.injective at
        secondIndex, ${valueAt("secondIndex")}, graphInput, graphSecond with secondShape
      rcases firstCoordinates with ⟨firstSame, firstValue⟩
      rcases secondCoordinates with ⟨secondSame, secondValue⟩
      cc
    . intros ${index} indexMember
      ${typeFromMember(index!, "indexMember", "      ")}
      have typedValue := ${name}.closed at ${index} with typedIndex
      ${outputMember(value)}
      witness ${value}
      refine ⟨${outputEvidence}, _⟩
      exact ${name}.relates at ${index} with typedIndex`;
  const valueSource = `theorem ${name}.value (${index} : ${inputType})
  shows ${name}[${index}] = ${value}
proof
  have function := ${name}.function
  ${inputMember}
  have mapped := ${name}.relates at ${index} with assumption
  exact FunctionBetween.apply_value at
    ${name}, ${carrier}, ${codomain}, ${index}, ${value} with function, indexMember, mapped`;
  const relates = elaborateTheorem(kernel, asLines(relatesSource), scope);
  const functionLaw = elaborateTheorem(kernel, asLines(functionSource), scope);
  const valueLaw = elaborateTheorem(kernel, asLines(valueSource), scope);
  return { definition: graph, theorems: [closed, relates, functionLaw, valueLaw] };
  } finally {
    environment.captureTacticTraces = previousTraces;
  }
}

/**
 * The pointwise form of an equation between two lambdas on one domain: the
 * equation of their bodies at the point, the point's membership, and the
 * way back to the lambdas' equation.
 */
export function lambdaPointwiseGoal(kernel: Kernel, left: Term, right: Term, point: string): {
  readonly goal: Formula; readonly member: Formula;
  readonly close: (proof: Proof, assumptions: readonly Formula[]) => Proof | undefined;
} | undefined {
  if (left.tag !== "app" || right.tag !== "app") return undefined;
  const leftContent = lambdaContent(kernel, left.fn), rightContent = lambdaContent(kernel, right.fn);
  if (!leftContent || !rightContent) return undefined;
  const domain = domainOf(leftContent, left.args);
  if (!termEquals(domain, domainOf(rightContent, right.args))) return undefined;
  if (freeTermVariables(left).has(point) || freeTermVariables(right).has(point)) return undefined;
  const leftBody = bodyAt(leftContent, left.args, v(point)), rightBody = bodyAt(rightContent, right.args, v(point));
  const member = pred("in", v(point), domain);
  return {
    goal: eq(leftBody, rightBody), member,
    close: (proof, assumptions) => {
      const before = lambdaValueAt(left, point, domain), after = lambdaValueAt(right, point, domain);
      if (!before || !after) return undefined;
      // F(p) = e[p] = e′[p] = G(p), under p ∈ A
      return lambdaExtensionality(kernel, left, right, domain, point, trans(trans(before, proof), symm(after)), assumptions);
    },
  };
}

export interface PairedGraphHeading {
  readonly name: string;
  readonly parameters: string;
  readonly left: string;
  readonly leftDomain: string;
  readonly right: string;
  readonly rightDomain: string;
  readonly codomain: string;
  readonly value: string;
}

/**
 * The heading of a graph of two arguments, `defgraph f (A : Set) (x y ∈ A) :
 * B := value` or `… (x ∈ A) (y ∈ C) : B := value`: the last binder group
 * binds two indices, or the last two groups bind one each.
 */
export function pairedGraphHeading(heading: string): PairedGraphHeading | undefined {
  const parsed = parseDeclarationHeading(heading);
  if (parsed.keyword !== "defgraph" || !parsed.name || !parsed.resultType || !parsed.value || parsed.between) return undefined;
  const groups = parsed.groups;
  const last = groups.at(-1)?.member;
  if (!last || last.names.length > 2) return undefined;
  const parametersBefore = (count: number) => heading.slice(parsed.name!.end, groups.at(-count)!.whole.start).trim();
  const result = (count: number, left: string, leftDomain: string, right: string, rightDomain: string): PairedGraphHeading => ({
    name: parsed.name!.text, parameters: parametersBefore(count), left, leftDomain, right, rightDomain,
    codomain: parsed.resultType!.text, value: parsed.value!.text,
  });
  if (last.names.length === 2) {
    if (groups.slice(0, -1).some(group => group.member)) return undefined;
    return result(1, last.names[0]!, last.domain.text, last.names[1]!, last.domain.text);
  }
  const previous = groups.at(-2)?.member;
  if (!previous || previous.names.length !== 1 || groups.slice(0, -2).some(group => group.member)) return undefined;
  return result(2, previous.names[0]!, previous.domain.text, last.names[0]!, last.domain.text);
}

/**
 * A graph of two arguments is a graph on the product of their domains: the
 * value at a pair reads its coordinates, the author's codomain proof sees the
 * two indices with `leftMember` and `rightMember`, and `f.apply` states
 * `f(x, y) = value` for members of the two domains.
 */
export function elaboratePairedGraphDefinition(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope, paired: PairedGraphHeading,
): { readonly definition: string; readonly theorems: readonly string[] } {
  const header = block[0]!;
  const { name, parameters, left, leftDomain, right, rightDomain, codomain, value } = paired;
  if (left === right) throw new SurfaceError(header.number, `defgraph ${name} binds ${left} twice`);
  if (!["fst", "snd"].every(symbol => resolveOptional(symbol, scope, candidate => kernel.definitions.has(candidate)))) throw new SurfaceError(header.number,
    `defgraph ${name} of two arguments reads the coordinates of a pair: import Grace.Cumulus.Set.Tuple`);
  const headerEnd = block.findIndex(line => line.text.startsWith("requires ") || line.text === "proof");
  const proofMarker = block.findIndex(line => line.text === "proof");
  if (headerEnd < 0 || proofMarker < 0) throw new SurfaceError(header.number,
    `defgraph ${name} needs a proof that ${value} belongs to ${codomain}`);
  const requirementLines = joinTheoremClauseContinuations(block.slice(headerEnd, proofMarker))
    .filter(line => line.text && !line.narrative);
  const requirementNames = requirementLines.map(line =>
    requiresName(line.text) ?? "");
  const body = block.slice(proofMarker + 1).filter(line => line.text);
  if (!body.length) throw new SurfaceError(header.number, `defgraph ${name} needs a codomain proof body`);
  const parameterBinders = parseBinderGroups(parameters, header.number).binders;
  const parameterNames = parameterBinders.map(binder => binder.name);
  const taken = new Set([...parameterNames, left, right, ...requirementNames]);
  const pair = freshSurfaceVariable("pair", taken);
  const word = (variable: string) => new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_'])${variable}(?![\\p{L}\\p{M}\\p{N}_'])`, "gu");
  const usesLeft = word(left).test(value);
  const usesRight = word(right).test(value);
  const pairValue = value.replace(word(left), `fst(${pair})`).replace(word(right), `snd(${pair})`);
  const factor = (text: string) => /^[^\s]+$/u.test(text) ? text : `(${text})`;
  const domain = `${factor(leftDomain)} × ${factor(rightDomain)}`;
  const indent = body[0]!.indent;
  // The opening steps stand at the author's first proof line, after the marker.
  const line = (text: string): SourceLine => ({ number: body[0]!.number, text, indent });
  const coordinates = [usesLeft ? "fst.pair" : "", usesRight ? "snd.pair" : ""].filter(Boolean);
  const opening = [
    line(`obtain ⟨pairBound, ${left}, leftMember, ${right}, rightMember, pairShape⟩ := product.membership.forward with member`),
    line("rw pairShape"),
    ...(coordinates.length ? [line(`rw [${coordinates.join(", ")}]`)] : []),
  ];
  const inner: SourceLine[] = [
    { ...header, text: `defgraph ${name} ${parameters} (${pair} ∈ ${domain}) : ${codomain} := ${pairValue}` },
    ...block.slice(headerEnd, proofMarker),
    block[proofMarker]!,
    ...opening,
    ...body,
  ];
  const graph = elaborateBoundedGraphDefinition(kernel, inner, scope, { left: leftDomain, right: rightDomain });
  const environment = surfaceEnvironments.get(kernel)!;
  const previousTraces = environment.captureTacticTraces;
  environment.captureTacticTraces = false;
  try {
    const paramAt = parameterNames.join(", ");
    const graphTerm = paramAt ? `${name}(${paramAt})` : name;
    const guards = parameterBinders.filter(isGuardBinder).map(() => "assumption");
    const inputs = [...guards, ...requirementNames, "pairMember"].join(", ");
    const call = Boolean(resolveOptional("call2", scope, candidate => kernel.definitions.has(candidate)));
    const application = call ? `${graphTerm}(${left}, ${right})` : `${graphTerm}[(${left}, ${right})]`;
    const applySource = [
      `theorem ${name}.apply ${parameters} (${left} ${right} : Set)`,
      ...requirementLines.map(item => `  ${item.text}`),
      `  requires leftMember : ${left} ∈ ${leftDomain}`,
      `  requires rightMember : ${right} ∈ ${rightDomain}`,
      `  shows ${application} = ${value}`,
      "proof",
      `  have pairMember := product.pair at ${left}, ${right}, ${leftDomain}, ${rightDomain} with leftMember, rightMember`,
      `  have pairValue := ${name}.value at ${[paramAt, `(${left}, ${right})`].filter(Boolean).join(", ")} with ${inputs}`,
      // Only the application is unfolded: the value may hold call2 itself.
      ...(call ? [`  have pairApply : ${application} = ${graphTerm}((${left}, ${right}))`, "    unfold call2", "    rfl",
        "  rw [pairApply, pairValue]"] : ["  rw pairValue"]),
      ...(coordinates.length ? [`  rw [${coordinates.join(", ")}]`] : []),
      "  rfl",
    ];
    const asLines = (source: readonly string[]): SourceLine[] => source.map((raw, offset) => ({
      number: header.number + offset, text: raw.trim(), indent: raw.length - raw.trimStart().length,
    }));
    const apply = elaborateTheorem(kernel, asLines(applySource), scope);
    // The value at two members lies in the codomain, an instance so that
    // typecheck, simp, and `with *` place a compound application.
    const closedSource = [
      `instance ${name}.apply_closed ${parameters} (${left} ${right} : Set)`,
      ...requirementLines.map(item => `  ${item.text}`),
      `  requires leftMember : ${left} ∈ ${leftDomain}`,
      `  requires rightMember : ${right} ∈ ${rightDomain}`,
      `  shows ${application} ∈ ${codomain}`,
      "proof",
      `  have pairMember := product.pair at ${left}, ${right}, ${leftDomain}, ${rightDomain} with leftMember, rightMember`,
      `  have function := ${name}.function${paramAt ? ` at ${paramAt}` : ""}${[...guards, ...requirementNames].length ? ` with ${[...guards, ...requirementNames].join(", ")}` : ""}`,
      ...(call ? ["  unfold call2"] : []),
      `  exact FunctionBetween.apply_closed with function, pairMember`,
    ];
    const applyClosed = elaborateTheorem(kernel, asLines(closedSource), scope);
    return { definition: graph.definition, theorems: [...graph.theorems, apply, applyClosed] };
  } finally {
    environment.captureTacticTraces = previousTraces;
  }
}

/** Bounded graph with an author supplied, checked codomain proof. */
export function elaborateBoundedGraphDefinition(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope,
  coordinates?: { readonly left: string; readonly right: string },
): { readonly definition: string; readonly theorems: readonly string[] } {
  const header = block[0]!;
  const headerEnd = block.findIndex(line => line.text.startsWith("requires ") || line.text === "proof");
  const heading = joinDeclarationLines(block.slice(0, headerEnd < 0 ? block.length : headerEnd));
  // `defgraph f (A : Set) (x ∈ A) : B := value`: the last group binds the
  // index, the groups before it are the parameters.
  const parsed = parseDeclarationHeading(heading);
  const indexGroup = parsed.groups.at(-1);
  if (!parsed.name || !QUALIFIED_IDENTIFIER.test(parsed.name.text) || indexGroup?.open !== "(" ||
      indexGroup.member?.names.length !== 1 || parsed.between || !parsed.resultType?.text || !parsed.value?.text) {
    throw new SurfaceError(header.number, "expected `defgraph f (A : Set) (x ∈ A) : B := expression` followed by a closure proof");
  }
  const name = parsed.name.text;
  const parameterSource = heading.slice(parsed.name.end, indexGroup.whole.start).trim();
  const index = indexGroup.member.names[0]!;
  const domain = indexGroup.member.domain.text;
  const codomain = parsed.resultType.text;
  const written = parsed.value.text;
  // A value into ℝ, ℚ, or ℤ is read in that sort, so a quotient in it,
  // (1 + 1 / n) ^ n : ℝ, is the division there and not the naturals'.
  const codomainLabel = ({ "ℝ": "R", "ℚ": "Q", "ℤ": "Z" } as Record<string, string>)[codomain!.trim()];
  const value = codomainLabel && written!.includes("/") ? `(${written} : ${codomainLabel})` : written;
  const parameters = parseBinderGroups(parameterSource!, header.number);
  if (parameters.rest || parameters.binders.some(binder =>
    !["Set", "Nat", "Real"].includes(binder.type) || binder.implicit) ||
      parameters.binders.some(binder => binder.name === index)) throw new SurfaceError(header.number,
    "bounded graph parameters must be distinct explicit Set, Nat, or Real binders");
  const proofMarker = block.findIndex(line => line.text === "proof");
  if (proofMarker < 0) throw new SurfaceError(header.number,
    `defgraph ${name} needs a proof that ${value} belongs to ${codomain}`);
  const requirementLines = joinTheoremClauseContinuations(block.slice(headerEnd, proofMarker))
    .filter(line => line.text && !line.narrative);
  const requirements = requirementLines.map(line => {
    const parsed = requiresClause(line.text);
    if (!parsed?.name || !parsed.formula) throw new SurfaceError(line.number, "expected `requires name : proposition`");
    return { name: parsed.name, source: line.text, formula: parsed.formula };
  });
  const body = block.slice(proofMarker + 1).filter(line => line.text);
  if (!body.length) throw new SurfaceError(header.number, `defgraph ${name} needs a codomain proof body`);
  const arguments_ = parameters.binders.map(binder => binder.name);
  const paramDecl = parameterSource!.trim();
  const paramAt = arguments_.join(", ");
  const graph = arguments_.length ? `${name}(${paramAt})` : name!;
  const instantiation = (last: string): string => [paramAt, last].filter(Boolean).join(", ");
  const typedEvidence = parameters.binders.filter(isGuardBinder).map(() => "assumption");
  const proofInputs = (extra?: string): string =>
    [...typedEvidence, ...requirements.map(item => item.name), ...(extra ? [extra] : [])].join(", ");
  const graphPair = freshSurfaceVariable("graphPair", new Set([
    ...arguments_, index!, ...requirements.map(item => item.name),
  ]));
  const functionEvidence = freshSurfaceVariable("graphFunction", new Set([
    ...arguments_, index!, ...requirements.map(item => item.name),
  ]));
  const mappedEvidence = freshSurfaceVariable("graphMapped", new Set([
    ...arguments_, index!, ...requirements.map(item => item.name), functionEvidence,
  ]));
  const required = requirements.map(item => `  ${item.source}`).join("\n");
  const withRequirements = (extra?: string): string => [required, extra].filter(Boolean).join("\n");
  const indexPattern = new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_])${index}(?![\\p{L}\\p{M}\\p{N}_])`, "gu");
  const valueAt = (variable: string): string => value!.replace(indexPattern, variable);
  const indexType = domain === "ℕ" ? "Nat" : domain === "ℝ" ? "Real" : "Set";
  const memberRequirement = indexType === "Set" ? `  requires member : ${index} ∈ ${domain}` : undefined;
  const proveIndexMember = indexType === "Set" ? "" :
    `  have member : ${index} ∈ ${domain}\n    settle with ${indexType}`;
  // No synthetic proof source is assigned to an editor line. The resulting
  // theorems are still fully checked by the kernel and independent replayers.
  const asLines = (source: string): SourceLine[] => source.split("\n").map((raw, offset) => ({
    number: header.number + offset, text: raw.trim(), indent: raw.length - raw.trimStart().length,
  }));
  // The requirements and the index's membership are in scope for the value,
  // so that it may use the notation they supply, as the generated theorems do.
  const parameterScope = scopedBinders(scope, parameters.binders);
  const parameterNames = new Set(arguments_);
  const valueFacts: Formula[] = [];
  for (const item of requirements) {
    const text = item.formula;
    try {
      valueFacts.push(parseFormula(text, kernel, parameterNames, header.number,
        { ...parameterScope, localFormulas: () => [...(scope.localFormulas?.() ?? []), ...valueFacts] }));
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
    }
  }
  try { valueFacts.push(pred("in", v(index!), parseTerm(domain!, kernel, parameterNames, header.number, parameterScope))); }
  catch (error) { if (!(error instanceof SurfaceError)) throw error; }
  // A graph of two arguments reads its value at the coordinates of the
  // pair, which lie in the two domains: fst(p) ∈ A and snd(p) ∈ B.
  // The generated theorems read the value at the index and at the names
  // their proofs use for it, so the coordinates' memberships are in their
  // scope too, for the notation alone.
  const coordinateFacts: Formula[] = [];
  if (coordinates) {
    for (const name of [index!, "sourceIndex", "firstIndex", "secondIndex"]) {
      const indexed = new Set([...parameterNames, name]);
      for (const [side, set] of [["fst", coordinates.left], ["snd", coordinates.right]] as const) {
        try { coordinateFacts.push(parseFormula(`${side}(${name}) ∈ ${set}`, kernel, indexed, header.number, parameterScope)); }
        catch (error) { if (!(error instanceof SurfaceError)) throw error; }
      }
    }
    valueFacts.push(...coordinateFacts.slice(0, 2));
  }
  if (coordinateFacts.length) scope = { ...scope, notationFacts: [...(scope.notationFacts ?? []), ...coordinateFacts] };
  // The sorts of the parameters and of a natural or real index are in
  // scope for the value as well, so that f⁽ᵏ⁾(X) is a real under a real X.
  if (indexType !== "Set") valueFacts.push(pred(indexType, v(index!)));
  const parameterTyping = binderAssumptions(resolveBinderTypes(parameters.binders, kernel, { ...scope, line: header.number }, header.number));
  const valueScope: SurfaceScope = { ...parameterScope, localFormulas: () =>
    [...(scope.localFormulas?.() ?? []), ...parameterTyping, ...valueFacts] };
  const definition = elaborateExplicitDefinition(kernel,
    asLines(`def ${name} ${paramDecl} : Set := { (${index} ↦ (${value})) | ${index} ∈ ${domain} }`), valueScope);
  const environment = surfaceEnvironments.get(kernel)!;
  // The codomain, `: ℝ`, places the graph's values `f(x)` in its sort for
  // the notation around them, as a declared result sort does, and the
  // domain, `(x ∈ ℕ)`, places the index x, as a parameter's sort does.
  const valueSort = boundSortName(kernel, scope, parameters.binders, codomain!, header.number);
  const indexSort = boundSortName(kernel, scope, parameters.binders, domain!, header.number);
  if (valueSort || indexSort) environment.signatures.set(definition, {
    ...environment.signatures.get(definition)!, ...(valueSort ? { valueSort } : {}), ...(indexSort ? { indexSort } : {}),
  });
  const previousTraces = environment.captureTacticTraces;
  environment.captureTacticTraces = false;
  try {
    const closedSource = `theorem ${name}.closed ${paramDecl} (${index} : ${indexType})
${withRequirements(`  requires member : ${index} ∈ ${domain}`)}
  shows ${value} ∈ ${codomain}`;
    let closed: string;
    try {
      // This proof is authored, unlike the relates/function/value scaffolding.
      // Keep its original lines (including multiline headers and blank lines)
      // and honor the caller's tracing mode for this proof only.
      environment.captureTacticTraces = previousTraces;
      closed = elaborateTheorem(kernel, [
        ...asLines(closedSource).map(line => ({ ...line, number: header.number })),
        block[proofMarker]!, ...body,
      ], scope);
    } catch (error) {
      if (!(error instanceof SurfaceError)) throw error;
      throw new SurfaceError(error.line,
        `defgraph ${name} needs a checked codomain proof: ${error.message.replace(/^line \d+:\s*/, "")}`,
        error.partialTrace);
    } finally {
      environment.captureTacticTraces = false;
    }
    const relatesSource = `theorem ${name}.relates ${paramDecl} (${index} : ${indexType})
${withRequirements(memberRequirement)}
  shows relates(${graph}, ${index}, ${value})
proof
${proveIndexMember}
  unfold relates
  apply ${name}.membership.backward at ${instantiation(`(${index} ↦ (${value}))`)}
  witness ${index}
  refine ⟨member, rfl⟩`;
    const functionSource = `theorem ${name}.function ${paramDecl}
${required}
  shows FunctionBetween(${graph}, ${domain}, ${codomain})
proof
  unfold FunctionBetween
  constructor
  . unfold RelationBetween
    unfold Subset
    intros ${graphPair} member
    have data := ${name}.membership.forward at ${instantiation(graphPair)} with member
    rcases data with ⟨sourceIndex, sourceMember, shape⟩
    rw ← shape
    ${indexType === "Set" ? "" : `have typedIndex : ${indexType}(sourceIndex)\n      ${indexType === "Nat" ? "exact nat.omega.backward at sourceIndex with sourceMember" : "unfold Real\n      exact sourceMember"}`}
    have valueMember := ${name}.closed at ${instantiation("sourceIndex")} with ${[...typedEvidence, ...(indexType === "Set" ? [] : ["typedIndex"]), ...requirements.map(item => item.name), "sourceMember"].join(", ")}
    exact product.pair at sourceIndex, ${valueAt("sourceIndex")}, ${domain}, ${codomain} with sourceMember, valueMember
  . constructor
    . unfold Functional
      intros graphInput graphFirst graphInputFirst graphSecond graphInputSecond
      unfold relates at graphInputFirst
      have first := ${name}.membership.forward at ${instantiation("(graphInput ↦ graphFirst)")} with graphInputFirst
      rcases first with ⟨firstIndex, firstMember, firstShape⟩
      unfold relates at graphInputSecond
      have second := ${name}.membership.forward at ${instantiation("(graphInput ↦ graphSecond)")} with graphInputSecond
      rcases second with ⟨secondIndex, secondMember, secondShape⟩
      have firstCoordinates := orderedPair.injective at
        firstIndex, ${valueAt("firstIndex")}, graphInput, graphFirst with firstShape
      have secondCoordinates := orderedPair.injective at
        secondIndex, ${valueAt("secondIndex")}, graphInput, graphSecond with secondShape
      rcases firstCoordinates with ⟨firstSame, firstValue⟩
      rcases secondCoordinates with ⟨secondSame, secondValue⟩
      cc
    . intros ${index} indexMember
      ${indexType === "Set" ? "" : `have typedIndex : ${indexType}(${index})\n        ${indexType === "Nat" ? `exact nat.omega.backward at ${index} with indexMember` : "unfold Real\n        exact indexMember"}`}
      have valueMember := ${name}.closed at ${instantiation(index!)} with ${[...typedEvidence, ...(indexType === "Set" ? [] : ["typedIndex"]), ...requirements.map(item => item.name), "indexMember"].join(", ")}
      witness ${value}
      refine ⟨valueMember, _⟩
      exact ${name}.relates at ${instantiation(index!)} with ${[...typedEvidence, ...(indexType === "Set" ? [] : ["typedIndex"]), ...requirements.map(item => item.name), ...(indexType === "Set" ? ["indexMember"] : [])].join(", ")}`;
    const valueSource = `theorem ${name}.value ${paramDecl} (${index} : ${indexType})
${withRequirements(memberRequirement)}
  shows ${graph}[${index}] = ${value}
proof
${proveIndexMember}
  have ${functionEvidence} := ${name}.function${paramAt ? ` at ${paramAt}` : ""}${proofInputs() ? ` with ${proofInputs()}` : ""}
  have ${mappedEvidence} := ${name}.relates at ${instantiation(index!)} with ${[...typedEvidence, ...(indexType === "Set" ? [] : ["assumption"]), ...requirements.map(item => item.name), ...(indexType === "Set" ? ["member"] : [])].join(", ")}
  exact FunctionBetween.apply_value at
    ${graph}, ${domain}, ${codomain}, ${index}, ${value} with ${functionEvidence}, member, ${mappedEvidence}`;
    const relates = elaborateTheorem(kernel, asLines(relatesSource), scope);
    const functionLaw = elaborateTheorem(kernel, asLines(functionSource), scope);
    const valueLaw = elaborateTheorem(kernel, asLines(valueSource), scope);
    return { definition, theorems: [closed, relates, functionLaw, valueLaw] };
  } finally {
    environment.captureTacticTraces = previousTraces;
  }
}

export function elaboratePredicateDefinition(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string {
  const header = block[0]!;
  const match = /^predicate\s+(\S+)\s+(.+)$/.exec(joinDeclarationLines(block));
  if (!match) throw new SurfaceError(header.number, "malformed predicate definition");
  const [, rawName, tail] = match;
  if (!QUALIFIED_IDENTIFIER.test(rawName!)) throw new SurfaceError(header.number, "malformed predicate name");
  const parsedHeader = parseBinderGroups(tail!, header.number);
  const body = /^:=\s*(.+)$/.exec(parsedHeader.rest);
  if (!body) throw new SurfaceError(header.number, "expected `predicate P {A : Set} (x : T(A)) := ...`");
  const rhs = body[1]!;
  const name = qualifyDeclaration(surfaceSymbol(rawName!), scope, { kernel, kind: "predicate", arity: parsedHeader.binders.length });
  const binders = resolveBinderTypes(parsedHeader.binders, kernel, scope, header.number);
  scope = scopedBinders(scope, binders);
  const variables = new Set(binders.map(item => item.name));
  surfaceEnvironments.get(kernel)!.signatures.set(name, { kind: "predicate", parameters: binders });
  try {
    const declaredBody = parseFormula(rhs!, kernel, variables, header.number, scope);
    // Soft-typed predicate parameters are part of the predicate's extension,
    // and do more than guide elaboration.  Thus `P(x : Nat)`
    // means `Nat(x) and ...`, allowing P(x) itself to recover the domain fact.
    // Set and Class are the ambient sorts and contribute no guard.
    const guardedBody = binderAssumptions(binders)
      .reduceRight<Formula>((result, guard) => and(guard, result), declaredBody);
    kernel.definePredicate(name, binders.map(item => item.name), guardedBody);
  } catch (error) {
    if (error instanceof SurfaceError) throw error;
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  return name;
}

/**
 * A declaration ends at the next top-level declaration keyword, so its
 * physical lines can be parsed as one expression. Whitespace is insignificant
 * in Grace17 terms and formulas; joining with a single space also prevents two
 * adjacent tokens from being accidentally fused.
 */
export function joinDeclarationLines(block: readonly SourceLine[]): string {
  return block.map(line => line.text).join(" ");
}

/** Join physical lines belonging to a `| pattern => body` equation. */
export function joinDefinitionClauseContinuations(block: readonly SourceLine[]): readonly SourceLine[] {
  const result: SourceLine[] = [];
  for (const line of block) {
    const previous = result.at(-1);
    if (previous && !line.text.startsWith("|") && !line.text.startsWith("descends ") && previous.text.startsWith("|")) {
      result[result.length - 1] = { ...previous, text: `${previous.text} ${line.text}` };
    } else {
      result.push(line);
    }
  }
  return result;
}

export function elaborateDefinition(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string {
  const header = block[0]!;
  block = joinDefinitionClauseContinuations(block);
  const stray = block.slice(1).find(line => !line.text.startsWith("|") && !line.text.startsWith("descends "));
  if (stray) {
    throw new SurfaceError(stray.number,
      "expected a defining equation or descends clause; a definition header continues on more indented lines only");
  }
  const match = /^(?:def|define)\s+(\S+)\s+(.+)$/.exec(header.text);
  if (!match) throw new SurfaceError(header.number, "malformed definition header");
  const [, rawName, tail] = match;
  if (!QUALIFIED_IDENTIFIER.test(rawName!)) throw new SurfaceError(header.number, "malformed definition name");
  const parsedHeader = parseBinderGroups(tail!, header.number);
  const result = /^(?:->|→)\s*(.+)$/.exec(parsedHeader.rest);
  if (!result) throw new SurfaceError(header.number, "expected `def f {A : Set} (x : T(A)) -> Set`");
  const rawResultType = result[1]!.trim();
  const name = qualifyDeclaration(surfaceSymbol(rawName!), scope);
  scope = { ...scope, pendingFunction: name };
  const binders = resolveBinderTypes(parsedHeader.binders, kernel, scope, header.number);
  scope = scopedBinders(scope, binders);
  const rawType = surfaceType(rawResultType);
  const resultDescriptor = resolvedResultType(rawType, kernel, scope, header.number, binders);
  surfaceEnvironments.get(kernel)!.signatures.set(name, {
    kind: "function", parameters: binders, resultType: resultDescriptor.type, resultTypeArguments: resultDescriptor.arguments,
    ...(resultDescriptor.guard ? { resultGuard: resultDescriptor.guard } : {}),
  });
  const descents = block.filter(line => line.text.startsWith("descends "));
  if (descents.length > 1) throw new SurfaceError(descents[1]!.number, "duplicate descends clause");
  const descent = descents[0];

  // A name bound by the header is a variable pattern in every equation,
  // whatever constructors share its spelling: `(add zero : Set)` keeps
  // `zero` a parameter. Constructors are matched in the decreasing
  // parameter's position only.
  const parameterNames = new Set(binders.map(item => item.name));
  const equationLines: { readonly line: SourceLine; readonly patternTexts: readonly string[] }[] = [];
  const equations: RecursiveEquation[] = block.filter(line => line.text.startsWith("|")).map(line => {
    const equationMatch = /^\|\s*(.*?)\s*(?:=>|⇒)\s*(.+)$/.exec(line.text);
    if (!equationMatch) throw new SurfaceError(line.number, "malformed defining equation");
    const patternTexts = splitTopLevel(equationMatch[1]!, ",");
    const explicitBinders = binders.filter(item => !item.implicit);
    if (patternTexts.length !== explicitBinders.length) {
      throw new SurfaceError(line.number, `expected ${explicitBinders.length} explicit patterns; implicit parameters are omitted`);
    }
    let explicitIndex = 0;
    const patterns = binders.map(binder => binder.implicit
      ? bind(binder.name)
      : parsePattern(patternTexts[explicitIndex++]!, kernel, scope, line.number, parameterNames));
    const variables = new Set<string>();
    patterns.forEach(pattern => collectPatternBindings(pattern, variables));
    equationLines.push({ line, patternTexts });
    return { patterns, body: parseTerm(equationMatch[2]!, kernel, variables, line.number, scope) };
  });
  if (equations.length === 0) throw new SurfaceError(header.number, `definition ${name} has no equations`);
  let decreasingParameter: number;
  let datatype: string;
  if (descent) {
    const decreasingName = descent.text.slice("descends ".length).trim();
    decreasingParameter = binders.findIndex(item => item.name === decreasingName);
    if (decreasingParameter < 0) throw new SurfaceError(descent.number, `unknown decreasing parameter ${decreasingName}`);
    const firstConstructor = equations.map(equation => equation.patterns[decreasingParameter]!)
      .find(pattern => pattern.tag === "ctor");
    const data = [...kernel.datatypes.values()].find(item => item.predicate === binders[decreasingParameter]!.type ||
      (binders[decreasingParameter]!.type === "Set" && firstConstructor?.tag === "ctor" &&
        item.constructors.some(ctor => ctor.name === firstConstructor.name)));
    if (!data) throw new SurfaceError(descent.number, `parameter ${decreasingName} does not have an inductive datatype`);
    datatype = data.name;
  } else {
    const candidates = binders.flatMap((binder, index) => {
      const roots = equations.map(equation => equation.patterns[index]!);
      // Set-valued executable code can state its constructor domain through
      // exhaustive patterns without claiming an unconstructed carrier set.
      const firstConstructor = roots.find(pattern => pattern.tag === "ctor");
      const data = [...kernel.datatypes.values()].find(item => item.predicate === binder.type ||
        (binder.type === "Set" && firstConstructor?.tag === "ctor" &&
          item.constructors.some(ctor => ctor.name === firstConstructor.name)));
      if (!data) return [];
      const constructors = data.constructors.map(item => item.name);
      const names = new Set(roots.filter(pattern => pattern.tag === "ctor").map(pattern => pattern.name));
      const exhaustive = roots.every(pattern => pattern.tag === "ctor") &&
        constructors.every(constructor => names.has(constructor)) && names.size === constructors.length;
      return exhaustive ? [{ index, datatype: data.name }] : [];
    });
    if (candidates.length === 0) {
      throw new SurfaceError(header.number, `cannot infer structural descent for ${name}; add descends <parameter>`);
    }
    if (candidates.length > 1) {
      throw new SurfaceError(header.number, `structural descent for ${name} is ambiguous; add descends <parameter>`);
    }
    decreasingParameter = candidates[0]!.index;
    datatype = candidates[0]!.datatype;
  }
  equations.forEach((equation, equationIndex) => {
    const explicit = binders.flatMap((binder, index) => binder.implicit ? [] : [index]);
    equation.patterns.forEach((pattern, index) => {
      if (index === decreasingParameter || pattern.tag === "bind") return;
      const { line, patternTexts } = equationLines[equationIndex]!;
      const written = patternTexts[explicit.indexOf(index)]?.trim() ?? binders[index]!.name;
      throw new SurfaceError(line.number,
        `the pattern ${written} for parameter ${binders[index]!.name} of ${rawName} names a constructor, but only ` +
        `the decreasing parameter ${binders[decreasingParameter]!.name} is matched structurally; ` +
        `write the parameter's name there`);
    });
  });
  try {
    kernel.defineStructuralFunction({
      name: name!,
      parameters: binders.map(item => item.name),
      datatype,
      decreasingParameter,
      equations,
    });
  } catch (error) {
    if (error instanceof KernelError) throw new SurfaceError(header.number, error.message);
    throw error;
  }
  return name!;
}

/**
 * Which of the formulas a proof assumes: one pass over the proof, shared
 * subproofs visited once, stopping as soon as every formula is found. A
 * nested introduction of a formula counts as a use, which errs toward
 * keeping a premise.
 */
export function assumptionsUsed(proof: Proof, formulas: readonly Formula[]): boolean[] {
  const used = formulas.map(() => false);
  let remaining = formulas.length;
  const visited = new Set<object>();
  const walk = (node: unknown): void => {
    if (remaining === 0 || typeof node !== "object" || node === null) return;
    if (Array.isArray(node)) { for (const item of node) walk(item); return; }
    if ("tag" in node || visited.has(node)) return;
    visited.add(node);
    if ("rule" in node && (node as Proof).rule === "assumption") {
      const formula = (node as { formula: Formula }).formula;
      for (let index = 0; index < formulas.length; index += 1) {
        if (!used[index] && formulaEquals(formulas[index]!, formula)) { used[index] = true; remaining -= 1; }
      }
      return;
    }
    for (const key in node) walk((node as Record<string, unknown>)[key]);
  };
  walk(proof);
  return used;
}

/**
 * The section hypotheses a theorem's proof does not use, each a warning:
 * the hypothesis stays a premise of the theorem, which every application
 * then has to supply, and a theorem that needs none of a section's
 * hypotheses may belong outside the section. The message says when the
 * part of the statement outside the section hypotheses shares no
 * variable with the hypothesis either.
 */
export function unusedSectionHypothesisWarnings(
  kernel: Kernel, name: string, written: string, hypotheses: readonly SourceLine[], line: number,
): SurfaceWarning[] {
  const statement = kernel.theorems.get(name);
  const proof = kernel.theoremProofs.get(name);
  if (!statement || !proof) return [];
  const formulas = hypotheses.flatMap(item => item.parsedFormula ? [item.parsedFormula] : []);
  const own: Formula[] = [];
  // The section hypotheses the statement takes: an instance takes only
  // those its conclusion fixes, and the others are not premises to warn about.
  const premises: Formula[] = [];
  let spine: Formula = statement;
  for (;;) {
    if (spine.tag === "forall") { spine = spine.body; continue; }
    if (spine.tag === "imp") {
      const inherited = formulas.find(item => formulaEquals(item, spine.left));
      if (inherited) premises.push(inherited); else own.push(spine.left);
      spine = spine.right;
      continue;
    }
    break;
  }
  own.push(spine);
  const mentioned = new Set(own.flatMap(item => [...freeFormulaVariables(item)]));
  const warnings: SurfaceWarning[] = [];
  const used = assumptionsUsed(proof, formulas);
  for (const item of hypotheses) {
    const formula = item.parsedFormula;
    if (!formula || !premises.includes(formula) || used[formulas.indexOf(formula)]) continue;
    const label = requiresName(item.text) ?? formatFormula(formula);
    const shared = [...freeFormulaVariables(formula)].some(variable => mentioned.has(variable));
    warnings.push({ theorem: name, line, message:
      `section hypothesis ${label} is a premise of ${written} that its proof does not use${shared ? "" : " and that shares no variable with its statement"}` });
  }
  return warnings;
}

/**
 * The section hypotheses that none of a definition's proof obligations
 * uses: the premises of its laws that its existence, uniqueness, or
 * closure proofs leave untouched.
 */
export function unusedDefinitionHypothesisWarnings(
  kernel: Kernel, definition: string, obligations: readonly string[], hypotheses: readonly SourceLine[], line: number,
): SurfaceWarning[] {
  const formulas = hypotheses.flatMap(item => item.parsedFormula ? [item.parsedFormula] : []);
  if (!formulas.length || !obligations.length) return [];
  const used = formulas.map(() => false);
  for (const name of obligations) {
    const proof = kernel.theoremProofs.get(name);
    if (!proof) continue;
    assumptionsUsed(proof, formulas).forEach((flag, index) => { if (flag) used[index] = true; });
  }
  return hypotheses.flatMap(item => {
    const formula = item.parsedFormula;
    if (!formula || used[formulas.indexOf(formula)]) return [];
    const label = requiresName(item.text) ?? formatFormula(formula);
    return [{ theorem: definition, line, message:
      `section hypothesis ${label} is a premise of the laws of ${shortName(definition)} that its proofs do not use` }];
  });
}
