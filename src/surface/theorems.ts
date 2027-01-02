// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { afterHead, isIdentifier, simpRules, tacticStep } from "./tactic-syntax.ts";
import { closingBracket } from "./declaration-syntax.ts";
import { parseDeclarationHeading, requiresClause, requiresName } from "./declaration-syntax.ts";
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
import { surfaceEnvironments, surfaceSorries, surfaceState } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, malformedIdentifier, surfaceSymbol } from "./syntax.ts";
import type { Binder, SourceLine } from "./syntax.ts";
import { isUserTacticInvocation } from "./structures.ts";
import { elaborateTacticTheorem } from "./tactic-engine.ts";
import { joinTheoremClauseContinuations, tacticState } from "./tactic-support.ts";
import { elaborateCase } from "./cases.ts";
import { defaultGroundRules, defaultSettleRules, qualifyDeclaration, resolveExisting, resolveOptional, resolveRules, scopeVisibility, visibleInfixNotationGroups } from "./resolution.ts";
import { binderAssumptions, parseBinderGroups, resolveBinderTypes, scopedBinders } from "./binders.ts";
import { findTopLevel, findTopLevelWord, parseFormula, parsePattern } from "./formula-parser.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

export function elaborateTheorem(kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope): string {
  const header = block[0]!;
  block = joinTheoremClauseContinuations(block);
  const narrative = block.flatMap(line => line.narrative ? [line.narrative] : []);
  const emptyNarrative = narrative.find(entry => !entry.text);
  if (emptyNarrative) throw new SurfaceError(emptyNarrative.line, "proof narrative text cannot be empty");
  const theoremBodyForValidation = joinTacticContinuations(block.slice(1).filter(line => !line.narrative)).flatMap(splitTacticLine);
  const stray = theoremBodyForValidation.find(line =>
    line.text !== "proof" && !line.text.startsWith("shows ") && !line.text.startsWith("requires ") && !line.text.startsWith("induction ") &&
    !line.text.startsWith("|") && !line.text.startsWith("settle") && !line.text.startsWith("witness ") && !line.text.startsWith("use ") &&
    !line.text.startsWith("have ") && !line.text.startsWith("apply ") && !line.text.startsWith("exact ") && !line.text.startsWith("show ") && !line.text.startsWith("refine ") &&
    line.text !== "calc" && !/^.+\s+:=\s+.+$/u.test(line.text) &&
    !["exact?", "apply?", "rw?", "typecheck", "synthesize"].includes(line.text) &&
    !line.text.startsWith("specialize ") &&
    !line.text.startsWith("intro") && !line.text.startsWith("by_contra ") && !line.text.startsWith("by_cases ") && !line.text.startsWith("obtain ") && !line.text.startsWith("unfold ") &&
    !line.text.startsWith("ext ") && !line.text.startsWith("try ") && !line.text.startsWith("all_goals ") && !line.text.includes("<;>") &&
    !line.text.startsWith("simp") && !line.text.startsWith("ring") && !line.text.startsWith("linear_combination ") && !/^wu(?:\s|$)/u.test(line.text) && !line.text.startsWith("rewrite ") && !line.text.startsWith("rw ") && !line.text.startsWith("rwa ") &&
    !line.text.startsWith("cases ") && !line.text.startsWith("rcases ") && !line.text.startsWith("clear ") &&
    !line.text.startsWith("rename ") && !line.text.startsWith("revert ") && !line.text.startsWith("symm at ") && !line.text.startsWith("set ") && !line.text.startsWith("change ") &&
    !/^(?:cc|congruence)\s*\[/u.test(line.text) &&
    !/^(?:n?linarith|positivity)\s*\[/u.test(line.text) && line.text !== "nlinarith" &&
    !["left", "right", "constructor", "split", "assumption", "contradiction", "exfalso", "by_contra", "reflexivity", "rfl", "symm", "compute", "decide", "ring", "field", "arith", "linarith", "omega", "positivity", "split_ifs", "tauto", "cc", "congruence", "sorry"].includes(line.text) &&
    !isUserTacticInvocation(kernel, line.text, scope));
  if (stray) {
    throw new SurfaceError(stray.number,
      `unexpected line in theorem: \`${stray.text}\`; a theorem holds requires and shows clauses, ` +
      "a proof marker, an induction clause, case lines `| C(x) =>`, and tactic steps such as have, exact, " +
      "apply, rw, simp, intro, obtain, cases, and calc; a proposition continued from the line above must " +
      "be more indented, after an operator or a comma, or begin with one");
  }
  const heading = parseDeclarationHeading(header.text);
  if (!["theorem", "lemma", "instance"].includes(heading.keyword) || heading.modifiers.length || !heading.name) {
    throw new SurfaceError(header.number, "malformed theorem header");
  }
  const declarationKind = heading.keyword;
  const rawName = heading.name.text;
  const binderText = header.text.slice(heading.name.end).trim() || undefined;
  if (!QUALIFIED_IDENTIFIER.test(rawName!)) throw new SurfaceError(header.number, malformedIdentifier("theorem", rawName!));
  const name = qualifyDeclaration(surfaceSymbol(rawName!), scope);
  const parsedHeader = binderText === undefined ? { binders: [] as Binder[], rest: "" } : parseBinderGroups(binderText, header.number);
  if (parsedHeader.rest) throw new SurfaceError(header.number, `unexpected theorem header text ${parsedHeader.rest}`);
  // A binder typed by a structure variable of the header, (g : G), is
  // resolved once the requires clauses are read, since the hypothesis
  // supplying G's carrier, Group(G), may be among them. A generated
  // theorem brings its binders resolved.
  const deferred = new Set<string>();
  let binders = header.parsedBinders ?? resolveBinderTypes(parsedHeader.binders, kernel, scope, header.number, [], new Set(), deferred);
  const outerScope = scope;
  scope = scopedBinders(scope, binders);
  if (binders.some(b => scope.rings?.some(r => r.name === b.name)))
    throw new SurfaceError(header.number, "theorem variable collides with a ring notation name");
  const variables = new Set(binders.map(item => item.name));
  const parseRequirements = (): ParsedRequirement[] => {
    const earlierRequirements: Formula[] = [];
    return block.filter(line => line.text.startsWith("requires "))
      .map(line => {
        const requirement = parseRequirement(line, kernel, variables, {
          ...scope, localFormulas: () => [...binderAssumptions(binders), ...earlierRequirements, ...(scope.notationFacts ?? [])],
        });
        earlierRequirements.push(requirement.formula);
        return requirement;
      });
  };
  let parsedRequirements = parseRequirements();
  let requirements = parsedRequirements.map(item => item.formula);
  if (deferred.size) {
    binders = resolveBinderTypes(parsedHeader.binders, kernel, {
      ...outerScope, localFormulas: () => [...(outerScope.localFormulas?.() ?? []), ...requirements],
    }, header.number);
    scope = scopedBinders(outerScope, binders);
    // The requirements are read again with the binders' carriers in scope.
    parsedRequirements = parseRequirements();
    requirements = parsedRequirements.map(item => item.formula);
  }
  surfaceEnvironments.get(kernel)!.signatures.set(name, {
    kind: "theorem", parameters: binders, requirementCount: requirements.length,
  });
  scope = {
    ...scope,
    localFormulas: () => [...binderAssumptions(binders), ...requirements, ...(scope.notationFacts ?? [])],
  };
  const showsLines = block.filter(line => line.text.startsWith("shows "));
  if (showsLines.length > 1) throw new SurfaceError(showsLines[1]!.number, "duplicate shows clause");
  const shows = showsLines[0];
  if (!shows) throw new SurfaceError(header.number, `theorem ${name} needs a shows clause`);
  const showsBody = shows.text.slice("shows ".length);
  const inlineProof = shows.parsedFormula ? undefined : splitInlineProof(showsBody);
  const proofLines = block.filter(line => line.text === "proof");
  if (proofLines.length > 1) throw new SurfaceError(proofLines[1]!.number, "duplicate proof marker");
  if (inlineProof && proofLines.length) throw new SurfaceError(proofLines[0]!.number, "theorem has both an inline and a proof-block proof");
  if (!inlineProof && proofLines.length === 0) throw new SurfaceError(header.number, `theorem ${name} needs a proof block or trailing by tactic`);
  const goal = shows.parsedFormula ?? parseFormula(inlineProof?.formula ?? showsBody, kernel, variables, shows.number, scope);
  // An instance in a section takes only the section context its conclusion
  // and own premises mention, and of the section hypotheses only those of
  // predicate shape: synthesis matches the conclusion against a goal and
  // supplies predicate premises from the facts in scope, so a hypothesis
  // about a variable the conclusion does not fix, or an equation, could
  // never be supplied. The dropped context is remembered so that a proof
  // reaching for it is told why it is absent.
  let sectionBindings = scope.sectionBindings?.() ?? [];
  const sectionNames = new Set(sectionBindings.map(item => item.name));
  const droppedContext: { readonly name: string; readonly why: string }[] = [];
  if (declarationKind === "instance" && sectionBindings.length) {
    const sectionVariables = new Set(sectionBindings.filter(item => item.kind === "section variable").map(item => item.name));
    const sectionHypotheses = new Set(sectionBindings.filter(item => item.kind === "section hypothesis").map(item => item.name));
    const own = parsedRequirements.filter(item => !item.name || !sectionHypotheses.has(item.name));
    const mentioned = new Set([
      ...freeFormulaVariables(goal),
      ...own.flatMap(item => [...freeFormulaVariables(item.formula)]),
      ...binderAssumptions(binders.filter(item => !sectionVariables.has(item.name)))
        .flatMap(item => [...freeFormulaVariables(item)]),
    ]);
    // A hypothesis-shaped premise fixes its other variables from a fact of
    // its shape once one of them is mentioned, as `Module(M, R)` fixes `R`
    // for a conclusion about `M`; the closure is taken before any premise
    // is judged, so declaration order does not matter.
    const visibility = scopeVisibility(kernel, scope);
    const binds = (formula: Formula): boolean => {
      const atoms: Formula[] = [];
      const flatten = (item: Formula): void => {
        if (item.tag === "and") { flatten(item.left); flatten(item.right); } else atoms.push(item);
      };
      flatten(formula);
      return atoms.every(atom => atom.tag === "pred" && isBindingPredicate(kernel, atom.pred, visibility));
    };
    const inherited = parsedRequirements.filter(item => item.name && sectionHypotheses.has(item.name));
    for (let changed = true; changed;) {
      changed = false;
      for (const item of inherited) {
        if (!instancePremiseShape(item.formula) || !binds(item.formula)) continue;
        const free = [...freeFormulaVariables(item.formula)];
        if (!free.some(name => mentioned.has(name)) || free.every(name => mentioned.has(name))) continue;
        free.forEach(name => mentioned.add(name));
        changed = true;
      }
    }
    const kept = parsedRequirements.filter(item => {
      if (!item.name || !sectionHypotheses.has(item.name)) return true;
      const absent = [...freeFormulaVariables(item.formula)].filter(name => !mentioned.has(name));
      if (absent.length) {
        droppedContext.push({ name: item.name, why: `the conclusion does not mention ${absent.join(", ")}` });
        return false;
      }
      if (!instancePremiseShape(item.formula)) {
        droppedContext.push({ name: item.name, why: "an instance's premises must be predicates, and it is not one" });
        return false;
      }
      return true;
    });
    if (kept.length !== parsedRequirements.length || binders.some(item => sectionVariables.has(item.name) && !mentioned.has(item.name))) {
      for (const binder of binders) {
        if (sectionVariables.has(binder.name) && !mentioned.has(binder.name)) {
          droppedContext.push({ name: binder.name, why: "the conclusion does not mention it" });
        }
      }
      binders = binders.filter(item => !sectionVariables.has(item.name) || mentioned.has(item.name));
      parsedRequirements = kept;
      requirements = kept.map(item => item.formula);
      const droppedNames = new Set(droppedContext.map(item => item.name));
      sectionBindings = sectionBindings.filter(item => !droppedNames.has(item.name));
      surfaceEnvironments.get(kernel)!.signatures.set(name, {
        kind: "theorem", parameters: binders, requirementCount: requirements.length,
      });
      scope = { ...scopedBinders(scope, binders), localFormulas: () => [...binderAssumptions(binders), ...requirements, ...(scope.notationFacts ?? [])] };
    }
  }
  if (declarationKind === "instance") validateInstanceDeclaration(kernel, goal, requirements, binders, header.number, scopeVisibility(kernel, scope));
  // induction xs <;> t: every constructor case runs t, as if each case
  // header were written with t after its arrow.
  let inductionTail: string | undefined;
  block = block.map(line => {
    const chained = /^(induction\s.+?)\s*<;>\s*(.+)$/u.exec(line.text);
    if (!chained) return line;
    inductionTail = chained[2]!;
    return { ...line, text: chained[1]! };
  });
  const inductionPattern = /^induction\s+([\p{L}_][\p{L}\p{M}\p{N}_']*)(?:\s+generalizing\s+((?!with(?:\s|$))[\p{L}_][\p{L}\p{M}\p{N}_']*(?:\s+(?!with(?:\s|$))[\p{L}_][\p{L}\p{M}\p{N}_']*)*))?(?:\s+with)?$/u;
  const inductionLines = block.filter(line => inductionPattern.test(line.text));
  if (inductionLines.length > 1) throw new SurfaceError(inductionLines[1]!.number, "duplicate induction clause");
  const inductionLine = inductionLines[0];
  if (inlineProof && inductionLine) throw new SurfaceError(inductionLine.number, "inline proofs cannot also use an induction clause");
  // The names the proof can use without naming a declaration, for the
  // trace: section variables and hypotheses, the header's binders, and its
  // named premises, each with the line that binds it.
  const scopeEntries: TacticScopeEntry[] = [
    ...sectionBindings,
    ...binders.filter(binder => !sectionNames.has(binder.name))
      .map(binder => ({ name: binder.name, kind: "binder" as const, line: header.number, sort: binder.type })),
    ...block.filter(line => line.text.startsWith("requires ")).flatMap(line => {
      const named = requiresName(line.text);
      return named && !sectionNames.has(named) ? [{ name: named, kind: "premise" as const, line: line.number }] : [];
    }),
  ];
  if (!inductionLine) {
    const marker = proofLines[0] ?? shows;
    const steps = inlineProof
      ? splitTacticLine({
        number: shows.number, text: inlineProof.tactic, indent: shows.indent,
        columnStart: (shows.columnStart ?? 1) + "shows ".length + inlineProof.tacticOffset,
        columnEnd: shows.columnEnd,
      })
      : joinTacticContinuations(block.filter(line => line.number > marker.number && !line.narrative &&
        !line.text.startsWith("shows ") && !line.text.startsWith("requires "))).flatMap(splitTacticLine);
    if (inlineProof && steps.length !== 1) {
      throw new SurfaceError(shows.number, "trailing by expects exactly one tactic; write a proof block for a sequence");
    }
    try {
      if (narrative.length === 0 && steps.length === 1 && (steps[0]!.text.startsWith("settle") || steps[0]!.text.startsWith("witness "))) {
        elaborateDirectTheorem(kernel, name, binders, requirements, goal, steps[0]!, scope);
      } else {
        if (steps.length === 0) {
          const initial = tacticState(goal, [...binderAssumptions(binders), ...requirements], new Map());
          throw new SurfaceError(marker.number, "empty proof block", {
            initial,
            steps: [],
            ...(narrative.length ? { narrative } : {}),
            ...(scopeEntries.length ? { scope: scopeEntries } : {}),
          });
        }
        elaborateTacticTheorem(kernel, name, binders, requirements, parsedRequirements.map(item => item.name), goal, steps, scope, undefined, narrative, scopeEntries);
      }
    } catch (error) {
      // A proof of an instance that reaches for section context the
      // instance does not take is told why the context is absent.
      if (error instanceof SurfaceError && droppedContext.length) {
        const named = droppedContext.filter(item =>
          new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_.])${item.name}(?![\\p{L}\\p{M}\\p{N}_])`, "u").test(error.message) ||
          steps.some(step => new RegExp(`(?<![\\p{L}\\p{M}\\p{N}_.])${item.name}(?![\\p{L}\\p{M}\\p{N}_])`, "u").test(step.text)));
        const explained = named.length ? named : droppedContext;
        error.message += `; the instance ${rawName} takes only the section context its conclusion fixes: ` +
          explained.map(item => `${item.name} is absent because ${item.why}`).join("; ");
      }
      throw error;
    }
    if (declarationKind === "instance") registerInstanceDeclaration(kernel, name, scope);
    return name!;
  }
  const inductionMatch = inductionPattern.exec(inductionLine.text)!;
  const inductionVariable = inductionMatch[1]!;
  const generalizedNames = inductionMatch[2]?.trim().split(/\s+/u) ?? [];
  if (new Set(generalizedNames).size !== generalizedNames.length) {
    throw new SurfaceError(inductionLine.number, "duplicate generalized induction variable");
  }
  const inductionIndex = binders.findIndex(item => item.name === inductionVariable);
  if (inductionIndex < 0) throw new SurfaceError(inductionLine.number, `unknown induction variable ${inductionVariable}`);
  const inductionDatatype = [...kernel.datatypes.values()].find(item => item.predicate === binders[inductionIndex]!.type);
  if (!inductionDatatype) throw new SurfaceError(inductionLine.number, "induction requires an inductive datatype binder");
  const inductionParameters = binders[inductionIndex]!.typeArguments ?? [];
  for (const generalizedName of generalizedNames) {
    if (generalizedName === inductionVariable) {
      throw new SurfaceError(inductionLine.number, `cannot generalize the induction variable ${inductionVariable}`);
    }
    if (!binders.some(item => item.name === generalizedName)) {
      throw new SurfaceError(inductionLine.number, `unknown generalized variable ${generalizedName}`);
    }
  }
  const generalizedSet = new Set(generalizedNames);
  let changed = true;
  while (changed) {
    changed = false;
    for (const binder of binders) {
      if (binder.name === inductionVariable || generalizedSet.has(binder.name)) continue;
      const assumptions = binderAssumptions([binder]);
      if (assumptions.some(formula => [...generalizedSet].some(name => freeFormulaVariables(formula).has(name)))) {
        generalizedSet.add(binder.name);
        changed = true;
      }
    }
  }
  const generalizedBinders = binders.filter(item => generalizedSet.has(item.name));
  const dependentRequirements = parsedRequirements.filter(item => {
    const free = freeFormulaVariables(item.formula);
    return free.has(inductionVariable) || [...generalizedSet].some(name => free.has(name));
  });

  const outerBinders = binders.filter(item => item.name !== inductionVariable && !generalizedSet.has(item.name));
  const generalizedAssumptions = [
    ...binderAssumptions(generalizedBinders),
    ...dependentRequirements.map(item => item.formula),
  ];
  const auxiliaryName = `${name}.generalized_induction_aux`;
  const inductionAssumption = pred(inductionDatatype.predicate, ...inductionParameters, v(inductionVariable));
  // The declared statement from the auxiliary induction theorem, each outer
  // assumption discharged by `discharge`, the others assumed.
  const instantiateAuxiliary = (assumptions: readonly Formula[], discharge: ReadonlyMap<string, Proof>): Proof => {
    let result: Proof = theorem(auxiliaryName);
    for (const binder of outerBinders) result = forallElim(result, v(binder.name));
    result = forallElim(result, v(inductionVariable));
    result = impElim(result, assume(inductionAssumption));
    for (const assumption of assumptions) result = impElim(result, discharge.get(formulaCanonical(assumption)) ?? assume(assumption));
    for (const binder of generalizedBinders) result = forallElim(result, v(binder.name));
    for (const assumption of generalizedAssumptions) result = impElim(result, assume(assumption));
    return result;
  };
  // The steps between `proof` and the induction clause are run first, against
  // the declared goal, and each fact they prove that mentions neither the
  // induction variable nor a generalized one is kept in every case, as a
  // premise of the motive. The internal step that ends them closes the goal
  // from the auxiliary induction theorem, discharging each kept premise by
  // the fact's proof where that proof is in scope: the facts before it are
  // assumptions there, as they are not at the top of the theorem.
  const prefixSteps = joinTacticContinuations(block.filter(line => line.number > (proofLines[0]?.number ?? shows.number) &&
    line.number < inductionLine.number && !line.narrative && !line.text.startsWith("shows ") && !line.text.startsWith("requires ")))
    .flatMap(splitTacticLine);
  const keptFacts: { readonly name: string; readonly formula: Formula }[] = [];
  let prefixTrace: TacticTraceStep[] = [];
  let prefixProof: Proof | undefined;
  if (prefixSteps.length) {
    const seedAssumptions = [...binderAssumptions(binders), ...requirements];
    const seed: TacticScriptSeed = {
      assumptions: seedAssumptions,
      locals: new Map(requirements.map((formula, index) => [parsedRequirements[index]!.name ?? `requirement${index + 1}`, { formula, proof: assume(formula) }])),
      variables: new Set(binders.map(item => item.name)),
    };
    const boundNames = new Set(binders.map(item => item.name));
    const caseLines = block.filter(line => line.number > inductionLine.number);
    const handoff = (current: Formula, locals: ReadonlyMap<string, LocalProof>): Proof => {
      if (!formulaEquals(current, goal)) {
        throw new SurfaceError(inductionLine.number,
          `the steps before induction changed the goal to ${formatFormula(current)}; ` +
          "induction proves the goal as stated, so state facts with have before it");
      }
      const discharge = new Map<string, Proof>();
      for (const [factName, local] of locals) {
        if (seed.locals.get(factName)?.formula === local.formula) continue;
        const origin = (): SourceLine =>
          prefixSteps.find(step => new RegExp(`^have\\s+${factName}(?:\\s|:|$)`, "u").test(step.text)) ?? inductionLine;
        const free = freeFormulaVariables(local.formula);
        const dependent = [inductionVariable, ...generalizedSet].find(variable => free.has(variable));
        if (dependent) {
          throw new SurfaceError(origin().number,
            `fact ${factName} mentions the induction variable ${dependent}, so the induction cases cannot keep it; ` +
            `prove it inside the cases, or state it before induction without ${dependent}`);
        }
        // A fact no case names is not kept: keeping one makes it a hypothesis
        // of the induction's statement, which is then admitted through an
        // auxiliary theorem, and the proofs that never use it need none.
        const escaped = factName.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
        const named = caseLines.some(line =>
          new RegExp(`(^|[^\\p{L}\\p{N}_'.])${escaped}(?![\\p{L}\\p{N}_'])`, "u").test(line.text));
        // A case that declares the name again proves its own fact.
        const redeclared = caseLines.some(line =>
          new RegExp(`^\\s*(?:\\.\\s*)?(?:have|obtain|set|rcases)\\s+${escaped}(?![\\p{L}\\p{N}_'])`, "u").test(line.text));
        if (!named || redeclared) continue;
        // A variable the steps introduced, an obtained witness, is not a
        // parameter of the induction's statement.
        const introduced = [...free].find(variable => !boundNames.has(variable));
        if (introduced) {
          throw new SurfaceError(origin().number,
            `fact ${factName} mentions ${introduced}, which the steps before induction introduce, so the induction ` +
            `cases cannot keep it; prove it inside the cases`);
        }
        keptFacts.push({ name: factName, formula: local.formula });
        discharge.set(formulaCanonical(local.formula), local.proof);
      }
      // With no fact kept the steps' proof is not used.
      if (!keptFacts.length) return assume(goal);
      return instantiateAuxiliary([...outerBaseAssumptions, ...keptFacts.map(item => item.formula)], discharge);
    };
    const outerBaseAssumptions = [...binderAssumptions(outerBinders),
      ...parsedRequirements.filter(item => !dependentRequirements.includes(item)).map(item => item.formula)];
    const capture: SourceLine = { number: inductionLine.number, text: "__keep_facts", indent: inductionLine.indent };
    let handedOff = false;
    surfaceState.keptFactsHandoff = (current, locals) => { handedOff = true; return handoff(current, locals); };
    let prefix: TacticScriptResult | void;
    try {
      prefix = elaborateTacticTheorem(kernel, name, binders, requirements, parsedRequirements.map(item => item.name),
        goal, [...prefixSteps, capture], scope, seed, [], scopeEntries);
    } finally {
      surfaceState.keptFactsHandoff = undefined;
    }
    if (!handedOff) throw new SurfaceError(inductionLine.number, "the steps before induction must leave the goal open for it");
    prefixTrace = (prefix?.trace.steps ?? []).filter(step => step.command !== "__keep_facts");
    if (keptFacts.length) prefixProof = prefix?.proof;
  }
  const outerRequirements = [...parsedRequirements.filter(item => !dependentRequirements.includes(item)),
    ...keptFacts.map(item => ({ name: item.name, formula: item.formula }))];
  const outerAssumptions = [...binderAssumptions(outerBinders), ...outerRequirements.map(item => item.formula)];
  let generalizedGoal = generalizedAssumptions.reduceRight<Formula>((result, assumption) => imp(assumption, result), goal);
  for (const binder of [...generalizedBinders].reverse()) generalizedGoal = forall(binder.name, generalizedGoal);
  const motive = outerAssumptions.reduceRight<Formula>((result, assumption) => imp(assumption, result), generalizedGoal);
  const initial = tacticState(goal, [...binderAssumptions(binders), ...requirements], new Map());
  const suggestedCases = inductionCaseSuggestions(kernel, inductionDatatype, scope);
  const suggestedGoals = suggestedCases.map(item => inductionCaseState(
    kernel, { number: inductionLine.number, text: item, indent: inductionLine.indent }, generalizedGoal, motive,
    inductionVariable, outerAssumptions, inductionDatatype, inductionParameters, scope, outerRequirements));
  const inductionStep: TacticTraceStep = {
    line: inductionLine.number, columnStart: inductionLine.columnStart, columnEnd: inductionLine.columnEnd,
    command: inductionLine.text, before: initial, after: { goals: suggestedGoals },
  };
  let caseLines = block.filter(line => line.number > inductionLine.number && line.text.startsWith("|"));
  if (caseLines.length === 0 && inductionTail !== undefined) {
    const generated = suggestedCases.map(item => ({ ...inductionLine, text: `${item.replace(/\s*=>\s*$/u, "")} => ${inductionTail}` }));
    block = [...block, ...generated];
    caseLines = generated;
  }
  if (caseLines.length === 0) {
    throw new SurfaceError(inductionLine.number,
      `induction on ${shortName(inductionDatatype.predicate)} has ${suggestedCases.length} constructor cases: ${suggestedCases.map(item => `\`${item}\``).join(", ")}`,
      { initial, steps: [inductionStep] });
  }
  let caseBlocks: readonly { header: SourceLine; body: readonly SourceLine[]; parsed: ParsedInductionBranch }[];
  try { caseBlocks = caseLines.map((line, index) => {
    const start = block.indexOf(line);
    const next = index + 1 < caseLines.length ? block.indexOf(caseLines[index + 1]!) : block.length;
    const body = block.slice(start + 1, next);
    if (body.some(item => !item.narrative && item.indent <= line.indent)) {
      const malformed = body.find(item => !item.narrative && item.indent <= line.indent)!;
      throw new SurfaceError(malformed.number, "induction case tactics must be indented beneath the case header");
    }
    const parsed = parseInductionBranch(kernel, line, inductionDatatype, scope);
    if (parsed.inline && body.length > 0) throw new SurfaceError(body[0]!.number, "an inline induction case cannot also have an indented tactic body");
    if (!parsed.inline && body.every(item => item.narrative)) throw new SurfaceError(line.number, "induction case needs an inline tactic or an indented tactic body");
    return { header: line, body, parsed };
  }); } catch (error) {
    const failure = error instanceof SurfaceError ? error : new SurfaceError(inductionLine.number, String(error));
    failure.partialTrace = { initial, steps: [inductionStep], ...(narrative.length ? { narrative } : {}) };
    if (failure.code === "constructor-case") {
      failure.message = `line ${failure.line}: expected a ${shortName(inductionDatatype.predicate)} constructor case: ${suggestedCases.map(item => `\`${item}\``).join(" or ")}`;
    }
    throw failure;
  }
  const branchGoals = caseLines.map(line => inductionCaseState(
    kernel, line, generalizedGoal, motive, inductionVariable, outerAssumptions, inductionDatatype, inductionParameters, scope, outerRequirements));
  const traceSteps: TacticTraceStep[] = [...prefixTrace, {
    ...inductionStep, after: { goals: branchGoals },
  }];
  const cases: Extract<Proof, { rule: "induction" }>["cases"] = [];
  for (let index = 0; index < caseBlocks.length; index += 1) {
    const caseBlock = caseBlocks[index]!;
    const line = caseBlock.header;
    const before = { goals: branchGoals.slice(index) };
    const arrow = /=>|⇒/.exec(line.text)!;
    const headerEnd = arrow.index + arrow[0].length;
    const headerStep: TacticTraceStep = {
      line: line.number, columnStart: line.columnStart, columnEnd: (line.columnStart ?? 1) + headerEnd,
      command: line.text.slice(0, headerEnd), before,
      after: { goals: [branchGoals[index]!, ...branchGoals.slice(index + 1)] },
    };
    const scriptLines = caseBlock.parsed.inline
      ? splitTacticLine({
          number: line.number, text: caseBlock.parsed.inline, indent: line.indent,
          columnStart: (line.columnStart ?? 1) + headerEnd + Math.max(0, line.text.slice(headerEnd).search(/\S/)),
        })
      : joinTacticContinuations(caseBlock.body.filter(item => !item.narrative)).flatMap(splitTacticLine);
    try {
      const elaborated = elaborateCase(kernel, line, scriptLines, generalizedGoal, motive, inductionVariable, outerAssumptions,
        outerRequirements,
        outerBinders, inductionDatatype, inductionParameters, scope);
      cases.push(elaborated.case);
      traceSteps.push(headerStep);
      for (const step of elaborated.trace.steps) traceSteps.push({
        ...step,
        before: { goals: [...step.before.goals, ...branchGoals.slice(index + 1)] },
        after: { goals: [...step.after.goals, ...branchGoals.slice(index + 1)] },
      });
    } catch (error) {
      const failure = error instanceof SurfaceError
        ? error
        : new SurfaceError(line.number, error instanceof Error ? error.message : String(error));
      // A failed compact branch is still a source-level tactic step. Keep the
      // branch focused so editors can display the residual goal instead of a
      // serialized internal term.
      if (!failure.partialTrace) traceSteps.push({
        line: line.number, columnStart: line.columnStart, columnEnd: line.columnEnd,
        command: line.text, before, after: before,
      });
      else if (caseBlock.parsed.inline) {
        traceSteps.push(headerStep);
        for (const step of failure.partialTrace.steps) traceSteps.push({
          ...step,
          before: { goals: [...step.before.goals, ...branchGoals.slice(index + 1)] },
          after: { goals: [...step.after.goals, ...branchGoals.slice(index + 1)] },
        });
      } else {
        traceSteps.push({ line: line.number, command: line.text, before,
          after: { goals: [failure.partialTrace.initial.goals[0]!, ...branchGoals.slice(index + 1)] } });
        for (const step of failure.partialTrace.steps) traceSteps.push({
          ...step,
          before: { goals: [...step.before.goals, ...branchGoals.slice(index + 1)] },
          after: { goals: [...step.after.goals, ...branchGoals.slice(index + 1)] },
        });
      }
      failure.partialTrace ??= { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) };
      if (failure.partialTrace.initial !== initial) failure.partialTrace = { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) };
      throw failure;
    }
  }
  const inductive = induction(inductionDatatype.name, inductionVariable, motive, cases, inductionParameters);
  let canonicalProof: Proof = inductive;
  for (const binder of [...outerBinders].reverse()) {
    canonicalProof = forallIntro(binder.name, canonicalProof);
  }
  let canonicalStatement = forall(inductionVariable,
    imp(pred(inductionDatatype.predicate, ...inductionParameters, v(inductionVariable)), motive));
  for (const binder of [...outerBinders].reverse()) canonicalStatement = forall(binder.name, canonicalStatement);
  const targetAssumptions = [...binderAssumptions(binders), ...requirements];
  let statement = targetAssumptions.reduceRight<Formula>((result, assumption) => imp(assumption, result), goal);
  for (const binder of [...binders].reverse()) statement = forall(binder.name, statement);
  if (formulaEquals(canonicalStatement, statement)) {
    try {
      kernel.addTheorem(name, canonicalStatement, canonicalProof);
      kernel.setTheoremTacticTrace(name, { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) });
    } catch (error) {
      if (error instanceof KernelError) throw new SurfaceError(header.number, error.message);
      throw error;
    }
    if (declarationKind === "instance") registerInstanceDeclaration(kernel, name, scope);
    return name;
  }
  // The public statement keeps the declared parameter and requirement order,
  // so `at` lists and positional `with` premises follow the header. The
  // induction proof quantifies its variable innermost, so whenever that order
  // differs (an induction variable that is not the last parameter, or a
  // generalized induction) the proof is admitted as a checked auxiliary and
  // the public theorem instantiates it in the declared order.
  try {
    kernel.addTheorem(auxiliaryName, canonicalStatement, canonicalProof);
  } catch (error) {
    if (error instanceof KernelError) throw new SurfaceError(header.number, error.message);
    throw error;
  }
  // With kept facts, the steps before the induction already end in the
  // auxiliary theorem's instance, their facts discharging its premises.
  const bodyProof = prefixProof ?? instantiateAuxiliary(outerAssumptions, new Map());
  let proof = targetAssumptions.reduceRight<Proof>((result, assumption) => impIntro(assumption, result), bodyProof);
  for (const binder of [...binders].reverse()) proof = forallIntro(binder.name, proof);
  try {
    kernel.addTheorem(name, statement, proof);
    kernel.setTheoremTacticTrace(name, { initial, steps: traceSteps, ...(narrative.length ? { narrative } : {}), ...(scopeEntries.length ? { scope: scopeEntries } : {}) });
  } catch (error) {
    if (error instanceof KernelError) throw new SurfaceError(header.number, error.message);
    throw error;
  }
  if (declarationKind === "instance") registerInstanceDeclaration(kernel, name, scope);
  return name;
}

export function registerInstanceDeclaration(kernel: Kernel, name: string, scope: SurfaceScope): void {
  surfaceEnvironments.get(kernel)!.instances.push({ name, ...(scope.moduleName ? { module: scope.moduleName } : {}) });
}

export function validateInstanceDeclaration(
  kernel: Kernel, goal: Formula, requirements: readonly Formula[], binders: readonly Binder[], line: number,
  visibility: ScopeVisibility | undefined,
): void {
  if (requirements.some(requirement => !instancePremiseShape(requirement))) {
    throw new SurfaceError(line, "instance premises must be predicates or conjunctions of predicates");
  }
  if (goal.tag !== "pred" || goal.args.length === 0) {
    throw new SurfaceError(line, "instance conclusion must be a predicate application");
  }
  // Every theorem variable must be fixed by the requested instance head, or
  // by a premise of a hypothesis shape or guard that synthesis matches
  // against a local fact, which keeps synthesis first-order, indexed, and
  // immune to open-ended metavariable enumeration.
  const headVariables = freeFormulaVariables(goal);
  const bound = new Set(headVariables);
  const atoms: Formula[] = [];
  const flatten = (formula: Formula): void => {
    if (formula.tag === "and") { flatten(formula.left); flatten(formula.right); } else atoms.push(formula);
  };
  [...binderAssumptions(binders), ...requirements].forEach(flatten);
  for (const atom of atoms) {
    if (atom.tag === "pred" && isBindingPredicate(kernel, atom.pred, visibility)) freeFormulaVariables(atom).forEach(name => bound.add(name));
  }
  const unsafe = binders.map(item => item.name).filter(name => !bound.has(name));
  if (unsafe.length) {
    throw new SurfaceError(line,
      `instance variables must occur in its conclusion or in a hypothesis-shaped premise; unconstrained: ${unsafe.join(", ")}` +
      " (synthesis matches the conclusion against a goal and the premises against facts in scope, which is what fixes every variable)");
  }
}

export function instancePremiseShape(formula: Formula): boolean {
  if (formula.tag === "pred" && formula.args.length > 0) return true;
  return formula.tag === "and" && instancePremiseShape(formula.left) && instancePremiseShape(formula.right);
}

export function splitInlineProof(source: string): { readonly formula: string; readonly tactic: string; readonly tacticOffset: number } | undefined {
  let depth = 0;
  for (let index = 0; index <= source.length - 4; index += 1) {
    const character = source[index];
    if (character === "(" || character === "[" || character === "{") depth += 1;
    else if (character === ")" || character === "]" || character === "}") depth = Math.max(0, depth - 1);
    if (depth === 0 && source.slice(index, index + 4) === " by ") {
      const formula = source.slice(0, index).trimEnd();
      const tactic = source.slice(index + 4).trim();
      if (!formula || !tactic) return undefined;
      return { formula, tactic, tacticOffset: index + 4 + source.slice(index + 4).search(/\S/) };
    }
  }
  return undefined;
}

export function elaborateDirectTheorem(
  kernel: Kernel,
  name: string,
  binders: readonly Binder[],
  requirements: readonly Formula[],
  goal: Formula,
  line: SourceLine,
  scope: SurfaceScope,
): void {
  const settleMatch = /^settle(?:\s+with\s+(.+))?$/.exec(line.text);
  const witnessMatch = /^witness\s+(.+?)\s*(?:=>|⇒)\s*settle(?:\s+with\s+(.+))?$/.exec(line.text);
  if (!settleMatch && !witnessMatch) throw new SurfaceError(line.number, "malformed direct proof");
  const assumptions = [...binderAssumptions(binders), ...requirements];
  const initial = tacticState(goal, assumptions, new Map());
  const ruleText = settleMatch?.[1] ?? witnessMatch?.[2];
  const names = ruleText ? splitTopLevel(ruleText, ",").map(item => item.trim()) : [];
  try {
    const rules = names.length ? resolveRules(kernel, names, line.number, scope) : defaultSettleRules(kernel, line.number, scope);
    const ground = defaultGroundRules(kernel, line.number, scope);
    let proof: Proof;
    if (witnessMatch) {
      if (goal.tag !== "exists") throw new SurfaceError(line.number, "witness proof requires an existential goal");
      const witness = parseTerm(witnessMatch[1]!, kernel, new Set(binders.map(item => item.name)), line.number, scope);
      const instance = substituteFormula(goal.body, goal.variable, witness);
      proof = existsIntro(goal.variable, goal.body, witness,
        settle(kernel, instance, { using: rules, assumptions, ground, visibility: scopeVisibility(kernel, scope) }));
    } else {
      proof = settle(kernel, goal, { using: rules, assumptions, ground, visibility: scopeVisibility(kernel, scope) });
    }
    proof = assumptions.reduceRight<Proof>((result, assumption) => impIntro(assumption, result), proof);
    for (const binder of [...binders].reverse()) proof = forallIntro(binder.name, proof);
    let statement = assumptions.reduceRight<Formula>((result, assumption) => imp(assumption, result), goal);
    for (const binder of [...binders].reverse()) statement = forall(binder.name, statement);
    kernel.addTheorem(name, statement, proof);
    kernel.setTheoremTacticTrace(name, {
      initial,
      steps: [{ line: line.number, command: line.text, before: initial, after: { goals: [] } }],
    });
  } catch (error) {
    const failure = error instanceof SurfaceError
      ? error
      : new SurfaceError(line.number, error instanceof Error ? error.message : String(error));
    failure.partialTrace ??= {
      initial,
      steps: [{ line: line.number, command: line.text, before: initial, after: initial }],
    };
    throw failure;
  }
}

export interface LocalProof {
  readonly proof: Proof;
  readonly formula: Formula;
}

export interface ParsedRequirement {
  readonly name?: string;
  readonly formula: Formula;
}

export type DestructurePattern =
  | { readonly tag: "bind"; readonly name: string }
  | { readonly tag: "substitute" }
  | { readonly tag: "tuple"; readonly items: readonly DestructurePattern[] }
  | { readonly tag: "alternatives"; readonly items: readonly DestructurePattern[] };

/** A disjunction an alternatives component has bound, split once the rest of the pattern is taken apart. */
export interface DestructureSplit { readonly name: string; readonly patterns: readonly DestructurePattern[] }

/** The proof state a pattern leaves, with the disjunctions still to split. */
export interface DestructuredState {
  goal: Formula;
  assumptions: Formula[];
  locals: Map<string, LocalProof>;
  wrap: (proof: Proof) => Proof;
  splits: DestructureSplit[];
}

/** Parse the recursive pattern language shared by `obtain` and `rcases`. */
export function parseDestructurePattern(text: string, line: number): DestructurePattern {
  const source = text.trim();
  const delimited = (source.startsWith("⟨") && source.endsWith("⟩")) ||
    (source.startsWith("(") && source.endsWith(")"));
  if (delimited) {
    const items = splitPatternItems(source.slice(1, -1));
    if (items.length < 2) throw new SurfaceError(line, "a destructuring pattern needs at least two entries");
    return { tag: "tuple", items: items.map(item => parseDestructurePattern(item, line)) };
  }
  // Alternatives inside a component, `⟨_, same | path⟩`, split the
  // disjunction that component binds.
  const alternatives = splitPatternItems(source, "|");
  if (alternatives.length >= 2) {
    if (alternatives.some(item => !item)) throw new SurfaceError(line, `malformed destructuring pattern ${source}`);
    return { tag: "alternatives", items: alternatives.map(item => parseDestructurePattern(item, line)) };
  }
  if (source === "rfl") return { tag: "substitute" };
  if (source !== "_" && !SIMPLE_IDENTIFIER.test(source)) {
    throw new SurfaceError(line, `malformed destructuring pattern ${source}`);
  }
  return { tag: "bind", name: source };
}

export function splitPatternItems(text: string, separator = ","): string[] {
  const result: string[] = [];
  let depth = 0;
  let start = 0;
  for (let index = 0; index < text.length; index += 1) {
    const character = text[index];
    if (character === "(" || character === "{" || character === "[" || character === "⟨") depth += 1;
    else if (character === ")" || character === "}" || character === "]" || character === "⟩") depth -= 1;
    else if (character === separator && depth === 0) {
      result.push(text.slice(start, index).trim());
      start = index + 1;
    }
    if (depth < 0) return [text];
  }
  result.push(text.slice(start).trim());
  return result;
}

export function parseRequirement(
  line: SourceLine,
  kernel: Kernel,
  variables: ReadonlySet<string>,
  scope: SurfaceScope,
): ParsedRequirement {
  const clause = requiresClause(line.text);
  if (!clause) throw new SurfaceError(line.number, "malformed requirement");
  return {
    name: clause.name,
    formula: line.parsedFormula ?? parseFormula(clause.formula, kernel, variables, line.number, scope),
  };
}

export interface TacticGoal {
  // Lexical term scope travels with the goal, never with a sibling proof.
  readonly variables: Set<string>;
  readonly goal: Formula;
  readonly assumptions: readonly Formula[];
  readonly locals: Map<string, LocalProof>;
  readonly close: (proof: Proof) => void;
}

export interface TacticScriptSeed {
  readonly assumptions: readonly Formula[];
  readonly locals: ReadonlyMap<string, LocalProof>;
  readonly variables: ReadonlySet<string>;
}

export interface TacticScriptResult {
  readonly proof: Proof;
  readonly trace: TacticTrace;
}

export function admitSorry(kernel: Kernel, theoremName: string, line: number, current: TacticGoal): Proof {
  let statement = current.assumptions.reduceRight<Formula>((result, assumption) => imp(assumption, result), current.goal);
  const variables = [...freeFormulaVariables(statement)].sort();
  for (const variable of [...variables].reverse()) statement = forall(variable, statement);

  const records = surfaceSorries.get(kernel) ?? [];
  let ordinal = records.filter(item => item.theorem === theoremName).length + 1;
  let axiomName = `sorry.${theoremName}.${line}.${ordinal}`;
  while (kernel.axioms.has(axiomName) || kernel.theorems.has(axiomName)) {
    ordinal += 1;
    axiomName = `sorry.${theoremName}.${line}.${ordinal}`;
  }
  kernel.addAxiom(axiomName, statement);

  let proof: Proof = axiom(axiomName);
  if (variables.length) proof = at(proof, ...variables.map(v));
  for (const assumption of current.assumptions) proof = impElim(proof, assume(assumption));
  records.push({ theorem: theoremName, axiom: axiomName, line, goal: current.goal });
  surfaceSorries.set(kernel, records);
  return proof;
}

export interface ParsedInductionBranch {
  readonly constructor: ConstructorSpec;
  readonly fields: readonly string[];
  readonly hypotheses: readonly string[];
  readonly inline?: string;
  /** The case was written `| k + 1 =>`: its goal is presented with k + 1 in place of succ(k). */
  readonly successorSugar?: boolean;
}

export function shortName(name: string): string { return name.split(".").at(-1)!; }

export function inductionCaseSuggestions(kernel: Kernel, datatype: DatatypeRecord, scope: SurfaceScope): readonly string[] {
  const surface = surfaceEnvironments.get(kernel)?.datatypes.get(datatype.predicate);
  return datatype.constructors.map((constructor, constructorIndex) => {
    const recorded = surface?.constructors.find(item => item.name === constructor.name);
    const predicateName = shortName(datatype.predicate);
    const parts = constructor.name.split(".");
    const shortConstructorName = parts.length > 1 && parts.at(-2) === predicateName
      ? `${predicateName}.${parts.at(-1)}` : shortName(constructor.name);
    // Suggested branches are parsed to build the initial goal trace. Imported
    // constructors under nested namespaces may not resolve by their short name.
    const constructorName = resolveOptional(shortConstructorName, scope, candidate =>
      [...kernel.datatypes.values()].some(data => data.constructors.some(item => item.name === candidate))) === constructor.name
      ? shortConstructorName : constructor.name;
    const fields = Array.from({ length: constructor.arity }, (_, fieldIndex) =>
      recorded?.fields[fieldIndex]?.name ?? (constructor.recursiveFields.includes(fieldIndex)
        ? (constructor.recursiveFields.length === 1 ? "tail" : `part${fieldIndex + 1}`)
        : `x${fieldIndex + 1}`));
    const hypotheses = constructor.recursiveFields.map((fieldIndex, recursiveIndex) => {
      const field = fields[fieldIndex]!;
      return constructor.recursiveFields.length === 1 ? "ih"
        : `ih${field[0]!.toUpperCase()}${field.slice(1) || recursiveIndex + 1}`;
    });
    const pattern = `${constructorName}${fields.length ? `(${fields.join(", ")})` : ""}`;
    return `| ${pattern}${hypotheses.length ? ` using ${hypotheses.join(", ")}` : ""} =>`;
  });
}

/** Newlines are preferred, but semicolons permit compact sequential scripts. */
// intros x ⟨hx, kx⟩ takes the second hypothesis apart as it introduces it,
// as Lean's rintro does: a fresh name, then obtain on it.
export function expandIntroPatterns(text: string): string {
  const match = /^(\s*(?:\.\s*)?)(intros?)\s+(.*⟨.*)$/u.exec(text);
  if (!match) return text;
  // The intro itself ends at the first `;` outside brackets.
  let cut = match[3]!.length;
  for (let index = 0, level = 0; index < match[3]!.length; index += 1) {
    const character = match[3]![index]!;
    if ("⟨([{".includes(character)) level += 1;
    if ("⟩)]}".includes(character)) level -= 1;
    if (character === ";" && level === 0) { cut = index; break; }
  }
  const rest = match[3]!.slice(cut);
  const tokens: string[] = [];
  let depth = 0, current = "";
  for (const character of match[3]!.slice(0, cut)) {
    if (character === "⟨" || character === "(") depth += 1;
    if (character === "⟩" || character === ")") depth -= 1;
    if (/\s/u.test(character) && depth === 0) { if (current) tokens.push(current); current = ""; continue; }
    current += character;
  }
  if (current) tokens.push(current);
  if (depth !== 0 || !tokens.some(token => token.startsWith("⟨"))) return text;
  const opened: string[] = [];
  const names = tokens.map(token => {
    if (!token.startsWith("⟨")) return token;
    surfaceState.introPatternNames += 1;
    const name = `intro_pattern${surfaceState.introPatternNames}`;
    opened.push(`rcases ${name} with ${token}`);
    return name;
  });
  return `${match[1]}${names.length > 1 ? "intros" : match[2]} ${names.join(" ")}; ${opened.join("; ")}${rest}`;
}

// simp [rules] at h₁ h₂ ⊢ simplifies each named fact and, for ⊢, the goal,
// as Lean's does: one simp step per target, the goal last.
export function expandSimpTargets(text: string): string {
  const match = /^(\s*(?:\.\s*)?)(simp(?:\s*\[[^\]]*\])?)\s+at\s+([^;]+?)\s*$/u.exec(text);
  if (!match) return text;
  const targets = match[3]!.split(/\s+/u).filter(Boolean);
  if (targets.length < 2 || !targets.every(target => target === "⊢" || /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u.test(target))) return text;
  const facts = targets.filter(target => target !== "⊢");
  const steps = facts.map(target => `${match[2]} at ${target}`);
  if (targets.includes("⊢")) steps.push(match[2]!);
  return `${match[1]}${steps.join("; ")}`;
}

export function splitTacticLine(original: SourceLine): readonly SourceLine[] {
  const line = { ...original, text: expandSimpTargets(expandIntroPatterns(original.text)) };
  const pieces: { text: string; start: number; end: number; indent: number; bullet: boolean }[] = [];
  let start = 0;
  let depth = 0;
  // A `by` owns the rest of the line: `_ = t := by rw h; ring` and
  // `have h : P by rw h; ring` run both tactics on the nested goal, so a
  // `;` after the `by` is split by the nested script, not here.
  let owned = false;
  for (let index = 0; index <= line.text.length; index += 1) {
    const character = line.text[index];
    if (character === "(" || character === "[" || character === "{") depth += 1;
    else if (character === ")" || character === "]" || character === "}") depth = Math.max(0, depth - 1);
    if (depth === 0 && !owned && tacticByAt(line.text, index)) owned = true;
    // The ; of the combinator t <;> u is no separator.
    const combinator = character === ";" && line.text[index - 1] === "<" && line.text[index + 1] === ">";
    if (index === line.text.length || (character === ";" && depth === 0 && !owned && !combinator)) {
      const raw = line.text.slice(start, index);
      const leading = raw.match(/^\s*/)![0].length;
      const trailing = raw.match(/\s*$/)![0].length;
      const trimmed = raw.trim();
      const bulletWidth = /^\.\s*/.exec(trimmed)?.[0].length ?? 0;
      const text = trimmed.slice(bulletWidth);
      // A case header of an induction over a finite set, `| empty =>` or
      // `| insert using ih =>`, opens a branch as a bullet does; a tactic
      // written after the arrow is the first step of that branch.
      const caseHeader = FINITE_INDUCTION_CASE_HEADER.exec(trimmed);
      if (caseHeader) {
        pieces.push({ text: caseHeader[1]!, start: start + leading, end: start + leading + caseHeader[1]!.length,
          indent: line.indent + 2, bullet: true });
        if (caseHeader[2]) pieces.push({ text: caseHeader[2], start: index - trailing - caseHeader[2].length,
          end: index - trailing, indent: line.indent + 2, bullet: false });
        start = index + 1;
        continue;
      }
      // The command following a bullet begins inside that branch. Preserve
      // its effective indentation for nested `have` and `calc` bodies.
      // The pieces after the first continue at its column: `. left; arith`
      // keeps `arith` in the bullet's branch, and `. rcases h with a | b;
      // . cc; . cc` nests both `. cc` beneath the first bullet, as their
      // own lines would be indented.
      if (text) pieces.push({ text, start: start + leading, end: index - trailing,
        indent: (pieces.length ? pieces[0]!.indent : line.indent) + bulletWidth,
        bullet: bulletWidth > 0 });
      start = index + 1;
    }
  }
  return pieces.flatMap(piece => {
    const base = {
      number: line.number, indent: piece.indent, ...(piece.bullet ? { bullet: true as const } : {}),
      columnStart: (line.columnStart ?? 1) + piece.start,
      columnEnd: (line.columnStart ?? 1) + piece.end,
    };
    // `simp [rules] at a, b` and `unfold name at a, b` are the sequence of
    // single steps, one per fact.
    const factList = factTargets(piece.text);
    if (factList) {
      return splitTopLevel(factList[2]!, ",").map((name, index) => ({
        ...base, ...(index > 0 ? { bullet: undefined } : {}), text: `${factList[1]}${name.trim()}`,
      }));
    }
    // rw [a, b, ← c] (at h) is the sequence of single rewrites.
    const list = rewriteList(piece.text);
    const rules = list ? splitTopLevel(list[3]!, ",").map(item => item.trim()).filter(Boolean) : [];
    if (list && rules.length > 1) {
      // Only the first rewrite of the list begins the bullet; the rest
      // continue its branch. Each rewrite is located at its own rule, so a
      // failure in the list points at the rule that failed.
      const listStart = piece.text.indexOf("[") + 1;
      let searchFrom = listStart;
      return rules.map((rule, index) => {
        const ruleStart = piece.text.indexOf(rule, searchFrom);
        searchFrom = ruleStart + rule.length;
        return {
          ...base, ...(index > 0 ? { bullet: undefined } : {}),
          columnStart: base.columnStart + (index === 0 ? 0 : ruleStart),
          columnEnd: index === rules.length - 1 ? base.columnEnd : base.columnStart + ruleStart + rule.length,
          text: `${index === rules.length - 1 ? list[1] : "rw"} ${list[2] ?? ""}${rule}${list[4] ?? ""}`,
        };
      });
    }
    return [{ ...base, text: piece.text }];
  });
}

/** Names separated by commas at the top level, when there are at least `minimum` and each is an identifier. */
function identifierList(text: string, minimum: number): string[] | undefined {
  const names = splitTopLevel(text, ",").map(item => item.trim());
  return names.length >= minimum && names.every(isIdentifier) ? names : undefined;
}

/**
 * `simp [rules] at a, b` or `unfold name at a, b`, several facts: the step
 * up to and including its `at`, and the fact list after it, in the layout
 * of the pattern this replaces.
 */
function factTargets(text: string): [string, string, string] | undefined {
  let rest: string | undefined;
  const simp = afterHead(text, "simp");
  if (simp !== undefined) {
    rest = simp;
    // A configuration, simp (steps := 4) …, comes first.
    if (rest.startsWith("(") && /\s/u.test(text[4] ?? "")) {
      const end = closingBracket(rest, 0);
      if (end < 0 || rest.slice(1, end).includes(")")) return undefined;
      rest = rest.slice(end + 1).trim();
    }
    rest = simpRules(rest)?.rest;
  } else {
    const step = tacticStep(text);
    if (step.head !== "unfold") return undefined;
    const name = /^\S+/u.exec(step.rest)?.[0];
    rest = name ? step.rest.slice(name.length).trim() : undefined;
  }
  if (!rest || !/^at\s/u.test(rest)) return undefined;
  const targets = rest.slice(2).trim();
  if (!identifierList(targets, 2)) return undefined;
  return [text, text.slice(0, text.length - targets.length), targets];
}

/**
 * `rw [a, b, ← c] at h`: the head word, `under ` when written, the rules,
 * and the ` at …` clause, in the layout of the pattern this replaces.
 */
function rewriteList(text: string): [string, string, string | undefined, string, string | undefined] | undefined {
  const step = tacticStep(text);
  if (!["rewrite", "rw", "rwa"].includes(step.head)) return undefined;
  let rest = step.rest;
  const under = /^under\s/u.test(rest) ? "under " : undefined;
  if (under) rest = rest.slice(5).trim();
  if (!rest.startsWith("[")) return undefined;
  const end = closingBracket(rest, 0);
  if (end < 0) return undefined;
  const after = rest.slice(end + 1).trim();
  if (after && !(/^at\s/u.test(after) && identifierList(after.slice(2).trim(), 1))) return undefined;
  return [text, step.head, under, rest.slice(1, end), after ? ` ${after}` : undefined];
}

/** Whether the word `by` that introduces a tactic begins at `index`: the
 * `by` of `have h : P by …` or `:= by …`, not the `by` of `ordered by` or
 * `certified by` in a well-founded induction. */
export function tacticByAt(text: string, index: number): boolean {
  if (text.slice(index, index + 2) !== "by") return false;
  if (index > 0 && !/\s/u.test(text[index - 1]!)) return false;
  if (index + 2 < text.length && !/\s/u.test(text[index + 2]!)) return false;
  const before = text.slice(0, index).trimEnd();
  return !/(?:^|\s)(?:ordered|certified)$/u.test(before);
}

/** Join a physical continuation only while the tactic grammar is incomplete,
 * which preserves the usual one-line boundary and gives continuations a stable,
 * parser-independent shape: open delimiters, a trailing comma/operator, or a
 * command ending where an argument is required. Continuations are indented;
 * an aligned line is accepted only to close an open delimiter.
 */
export function joinTacticContinuations(lines: readonly SourceLine[]): readonly SourceLine[] {
  const result: SourceLine[] = [];
  for (const line of lines) {
    const previous = result.at(-1);
    if (previous) {
      const balance = delimiterBalance(previous.text);
      const indented = line.indent > previous.indent;
      const indentedContinuation = indented && tacticLineNeedsContinuation(previous.text);
      // A more-indented line that begins with a clause keyword or a binary
      // operator continues the step above it, as does any more-indented
      // line after a step that never opens a block of its own.
      const leadingClause = indented && /^(?:with|at|using)\b/u.test(line.text);
      // `by …` after a `have h : P` whose proposition wrapped onto the line
      // above supplies the proof of that proposition; `by` is never a step.
      const leadingBy = indented && /^by\b/u.test(line.text) && /^have\s/u.test(previous.text) &&
        findTopLevel(previous.text, ":=") < 0 && findTopLevelWord(previous.text, "by") < 0;
      const leadingOperator = indented && CONTINUATION_OPERATOR_START.test(line.text);
      const openStep = indented && !line.bullet && !line.text.startsWith("|") && !/^\.\s/u.test(line.text) &&
        !STEP_KEYWORD_START.test(line.text) && BLOCKLESS_STEP.test(previous.text) && !tacticLineOpensBlock(previous.text);
      if (balance > 0 || indentedContinuation || leadingClause || leadingBy || leadingOperator || openStep) {
        result[result.length - 1] = { ...previous, text: `${previous.text} ${line.text}` };
        continue;
      }
    }
    result.push(line);
  }
  return result;
}

/** The binary operators a proposition or term may break before or after. */
export const CONTINUATION_OPERATORS =
  "→|->|↔|<->|∧|∨|=|≠|\\+|-|\\*|/|∘|∈|∉|⊆|⊂|⊇|⊃|∪|∩|∖|×|≤|≥|<|>|∣|⊑|⊓|⊔|↦|⟶|⇒|⧸|≃|≅|⊕|⊗|·ₐ|\\^";
/**
 * A line may begin with an operator, or with a symbolic literal that extends
 * one, such as the `→+*` and `≃ₐ` of mixfix notations: the operator followed
 * by symbols, punctuation, or modifier letters, then a space.
 */
export const CONTINUATION_OPERATOR_START = new RegExp(`^(?:${CONTINUATION_OPERATORS})[\\p{S}\\p{P}\\p{Lm}\\p{M}]*\\s`, "u");
/** Steps whose argument may run on, since nothing indented beneath them is a block of theirs. */
export const BLOCKLESS_STEP = /^(?:exact|apply|witness|use|refine|specialize|obtain|rewrite|rw|rwa|unfold|intro|intros|symm|settle|change)\b/u;
/** A line that begins a step of its own, never a continuation. */
export const STEP_KEYWORD_START = new RegExp("^(?:" + [
  "exact", "apply", "witness", "use", "refine", "show", "specialize", "obtain", "rewrite", "rw", "rwa", "unfold", "intro",
  "intros", "symm", "settle", "have", "calc", "simp", "simpa", "ring", "ring_nf", "field", "linarith", "nlinarith", "omega", "arith", "tauto", "cc",
  "congruence", "left", "right", "constructor", "split", "assumption", "contradiction", "exfalso", "by_contra", "by_cases",
  "reflexivity", "rfl", "compute", "decide", "sorry", "cases", "rcases", "clear", "rename", "revert", "set", "induction", "ext",
  "linear_combination", "wu", "change", "try", "all_goals", "positivity", "typecheck", "synthesize", "exact\\?", "apply\\?", "rw\\?",
].join("|") + ")(?:\\s|$)", "u");

/** `have h : P` and `have h : P by` own the indented block beneath them. */
export function tacticLineOpensBlock(text: string): boolean {
  return /\bby\s*$/u.test(text) || (/^have\s/u.test(text) && findTopLevel(text, ":=") < 0 && findTopLevelWord(text, "by") < 0);
}

export function tacticLineNeedsContinuation(text: string): boolean {
  // A case header of an induction over a finite set opens a branch.
  if (text.startsWith("|")) return false;
  // The premise wildcard completes an application; it is not multiplication.
  // In a bullet branch the next tactic is indented relative to `. have ...`.
  if (/(?:\bwith|,)\s*\*\s*$/u.test(text)) return false;
  // `have h :` with nothing after the colon takes its proposition from the
  // next, more indented line; `by_cases h :` reads its proposition the
  // same way, so a long case split need not be wrapped in parentheses.
  if (/^have\s+[\p{L}_][\p{L}\p{M}\p{N}_']*\s*:$/u.test(text)) return true;
  if (/^by_cases\s+[\p{L}_][\p{L}\p{M}\p{N}_']*\s*:$/u.test(text)) return true;
  // A guard's typing colon at the end of the line, `have h : f :`, takes
  // the guard's type from the next line.
  if (/^(?:have|by_cases|show)\s.*:$/u.test(text)) return true;
  return /[,]\s*$/.test(text) ||
    new RegExp(`(?:\\bat|\\bwith|\\busing|:=|=>|${CONTINUATION_OPERATORS}|\\band|\\bor)\\s*$`, "u").test(text) ||
    /^(?:exact|apply|rewrite|rw|unfold|have|specialize|obtain|cases|rcases|clear|rename|revert|witness|use)\s*$/.test(text);
}

export function delimiterBalance(text: string): number {
  let balance = 0;
  for (const character of text) {
    if (character === "(" || character === "[" || character === "{" || character === "⟨") balance += 1;
    else if (character === ")" || character === "]" || character === "}" || character === "⟩") balance -= 1;
  }
  return balance;
}

export function parseInductionBranch(
  kernel: Kernel, line: SourceLine, datatype: DatatypeRecord, scope: SurfaceScope,
): ParsedInductionBranch {
  const match = /^\|\s*(.+?)(?:\s+using\s+(.+?))?\s*(?:=>|⇒)(?:\s*(.*))?$/.exec(line.text);
  if (!match) {
    const error = new SurfaceError(line.number, "expected a constructor case such as `| C(x) =>` or `| C(x) => simp`");
    error.code = "constructor-case";
    throw error;
  }
  // `| k + 1 =>` is the successor case written as arithmetic; the case is
  // the constructor's, and its goal is presented with k + 1.
  const successorSugar = /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*\+\s*1$/u.exec(match[1]!);
  const successor = successorSugar ? datatype.constructors.find(item => item.name.split(".").at(-1) === "succ" && item.recursiveFields.length === 1) : undefined;
  if (successorSugar && !successor) throw new SurfaceError(line.number, `${datatype.predicate} has no successor constructor for the case ${match[1]}`);
  const pattern = successor ? { tag: "ctor" as const, name: successor.name, args: [{ tag: "bind" as const, name: successorSugar![1]! }] } : parsePattern(match[1]!, kernel, scope, line.number);
  if (pattern.tag !== "ctor") throw new SurfaceError(line.number, "an induction case must start with a constructor");
  const constructor = datatype.constructors.find(item => item.name === pattern.name);
  if (!constructor) throw new SurfaceError(line.number, `${pattern.name} is not a constructor of ${datatype.predicate}`);
  if (pattern.args.some(item => item.tag !== "bind")) throw new SurfaceError(line.number, "induction constructor fields must be distinct variables");
  const fields = pattern.args.map(item => (item as Extract<Pattern, { tag: "bind" }>).name);
  if (new Set(fields).size !== fields.length) throw new SurfaceError(line.number, "induction constructor fields must be distinct variables");
  // A case that names no hypotheses leaves them unnamed, as Lean's does: a
  // proof that does not recur, sorted(ins(x, y :: rest)) by cases, need not
  // name what it does not use.
  const hypotheses = match[2]?.trim() ? splitTopLevel(match[2]!, ",").map(item => item.trim())
    : constructor.recursiveFields.map((_, index) => `__unnamed_ih${index}`);
  if (hypotheses.length !== constructor.recursiveFields.length || hypotheses.some(item => !SIMPLE_IDENTIFIER.test(item))) {
    throw new SurfaceError(line.number,
      `case ${pattern.name} needs ${constructor.recursiveFields.length} induction ${constructor.recursiveFields.length === 1 ? "hypothesis" : "hypotheses"}`);
  }
  const inline = match[3]?.trim() || undefined;
  return { constructor, fields, hypotheses, inline, ...(successor ? { successorSugar: true } : {}) };
}

/**
 * The goal of a `| k + 1 =>` case: the induction variable replaced by k + 1,
 * with a transport from a proof of that goal to the constructor form the
 * induction rule checks, through add.right_one : k + 1 = succ(k) at k.
 */
export function successorCasePresentation(
  kernel: Kernel, line: number, scope: SurfaceScope, goal: Formula, inductionVariable: string, field: string, natPredicate: string,
): { readonly goal: Formula; readonly transport: (proof: Proof) => Proof } {
  // The `+` of natural numbers is the visible notation's target, so the
  // case is available wherever n + 1 can be written.
  const plus = visibleInfixNotationGroups(kernel, scope, line, "function").get("+")
    ?.find(item => item.operandType?.split(".").at(-1) === natPredicate.split(".").at(-1) || !item.operandType)?.target ??
    resolveOptional("add", scope, candidate => kernel.functions.get(candidate) === 2);
  if (!plus) throw new SurfaceError(line, "a `| k + 1 =>` case needs the + notation of natural numbers; import Grace.Core.Nat");
  const rightOne = resolveOptional("add.right_one", scope, candidate => kernel.theorems.has(candidate)) ??
    (kernel.theorems.has("Grace.Core.Nat.Algebra.add.right_one") ? "Grace.Core.Nat.Algebra.add.right_one" : undefined);
  if (!rightOne) throw new SurfaceError(line, "a `| k + 1 =>` case needs add.right_one; import Grace.Core.Nat.Algebra");
  // k + 1 is succ(k): the case's goal is the constructor case's goal.
  void plus; void rightOne;
  return { goal: substituteFormula(goal, inductionVariable, app("succ", v(field))), transport: proof => proof };
}

export function inductionCaseState(
  kernel: Kernel,
  line: SourceLine,
  goal: Formula,
  motive: Formula,
  inductionVariable: string,
  outerAssumptions: readonly Formula[],
  datatype: DatatypeRecord,
  parameters: readonly Term[],
  scope: SurfaceScope,
  requirements: readonly ParsedRequirement[],
): TacticStateSnapshot["goals"][number] {
  const branch = parseInductionBranch(kernel, line, datatype, scope);
  const branchTerm = app(branch.constructor.name, ...branch.fields.map(v));
  const branchGoal = branch.successorSugar
    ? successorCasePresentation(kernel, line.number, scope, goal, inductionVariable, branch.fields[0]!, datatype.predicate).goal
    : substituteFormula(goal, inductionVariable, branchTerm);
  const recursive = branch.constructor.recursiveFields.map((fieldIndex, index) => ({
    field: branch.fields[fieldIndex]!, name: branch.hypotheses[index]!,
  }));
  const inductionAssumptions = branch.fields.flatMap((field, fieldIndex) => {
    const recursiveIndex = branch.constructor.recursiveFields.indexOf(fieldIndex);
    if (recursiveIndex >= 0) return [
      pred(datatype.predicate, ...parameters, v(field)),
      substituteFormula(motive, inductionVariable, v(field)),
    ];
    const parameterField = branch.constructor.parameterFields?.find(item => item.field === fieldIndex);
    return parameterField ? [pred("in", v(field), parameters[parameterField.parameter]!)] : [];
  });
  // Mirror the context seeded by elaborateCase, including discharged outer
  // premises in the IH and the names of independent requirements.
  const locals = new Map<string, Formula>();
  requirements.forEach((requirement, index) => {
    locals.set(requirement.name ?? `requirement${index + 1}`, requirement.formula);
  });
  recursive.forEach(item => {
    let formula = substituteFormula(motive, inductionVariable, v(item.field));
    for (const assumption of outerAssumptions) {
      if (formula.tag !== "imp" || !formulaEquals(formula.left, assumption)) {
        throw new SurfaceError(line.number, `internal induction motive mismatch for ${item.name}`);
      }
      formula = formula.right;
    }
    locals.set(item.name, formula);
  });
  branch.fields.forEach(field => {
    const typeFormula = inductionAssumptions.find(formula => formula.tag === "pred" &&
      formula.args.some(argument => argument.tag === "var" && argument.name === field));
    if (typeFormula) {
      let localName = `h_${field}`;
      while (locals.has(localName)) localName += "_";
      locals.set(localName, typeFormula);
    }
  });
  return {
    goal: branchGoal,
    assumptions: [...inductionAssumptions, ...outerAssumptions],
    locals: [...locals].map(([name, formula]) => ({ name, formula })),
  };
}

/** Elaborate a sequential tactic script into an ordinary primitive proof term. */
/** A case header of an induction over a finite set, with its inline tactic. */
export const FINITE_INDUCTION_CASE_HEADER =
  /^(\|\s*(?:empty|insert\s+using\s+[\p{L}_][\p{L}\p{M}\p{N}_']*(?:\s*,\s*[\p{L}_][\p{L}\p{M}\p{N}_']*)*)\s*=>)\s*(.*)$/u;

/** The case a goal opened by `induction finite with G a` stands for. */
export const finiteInductionCases = new WeakMap<TacticGoal, {
  readonly label: "empty" | "insert";
  readonly member: string;
  readonly point: string;
}>();

/**
 * The library shape an induction over a finite set follows: the theorem
 * `Finite.induction` with its predicate and constructor symbols, read from
 * its statement `∀ E S, ∅ ∈ S → (∀ F ⊆ E, Finite(F) → ∀ a ∈ E, a ∉ F →
 * F ∈ S → F ∪ {a} ∈ S) → ∀ F ⊆ E, Finite(F) → F ∈ S`.
 */
export function finiteInductionShape(kernel: Kernel, line: number, scope: SurfaceScope): {
  readonly induction: string; readonly finite: string; readonly subset: string;
  readonly union2: string; readonly singleton: string; readonly empty: Term;
} {
  const counting = "Grace.Cumulus.Cardinal.Counting.Finite.induction";
  const induction = kernel.theorems.has(counting) ? counting
    : resolveExisting("Finite.induction", scope, candidate => kernel.theorems.has(candidate), line, "finite-set induction theorem");
  const statement = kernel.theorems.get(induction)!;
  const malformed = (): SurfaceError => new SurfaceError(line, `${induction} does not have the shape of Finite.induction`);
  if (statement.tag !== "forall" || statement.body.tag !== "forall" || statement.body.body.tag !== "imp") throw malformed();
  const base = statement.body.body.left;
  const rest = statement.body.body.right;
  if (base.tag !== "pred" || base.pred !== "in" || rest.tag !== "imp" || rest.left.tag !== "forall") throw malformed();
  const step = rest.left.body;
  if (step.tag !== "imp" || step.left.tag !== "pred" || step.right.tag !== "imp" || step.right.left.tag !== "pred" ||
    step.right.right.tag !== "forall") throw malformed();
  let tail: Formula = step.right.right.body;
  for (let count = 0; count < 3; count += 1) {
    if (tail.tag !== "imp") throw malformed();
    tail = tail.right;
  }
  if (tail.tag !== "pred" || tail.pred !== "in") throw malformed();
  const adjoined = tail.args[0]!;
  if (adjoined.tag !== "app" || adjoined.args[1]?.tag !== "app") throw malformed();
  return {
    induction, finite: step.right.left.pred, subset: step.left.pred,
    union2: adjoined.fn, singleton: adjoined.args[1].fn, empty: base.args[0]!,
  };
}
