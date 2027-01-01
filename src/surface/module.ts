// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { leadingKeyword, parseDeclarationHeading, requiresName } from "./declaration-syntax.ts";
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
import type { ElaboratedModule, SurfaceClassDefinition, SurfaceClassRecord, SurfaceEvaluation, SurfaceRegistrationRecord, SurfaceScope, SurfaceSignature, SurfaceTheoremLocation, SurfaceWarning } from "./types.ts";
import { annotationsFor, auxiliarySubsets, declarationCacheScopes, kernelAnnotations, maximumTheoremDeclarations, resolutionIndex, surfaceEnvironments, surfaceLineages, surfaceSorries, surfaceState, theoremDeclarationCaches } from "./state.ts";
import type { CachedTheoremDeclaration } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import type { ElaborateModuleOptions, SourceLine } from "./syntax.ts";
import { elaborateMembershipRecursiveDefinition, elaborateTacticDeclaration, elaborateTransfiniteDefinition, elaborateWellFoundedSetDefinition, expandMeasuredDefinition, inferMeasure, measuredClauseIndex } from "./measured.ts";
import { RING_STRUCTURE_FIELDS, declaredTheoremNames, dottedFieldsOf, elaborateDatatype, elaborateStructure, structureValueEquations } from "./structures.ts";
import { elaborateNotation } from "./notation.ts";
import { elaborateRegistration, instantiateRegistrationTerm, registrationTables, ringFormSpelling } from "./registrations.ts";
import { elaborateChosenDefinition, elaborateImageDefinition, elaborateClassDefinition, elaborateDefinition, elaborateDefinitionType, elaborateEvaluation, elaborateExplicitDefinition, elaborateGraphDefinition, elaboratePredicateDefinition, unusedDefinitionHypothesisWarnings, unusedSectionHypothesisWarnings } from "./definitions.ts";
import { elaborateTheorem, registerInstanceDeclaration, shortName } from "./theorems.ts";
import { privateDeclarations, qualifyDeclaration, reachableImports, resolveExisting, resolveNamespace, surfaceVisibilityCache } from "./resolution.ts";
import { displayCarriers, displayPredicates, openParentheses, parseBinderGroups, restatedSectionVariable, scopedBinders, sectionDefinitionBlock, statementConclusion } from "./binders.ts";
import { findTopLevel, parseFormula } from "./formula-parser.ts";
import { displayApplications, displayFunctions, displayOperations, statementHypotheses } from "./hypothesis-notation.ts";
import { SEMIRING_NO_NEGATION, parseTerm, splitTopLevel } from "./term-parser.ts";

export function elaborateModule(kernel: Kernel, source: string, options: ElaborateModuleOptions = {}): ElaboratedModule {
  // Carrier annotations such as (x:R) are a module's own reading of its
  // terms. Starting each module with none keeps elaboration independent of
  // its imports and of which other modules are loaded in the same kernel.
  kernelAnnotations.set(kernel, new Map());
  const lineage = surfaceLineages.get(kernel) ?? {};
  if (!surfaceLineages.has(kernel)) surfaceLineages.set(kernel, lineage);
  const declarationScope = declarationCacheScopes.get(kernel);
  const declarationCache = (declarationScope?.cache as Map<string, CachedTheoremDeclaration> | undefined)
    ?? theoremDeclarationCaches.get(lineage) ?? new Map<string, CachedTheoremDeclaration>();
  if (!declarationScope && !theoremDeclarationCaches.has(lineage)) theoremDeclarationCaches.set(lineage, declarationCache);
  let moduleBaseStamp: string | undefined;
  let declarationChain = "";
  let declarationPrefixEnd = 0;
  const sorryStart = surfaceSorries.get(kernel)?.length ?? 0;
  const warnings: SurfaceWarning[] = [];
  const sourceLines = source.split(/\r?\n/);
  const moduleTheoremNames = declaredTheoremNames(source);
  const lines = sourceLines.map((raw, index) => {
    const narrative = /^([ \t]*)(\.\s*)?--([!|])(?:\s+(.*)|\s*)$/.exec(raw);
    if (narrative) {
      const indent = [...narrative[1]!].reduce((width, character) => width + (character === "\t" ? 2 : 1), 0) + (narrative[2] ? 2 : 0);
      const entry: ProofNarrativeEntry = {
        line: index + 1, indent, kind: narrative[3] === "!" ? "heading" : "note", text: (narrative[4] ?? "").trim(),
      };
      return { number: index + 1, text: raw.trim(), indent, columnStart: narrative[1]!.length + 1, columnEnd: raw.trimEnd().length + 1, narrative: entry };
    }
    const content = raw.replace(/--.*$/, "");
    const leading = content.match(/^[ \t]*/)![0]!;
    return {
      number: index + 1,
      text: content.trim(),
      indent: [...leading].reduce((width, character) => width + (character === "\t" ? 2 : 1), 0),
      columnStart: leading.length + 1,
      columnEnd: content.trimEnd().length + 1,
    };
  }).filter(line => line.text.length > 0);
  const definitions: string[] = [];
  const theorems: string[] = [];
  const theoremLocations: SurfaceTheoremLocation[] = [];
  const pendingDefinitionTypes: { name: string; line: SourceLine; scope: SurfaceScope; hypotheses: readonly SourceLine[] }[] = [];
  const evaluations: SurfaceEvaluation[] = [];
  const environment = surfaceEnvironments.get(kernel) ?? {
    modules: new Map(), namespaces: new Set<string>(), classes: new Map<string, SurfaceClassRecord>(),
    classDefinitions: new Map<string, SurfaceClassDefinition>(), notations: [], registrations: [], tactics: [], instances: [], datatypes: new Map(),
    signatures: new Map<string, SurfaceSignature>(), captureTacticTraces: true,
  };
  surfaceEnvironments.set(kernel, environment);
  let moduleName: string | undefined;
  let implicitNamespace = false;
  const imports: string[] = [];
  const namespaces: string[] = [];
  const namespaceFrames: { name: string; depth: number; openCount: number; implicit?: boolean; saved?: string[] }[] = [];
  const sections: {
    name: string; line: number; variables: string[]; hypotheses: SourceLine[]; openCount: number; rings: RingNotation[];
    definitions: { name: string; variables: string[] }[]; bindings: TacticScopeEntry[];
    /** The `local register` declarations of the section, withdrawn at its end. */
    locals?: SurfaceRegistrationRecord[];
  }[] = [];
  /** The declarations of this module written `private`. */
  const modulePrivate: string[] = [];
  /** The `local register` declarations outside any section, withdrawn at the end of the module. */
  const moduleLocals: SurfaceRegistrationRecord[] = [];
  const withdrawLocals = (records: readonly SurfaceRegistrationRecord[]): void => {
    if (!records.length) return;
    const withdrawn = new Set(records);
    const kept = environment.registrations.filter(item => !withdrawn.has(item));
    environment.registrations.length = 0;
    environment.registrations.push(...kept);
    surfaceState.registrationEpoch += 1;
  };
  const sectionVariables = (): string[] => sections.flatMap(frame => frame.variables);
  const sectionHypotheses = (): SourceLine[] => sections.flatMap(frame => frame.hypotheses);
  const declaredNamespaces = new Set<string>();
  let currentLine = 1;
  const names = resolutionIndex(environment);
  const opens: string[] = [];
  const inheritedOpens: string[] = [];
  const exportedOpens: string[] = [];
  let notationDeclarations = 0;
  let currentBlock: readonly SourceLine[] = [];
  // Every theorem header of the module with its line, so a proof citing a
  // theorem declared beneath it is told so rather than sent to the library.
  const declaredTheoremLines = new Map<string, number>();
  for (const item of lines) {
    const declared = /^(?:theorem|lemma|instance)\s+(\S+)/u.exec(item.text);
    if (declared && !declaredTheoremLines.has(declared[1]!)) declaredTheoremLines.set(surfaceSymbol(declared[1]!), item.number);
  }

  const scope = (pendingFunction?: string): SurfaceScope => ({
    laterDeclarations: declaredTheoremLines,
    dottedFields: dottedFieldsOf(currentBlock),
    rings: sections.flatMap(frame => frame.rings),
    sectionBindings: () => sections.flatMap(frame => frame.bindings),
    localFormulas: () => sectionHypotheses().flatMap(line => line.parsedFormula ? [line.parsedFormula] : []),
    sectionHypotheses: () => sectionHypotheses().flatMap(line => line.parsedFormula ? [line.parsedFormula] : []),
    sectionDefinitions: new Map(sections.flatMap(frame => frame.definitions.map(item => [item.name, item.variables] as const))),
    moduleName, namespaces: [...namespaces], opens: [...opens, ...inheritedOpens], imports: [...imports], pendingFunction,
    resolution: names, line: currentLine,
    visibleModules: reachableImports(surfaceVisibilityCache(kernel, environment), environment,
      { moduleName, imports, namespaces, opens }),
  });
  const prefix = (): string => namespaces.join(".");
  // The `.type` obligation of a definition's result annotation, owed under
  // the section hypotheses when the definition stands in a section.
  const recordDefinitionType = (name: string, line: SourceLine, block: readonly SourceLine[], marker: number): void => {
    const hypotheses = sections.length ? sectionHypotheses() : [];
    const result = elaborateDefinitionType(kernel, name, line, scope(),
      marker < 0 ? undefined : block.slice(marker + 1), hypotheses);
    if (result === "pending") pendingDefinitionTypes.push({ name, line, scope: scope(), hypotheses });
    else if (result === "proved") {
      theorems.push(`${name}.type`);
      theoremLocations.push({ name: `${name}.type`, lineStart: line.number, lineEnd: block.at(-1)!.number });
      if (hypotheses.length) {
        warnings.push(...unusedDefinitionHypothesisWarnings(kernel, name, [`${name}.type`], hypotheses, line.number));
      }
    }
  };

  // The module's annotations while a theorem elaborates against a copy.
  let moduleLevelAnnotations: Map<string, string> | undefined;
  for (let cursor = 0; cursor < lines.length;) {
    if (moduleLevelAnnotations) { kernelAnnotations.set(kernel, moduleLevelAnnotations); moduleLevelAnnotations = undefined; }
    // A section clause, `hypothesis name : …` or `variable (…`, continues
    // on the more indented lines beneath it.
    let clauseSpan = 1;
    let line = lines[cursor]!;
    // `private theorem …`, `private def …`: the declaration is usable in this
    // module only; importers cannot name it, and search does not list it.
    const privateMatch = /^private\s+(?=(?:noncomputable|defgraph|defchoose|defunique|defimage|def|define|predicate|theorem|lemma)\b)/u.exec(line.text);
    if (privateMatch) line = { ...line, text: line.text.slice(privateMatch[0].length) };
    // A theorem header whose binder list is still open, `theorem t (A B : Set,`,
    // continues on the more indented lines beneath it until it closes, and
    // onto a more indented line that begins a further binder group.
    const wrappedHeader = /^(?:theorem|lemma|instance)\s/u.test(line.text);
    // A recursive definition header, `def f {A : Set} (add zero : Set)` with
    // `(cs : List(A)) → Set` beneath it, continues on the more indented
    // lines before its first equation; a notation declaration continues on
    // the more indented lines beneath it.
    const wrappedDefinition = /^(?:def|define)\s/u.test(line.text) && findTopLevel(line.text, ":=") < 0;
    const wrappedNotation = /^notation\s/u.test(line.text);
    if (/^(?:hypothesis|variable)\s/u.test(line.text) || wrappedHeader || wrappedDefinition || wrappedNotation) {
      while (cursor + clauseSpan < lines.length) {
        const next = lines[cursor + clauseSpan]!;
        if (next.narrative || next.indent <= line.indent) break;
        if (wrappedHeader && openParentheses(line.text) <= 0 && !/^[({]/u.test(next.text)) break;
        if (wrappedDefinition && (/^(?:\||descends\s)/u.test(next.text) || findTopLevel(line.text, ":=") >= 0)) break;
        line = { ...line, text: `${line.text} ${next.text}`, columnEnd: next.columnEnd };
        clauseSpan += 1;
      }
    }
    currentLine = line.number;
    currentBlock = [line];
    const moduleMatch = /^module\s+(\S+)$/.exec(line.text);
    if (moduleMatch) {
      if (moduleName || definitions.length || theorems.length || evaluations.length || notationDeclarations || imports.length || namespaces.length || sections.length) {
        throw new SurfaceError(line.number, "module declaration must be first");
      }
      if (!QUALIFIED_IDENTIFIER.test(moduleMatch[1]!)) throw new SurfaceError(line.number, "malformed module name");
      const declared = surfaceSymbol(moduleMatch[1]!);
      if (declared.includes(".")) {
        if (options.moduleName && options.moduleName !== declared) {
          throw new SurfaceError(line.number, `module ${moduleMatch[1]} is declared in the file of ${options.moduleName}`);
        }
        moduleName = declared;
      } else {
        // A bare module name in a file under a module root takes its
        // qualification from the file's place there. A file outside any
        // root is a top-level module with the bare name.
        if (options.moduleName && options.moduleName.split(".").at(-1) !== declared) {
          throw new SurfaceError(line.number, `module ${moduleMatch[1]} does not match its file, which denotes ${options.moduleName}`);
        }
        moduleName = options.moduleName ?? declared;
      }
      // Every module opens its own namespace implicitly and exports it, so
      // its declarations are reachable qualified by the module name and
      // unqualified by its importers; a file never writes `namespace M` for
      // its own module M.
      implicitNamespace = true;
      if (environment.modules.has(moduleName)) throw new SurfaceError(line.number, `module ${moduleName} is already loaded`);
      if (implicitNamespace) {
        namespaceFrames.push({ name: moduleName, depth: namespaces.length, openCount: opens.length, implicit: true });
        namespaces.push(...moduleName.split("."));
        environment.namespaces.add(prefix());
        declaredNamespaces.add(prefix());
        names.registerNamespace(prefix(), moduleName);
        if (!opens.includes(moduleName)) opens.push(moduleName);
        if (!exportedOpens.includes(moduleName)) exportedOpens.push(moduleName);
      }
      cursor += 1;
      continue;
    }
    const importMatch = /^import\s+(\S+)$/.exec(line.text);
    if (importMatch) {
      if (sections.length) throw new SurfaceError(line.number, "imports belong outside theorem sections");
      // An import is read relative to this module, innermost first.
      const written = surfaceSymbol(importMatch[1]!);
      const imported = resolveImportName(moduleName, written, candidate => environment.modules.has(candidate)) ?? written;
      if (!QUALIFIED_IDENTIFIER.test(importMatch[1]!) || !environment.modules.has(imported)) {
        throw new SurfaceError(line.number, `unknown imported module ${importMatch[1]}`);
      }
      if (!imports.includes(imported)) imports.push(imported);
      // Public opens compose through entrypoint modules. Ordinary `open`
      // directives remain local and therefore never leak accidentally.
      for (const opened of environment.modules.get(imported)!.exportedOpens) {
        if (!inheritedOpens.includes(opened)) inheritedOpens.push(opened);
        if (!exportedOpens.includes(opened)) exportedOpens.push(opened);
      }
      cursor += 1;
      continue;
    }
    const sectionMatch = /^section\s+(\S+)$/.exec(line.text);
    if (sectionMatch) {
      if (!SIMPLE_IDENTIFIER.test(sectionMatch[1]!)) throw new SurfaceError(line.number, "malformed section name");
      sections.push({ name: sectionMatch[1]!, line: line.number, variables: [], hypotheses: [], openCount: opens.length, rings: [], definitions: [], bindings: [] });
      cursor += 1;
      continue;
    }
    if (line.text.startsWith("notation ring ")) {
      if (!sections.length) throw new SurfaceError(line.number, "ring notation requires an open theorem section");
      const match = /^notation ring ([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*:=\s*(.+)$/u.exec(line.text);
      // The forms beside the explicit six-tuple, `P := R[I]`, `Q := R ⧸ J`,
      // and `S := R ↾ T`, are the `register ring` declarations in scope.
      const ringForms = registrationTables(kernel, scope()).rings;
      const expectedRing = (): string => "expected notation ring R := (A, add, zero, neg, mul, one)" +
        (ringForms.size ? `, or a registered form: ${[...ringForms.keys()].map(token => `Q := ${ringFormSpelling(token)}`).join(", ")}` : "");
      if (!match) throw new SurfaceError(line.number, expectedRing());
      const binders = parseBinderGroups(sectionVariables().join(" "), line.number).binders;
      if (binders.some(b => b.name === match[1]) || scope().rings?.some(r => r.name === match[1]))
        throw new SurfaceError(line.number, `ring notation name ${match[1]} is already in scope`);
      const variables = new Set(binders.map(b => b.name));
      const bracket = /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\[(.+)\]$/u.exec(match[2]!);
      const infix = bracket || match[2]!.startsWith("(") ? undefined
        : /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*([^\s\p{L}\p{N}_(\[]+)\s*(.+)$/u.exec(match[2]!);
      const written = bracket ?? infix;
      let terms: Term[];
      if (written) {
        const token = bracket ? "[]" : infix![2]!;
        const forms = ringForms.get(token);
        if (!forms) throw new SurfaceError(line.number, `${expectedRing()}; no ring form ${ringFormSpelling(token)} is registered in scope`);
        if (forms.length > 1) {
          throw new SurfaceError(line.number, `the ring form ${ringFormSpelling(token)} is registered by ${forms.map(form => form.module ?? "the bootstrap").join(" and ")}; import one`);
        }
        const form = forms[0]!;
        const base = scope().rings?.find(r => r.name === written[1]);
        if (!base) throw new SurfaceError(line.number, `unknown base ring notation ${written[1]} in ${match[2]}`);
        const operand = parseTerm(bracket ? bracket[2]! : infix![3]!, kernel, variables, line.number, scope());
        const values = [...RING_STRUCTURE_FIELDS.map(piece => base[piece]), operand];
        terms = form.terms!.map(term => instantiateRegistrationTerm(term, form.names!, values));
      } else {
        if (!match[2]!.startsWith("(") || !match[2]!.endsWith(")")) throw new SurfaceError(line.number, expectedRing());
        const parts = splitTopLevel(match[2]!.slice(1, -1), ",");
        // Five pieces, (A, add, zero, mul, one), are a semiring: no negation.
        if (parts.length !== 6 && parts.length !== 5) {
          throw new SurfaceError(line.number, "ring notation expects carrier, add, zero, neg, mul, one, or a semiring's carrier, add, zero, mul, one");
        }
        terms = parts.map(part => parseTerm(part, kernel, variables, line.number, { ...scope(), rings: [] }));
        if (terms.length === 5) terms.splice(3, 0, app(SEMIRING_NO_NEGATION));
      }
      const [carrier, add, zero, neg, mul, one] = terms as [Term, Term, Term, Term, Term, Term];
      const call1 = resolveExisting("apply", scope(), name => kernel.functions.get(name) === 2, line.number, "function application");
      const call2 = resolveExisting("call2", scope(), name => kernel.functions.get(name) === 3, line.number, "binary operation application");
      sections.at(-1)!.rings.push({ name: match[1]!, carrier, add, zero, neg, mul, one, call1, call2 });
      cursor += clauseSpan;
      continue;
    }
    const variableMatch = /^variable\s+(.+)$/.exec(line.text);
    if (variableMatch) {
      if (!sections.length) throw new SurfaceError(line.number, "variable requires an open theorem section");
      const parsed = parseBinderGroups([...sectionVariables(), variableMatch[1]!].join(" "), line.number);
      if (parsed.rest || !parsed.binders.length) throw new SurfaceError(line.number, "variable expects binder groups, for example (A x : Set)");
      const hypothesisNames = new Set(sectionHypotheses().map(item => requiresName(item.text)));
      if (parsed.binders.some(item => hypothesisNames.has(item.name))) throw new SurfaceError(line.number, "section variables and hypotheses must have distinct names");
      if (parsed.binders.some(b => scope().rings?.some(r => r.name === b.name)))
        throw new SurfaceError(line.number, "section variable collides with a ring notation name");
      sections.at(-1)!.variables.push(variableMatch[1]!);
      for (const binder of parseBinderGroups(variableMatch[1]!, line.number).binders) {
        sections.at(-1)!.bindings.push({ name: binder.name, kind: "section variable", line: line.number, sort: binder.type });
      }
      cursor += clauseSpan;
      continue;
    }
    const hypothesisMatch = /^hypothesis\s+([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*:\s*(.+)$/u.exec(line.text);
    if (hypothesisMatch) {
      if (!sections.length) throw new SurfaceError(line.number, "hypothesis requires an open theorem section");
      const binders = parseBinderGroups(sectionVariables().join(" "), line.number).binders;
      if (binders.some(item => item.name === hypothesisMatch[1]) || sectionHypotheses().some(item =>
          requiresName(item.text) === hypothesisMatch[1]))
        throw new SurfaceError(line.number, "section variables and hypotheses must have distinct names");
      const parsedFormula = parseFormula(hypothesisMatch[2]!, kernel, new Set(binders.map(item => item.name)), line.number, scopedBinders(scope(), binders));
      sections.at(-1)!.hypotheses.push({ ...line, parsedFormula, text: `requires ${hypothesisMatch[1]} : ${hypothesisMatch[2]}`, indent: 2 });
      sections.at(-1)!.bindings.push({ name: hypothesisMatch[1]!, kind: "section hypothesis", line: line.number });
      cursor += clauseSpan;
      continue;
    }
    const namespaceMatch = /^namespace\s+(\S+)$/.exec(line.text);
    if (namespaceMatch) {
      if (sections.length) throw new SurfaceError(line.number, "close the theorem section before opening a namespace");
      if (!QUALIFIED_IDENTIFIER.test(namespaceMatch[1]!)) throw new SurfaceError(line.number, "malformed namespace name");
      // Reopening the module's own implicit namespace changes nothing.
      if (implicitNamespace && surfaceSymbol(namespaceMatch[1]!) === moduleName && namespaces.join(".") === moduleName) {
        namespaceFrames.push({ name: namespaceMatch[1]!, depth: namespaces.length, openCount: opens.length });
        cursor += 1;
        continue;
      }
      // `namespace _root_.Euclidean` opens a namespace at the root, shared by
      // several modules, rather than one nested in the enclosing namespaces.
      const rooted = namespaceMatch[1]!.startsWith("_root_.");
      if (rooted) {
        const absolute = namespaceMatch[1]!.slice(7);
        if (!QUALIFIED_IDENTIFIER.test(absolute)) throw new SurfaceError(line.number, "malformed namespace name");
        namespaceFrames.push({ name: absolute, depth: namespaces.length, openCount: opens.length, saved: [...namespaces] });
        namespaces.length = 0;
        namespaces.push(...absolute.split("."));
        environment.namespaces.add(prefix());
        declaredNamespaces.add(prefix());
        names.registerNamespace(prefix(), moduleName);
        cursor += 1;
        continue;
      }
      namespaceFrames.push({ name: namespaceMatch[1]!, depth: namespaces.length, openCount: opens.length });
      namespaces.push(...namespaceMatch[1]!.split("."));
      environment.namespaces.add(prefix());
      declaredNamespaces.add(prefix());
      names.registerNamespace(prefix(), moduleName);
      cursor += 1;
      continue;
    }
    const endMatch = /^end(?:\s+(\S+))?$/.exec(line.text);
    if (endMatch) {
      if (sections.length) {
        const frame = sections.at(-1)!;
        if (endMatch[1] && endMatch[1] !== frame.name) throw new SurfaceError(line.number, `expected end ${frame.name}`);
        sections.pop();
        opens.length = frame.openCount;
        withdrawLocals(frame.locals ?? []);
        cursor += 1;
        continue;
      }
      if (namespaces.length === 0) throw new SurfaceError(line.number, "end without an open namespace");
      const frame = namespaceFrames.pop()!;
      if (frame.implicit) {
        // The implicit module namespace closes itself at the end of the file;
        // an explicit `end Module` for it is accepted and changes nothing.
        namespaceFrames.push(frame);
        if (endMatch[1] && surfaceSymbol(endMatch[1]) !== moduleName) throw new SurfaceError(line.number, `expected end ${moduleName}`);
        cursor += 1;
        continue;
      }
      if (endMatch[1] && endMatch[1] !== frame.name) throw new SurfaceError(line.number, `expected end ${frame.name}`);
      if (frame.saved) {
        namespaces.length = 0;
        namespaces.push(...frame.saved);
      } else {
        namespaces.length = frame.depth;
      }
      opens.length = frame.openCount;
      cursor += 1;
      continue;
    }
    const openMatch = /^open\s+(\S+)$/.exec(line.text);
    if (openMatch) {
      const opened = resolveNamespace(openMatch[1]!, scope(), environment, line.number);
      if (!opens.includes(opened)) opens.push(opened);
      cursor += 1;
      continue;
    }
    const exportOpenMatch = /^export\s+open\s+(\S+)$/.exec(line.text);
    if (exportOpenMatch) {
      if (sections.length) throw new SurfaceError(line.number, "export open belongs outside theorem sections");
      const opened = resolveNamespace(exportOpenMatch[1]!, scope(), environment, line.number);
      if (!opens.includes(opened)) opens.push(opened);
      if (!exportedOpens.includes(opened)) exportedOpens.push(opened);
      cursor += 1;
      continue;
    }
    let end = cursor + 1;
    while (end < lines.length && !leadingKeyword(lines[end]!.text)) end += 1;
    let block = clauseSpan > 1 ? [line, ...lines.slice(cursor + clauseSpan, end)] : lines.slice(cursor, end);
    if (privateMatch) block = [line, ...block.slice(1)];
    currentBlock = block;
    if (sections.length) {
      const heading = parseDeclarationHeading(line.text);
      const headed = (keywords: readonly string[]) => keywords.includes(heading.keyword) && !heading.modifiers.length && heading.name &&
        leadingKeyword(line.text, true) === heading.keyword
        ? [line.text, heading.keyword, heading.name.text, line.text.slice(heading.name.end)] as const : undefined;
      const theoremHeader = headed(["theorem", "lemma", "instance"]);
      // A definition in a section takes the section variables as its leading
      // parameters, in order, and is applied without them inside the section;
      // a form with proof obligations takes the section hypotheses as its
      // premises, as a theorem of the section does.
      const definitionHeader = theoremHeader ? undefined
        : headed(["def", "define", "predicate", "class", "structure", "defgraph", "defunique", "defchoose"]);
      if (definitionHeader) {
        const variables = parseBinderGroups(sectionVariables().join(" "), line.number).binders.map(item => item.name);
        const declared = qualifyDeclaration(surfaceSymbol(definitionHeader[2]!), scope());
        block = sectionDefinitionBlock(block, definitionHeader[1]!, definitionHeader[2]!, definitionHeader[3].trim(),
          sectionVariables(), sectionHypotheses());
        sections.at(-1)!.definitions.push({ name: declared, variables });
        if (definitionHeader[1] === "defunique" || definitionHeader[1] === "defchoose") {
          sections.at(-1)!.definitions.push({ name: `${declared}.candidates`, variables });
        }
      } else if (!theoremHeader && !["register", "local register"].includes(leadingKeyword(line.text, true) ?? "")) {
        throw new SurfaceError(line.number, "a theorem section holds variable, hypothesis, and notation ring clauses, register declarations, " +
          "theorem, lemma, and instance declarations, and the definition forms def, predicate, class, structure, " +
          "defgraph, defunique, and defchoose; datatype, noncomputable recursion, imports, namespaces, and other " +
          "notation belong outside sections");
      }
    }
    const sectionTheorem = sections.length ? parseDeclarationHeading(line.text) : undefined;
    if (sectionTheorem && ["theorem", "lemma", "instance"].includes(leadingKeyword(line.text, true) ?? "") && sectionTheorem.name) {
      const theoremHeader = [line.text, sectionTheorem.keyword, sectionTheorem.name.text, line.text.slice(sectionTheorem.name.end)] as const;
      const restated = restatedSectionVariable(theoremHeader[3]!.trim(), sectionVariables(), line.number);
      if (restated) {
        throw new SurfaceError(line.number, `the section already binds ${restated}; a ${theoremHeader[1]} in a section ` +
          "takes the section variables as its leading parameters and does not restate them");
      }
      const binders = [...sectionVariables(), theoremHeader[3]!.trim()].filter(Boolean).join(" ");
      const parsed = parseBinderGroups(binders, line.number);
      if (parsed.rest) throw new SurfaceError(line.number, "malformed theorem section binders");
      const used = new Set(parsed.binders.map(item => item.name));
      for (const item of [...sectionHypotheses(), ...block.slice(1).filter(item => item.text.startsWith("requires "))]) {
        const name = requiresName(item.text);
        if (name && used.has(name)) throw new SurfaceError(item.number, `duplicate section/theorem binder or hypothesis ${name}`);
        if (name) used.add(name);
      }
      block = [{ ...line, text: `${theoremHeader[1]} ${theoremHeader[2]} ${binders}` }, ...sectionHypotheses(), ...block.slice(1)];
    }
    const definitionStart = definitions.length, theoremStart = theorems.length;
    let inferredMeasure: string | undefined;
    // The declaration keyword, followed by whitespace, selects the elaborator.
    const keyword = leadingKeyword(line.text, true);
    if (keyword === "noncomputable transfinite def") definitions.push(elaborateTransfiniteDefinition(kernel, block, scope()));
    else if (keyword === "noncomputable foundation def") definitions.push(elaborateMembershipRecursiveDefinition(kernel, block, scope()));
    else if (keyword === "noncomputable well-founded def") definitions.push(elaborateWellFoundedSetDefinition(kernel, block, scope()));
    else if (keyword === "datatype") definitions.push(elaborateDatatype(kernel, block, scope(), environment));
    else if (keyword === "structure") {
      const structure = elaborateStructure(kernel, block, scope(), environment);
      definitions.push(...structure.definitions);
      theorems.push(...structure.theorems);
      theoremLocations.push(...structure.theorems.map(name => ({
        name, lineStart: line.number, lineEnd: block.findLast(item => item.text)?.number ?? line.number,
      })));
    }
    else if (keyword === "defgraph") {
      const graph = elaborateGraphDefinition(kernel, block, scope());
      definitions.push(graph.definition);
      theorems.push(...graph.theorems);
      theoremLocations.push(...graph.theorems.map(name => ({
        name, lineStart: line.number, lineEnd: block.findLast(item => item.text)?.number ?? line.number,
      })));
      if (sections.length) {
        warnings.push(...unusedDefinitionHypothesisWarnings(kernel, graph.definition,
          graph.theorems.filter(name => name.endsWith(".closed")), sectionHypotheses(), line.number));
      }
    }
    else if (keyword === "defchoose" || keyword === "defunique") {
      // The existence and uniqueness theorems it generates are theorems,
      // so an annotation in the declaration lasts for the declaration only.
      moduleLevelAnnotations = annotationsFor(kernel);
      kernelAnnotations.set(kernel, new Map(moduleLevelAnnotations));
      const chosen = elaborateChosenDefinition(kernel, block, scope());
      definitions.push(...chosen.definitions);
      theorems.push(...chosen.theorems);
      theoremLocations.push(...chosen.theorems.map(name => ({
        name, lineStart: line.number, lineEnd: block.findLast(item => item.text)?.number ?? line.number,
      })));
      if (sections.length) {
        warnings.push(...unusedDefinitionHypothesisWarnings(kernel,
          chosen.definitions.find(name => !name.endsWith(".candidates")) ?? chosen.definitions[0]!,
          chosen.theorems.filter(name => name.endsWith(".exists") || name.endsWith(".unique")), sectionHypotheses(), line.number));
      }
    }
    else if (keyword === "defimage") {
      const image = elaborateImageDefinition(kernel, block, scope());
      definitions.push(...image.definitions);
      theorems.push(...image.theorems);
      theoremLocations.push(...image.theorems.map(name => ({
        name, lineStart: line.number, lineEnd: block.findLast(item => item.text)?.number ?? line.number,
      })));
    }
    else if (keyword === "def" && (measuredClauseIndex(block) > 0 ||
        block.every(item => item.text !== "proof") && (inferredMeasure = inferMeasure(kernel, block, scope())) !== undefined)) {
      // A definition by a measure stands for the declarations that build it.
      // Without a measure line, the one inferMeasure finds is written in.
      const inferred = measuredClauseIndex(block) > 0 ? undefined : inferredMeasure;
      const last = block.findLast(item => item.text)!;
      const measured = inferred ? [...block, { ...last, text: `measure ${inferred}`, indent: 0 }] : block;
      const expandedMeasured = expandMeasuredDefinition(kernel, measured, scope());
      // GRACE_DEBUG_MEASURED=1 prints the declarations a definition stands for.
      if ((globalThis as { process?: { env?: Record<string, string | undefined> } }).process?.env?.GRACE_DEBUG_MEASURED) {
        console.error(expandedMeasured.map(item => `${item.number}: ${" ".repeat(item.indent)}${item.text}`).join("\n"));
      }
      lines.splice(cursor, end - cursor, ...expandedMeasured);
      continue;
    }
    else if (keyword === "def") {
      const marker = block.findIndex(item => item.text === "proof");
      const declaration = marker < 0 ? block : block.slice(0, marker);
      // The arrow of a recursive header stands at top level; the one of a
      // binder `(f : A → B)` does not.
      const equationStyle = declaration.slice(1).some(item => item.text.startsWith("|")) ||
        (!line.text.includes(":=") && (findTopLevel(line.text, "→") >= 0 || findTopLevel(line.text, "->") >= 0));
      const name = equationStyle
        ? elaborateDefinition(kernel, declaration, scope())
        : elaborateExplicitDefinition(kernel, declaration, scope());
      definitions.push(name);
      recordDefinitionType(name, line, block, marker);
      if (!equationStyle) {
        const fieldEquations = structureValueEquations(kernel, environment, scope(), name, line, moduleTheoremNames);
        theorems.push(...fieldEquations);
        theoremLocations.push(...fieldEquations.map(item => ({ name: item, lineStart: line.number, lineEnd: line.number })));
      }
    }
    else if (keyword === "define") {
      const marker = block.findIndex(item => item.text === "proof");
      const name = elaborateDefinition(kernel, marker < 0 ? block : block.slice(0, marker), scope());
      definitions.push(name);
      recordDefinitionType(name, line, block, marker);
    }
    else if (keyword === "predicate") definitions.push(elaboratePredicateDefinition(kernel, block, scope()));
    else if (keyword === "class") definitions.push(elaborateClassDefinition(kernel, block, scope(), environment));
    else if (keyword === "theorem" || keyword === "lemma" || keyword === "instance") {
      // An annotation written in a theorem's statement or proof belongs to
      // that theorem: it elaborates against a copy of the module's
      // annotations, which the next declaration sees unchanged.
      moduleLevelAnnotations = annotationsFor(kernel);
      kernelAnnotations.set(kernel, new Map(moduleLevelAnnotations));
      // This key is only an elaborator cache hint: a reused proof is always
      // checked again by Kernel.addTheorem.  Computing the cryptographic
      // digest of a large environment here made the first theorem in every
      // freshly opened file pay for serializing the entire library.
      moduleBaseStamp ??= [
        kernel.functions.size, kernel.predicates.size, kernel.axioms.size,
        kernel.theorems.size, kernel.definitions.size, kernel.datatypes.size,
      ].join(":");
      // A declaration ending at EOF must not absorb trailing whitespace or
      // comments into its incremental-cache key.  Those edits do not
      // change elaboration, and treating them as part of the proof made the
      // final (often largest) theorem needlessly re-elaborate.  Narrative
      // comments have nonempty `text`, so proof presentation edits still
      // invalidate the declaration as intended.
      const cacheLineEnd = line.origin ?? block.findLast(item => item.text.length > 0)?.number ?? line.number;
      const lineEnd = cacheLineEnd;
      // Chain declaration-sized hashes instead of hashing the entire source
      // prefix for every theorem.  The chain still invalidates every
      // downstream declaration after a semantic edit, but makes a module's
      // cache-key work linear rather than quadratic in its source length.
      declarationChain = sha256Hex(JSON.stringify([
        declarationChain || moduleBaseStamp,
        sourceLines.slice(declarationPrefixEnd, cacheLineEnd).join("\n"),
      ]));
      declarationPrefixEnd = cacheLineEnd;
      const declarationKey = declarationChain;
      declarationScope?.used.add(declarationKey);
      const candidate = declarationCache.get(declarationKey);
      // A checked proof and an interactive trace are separate cache capabilities.
      // Re-elaborate a dependency-only entry when the editor requests snapshots.
      const cached = candidate && (!environment.captureTacticTraces || candidate.capturesTacticTrace)
        ? candidate : undefined;
      let name: string;
      if (cached) {
        // Generalized induction may introduce a dependency before the public
        // theorem, and a tactic a separation the proof uses. Replay them all
        // through the kernel, in admission order.
        for (const subset of cached.subsets ?? []) {
          kernel.defineSubset(subset.name, subset.parameters, subset.element, subset.bound, subset.condition);
        }
        if (cached.auxiliary) {
          const auxiliary = cached.auxiliary;
          kernel.addTheorem(auxiliary.name, auxiliary.statement, auxiliary.proof);
        }
        kernel.addTheorem(cached.name, cached.statement, cached.proof);
        if (cached.trace) kernel.setTheoremTacticTrace(cached.name, cached.trace);
        environment.signatures.set(cached.name, cached.signature);
        if (cached.instance) registerInstanceDeclaration(kernel, cached.name, scope());
        if (cached.annotations.length) {
          const annotations = annotationsFor(kernel);
          for (const [term, type] of cached.annotations) annotations.set(term, type);
        }
        name = cached.name;
        if (cached.warnings) warnings.push(...cached.warnings);
        names.register(name, moduleName);
        declarationCache.delete(declarationKey);
        declarationCache.set(declarationKey, cached);
      } else {
        const profileStart = globalThis.performance?.now();
        const sorryCount = surfaceSorries.get(kernel)?.length ?? 0;
        const theoremCount = kernel.theorems.size;
        const definitionCount = kernel.definitions.size;
        const annotationsBefore = new Set(kernelAnnotations.get(kernel)?.keys() ?? []);
        try { name = elaborateTheorem(kernel, block, scope()); }
        catch (error) {
          if (error instanceof SurfaceError && error.partialTrace) {
            const goals = error.partialTrace.initial.goals;
            const facts = goals.flatMap(goal => [...goal.assumptions, ...goal.locals.map(local => local.formula)]);
            const conclusions = goals.map(goal => goal.goal);
            const operations = displayOperations(kernel, scope(), facts, conclusions);
            const predicates = displayPredicates(kernel, scope(), facts);
            const functors = displayApplications(kernel, scope(), facts);
            const carriers = displayCarriers(kernel, scope(), facts, conclusions);
            const functions = displayFunctions(kernel, scope(), facts);
            if (scope().rings?.length || operations.length || predicates.length || functors.length || carriers.length ||
                functions.length) {
              error.partialTrace = { ...error.partialTrace,
                ...(scope().rings?.length ? { rings: scope().rings } : {}),
                ...(operations.length ? { operations } : {}),
                ...(predicates.length ? { predicates } : {}),
                ...(functors.length ? { functors } : {}),
                ...(carriers.length ? { carriers } : {}),
                ...(functions.length ? { functions } : {}) };
            }
          }
          if (line.failureContext && error instanceof SurfaceError) {
            error = new SurfaceError(error.line, `${line.failureContext}: ${error.message.replace(/^line \d+: /u, "")}`, error.partialTrace);
          }
          if (options.onTheoremFailure && (error instanceof SurfaceError || error instanceof KernelError)) {
            options.onTheoremFailure({ line: line.number, error });
            cursor = end;
            continue;
          }
          throw error;
        }
        const signature = environment.signatures.get(name)!;
        const statement = kernel.theorems.get(name)!;
        const proof = kernel.theoremProofs.get(name)!;
        const theoremWarnings = sections.length
          ? unusedSectionHypothesisWarnings(kernel, name, line.text.split(/\s+/)[1] ?? name, sectionHypotheses(), line.number) : [];
        warnings.push(...theoremWarnings);
        const subsets = kernel.definitions.size > definitionCount
          ? auxiliarySubsets(kernel, [...kernel.definitions.keys()].slice(definitionCount)) : [];
        if ((surfaceSorries.get(kernel)?.length ?? 0) === sorryCount && subsets) {
          declarationCache.set(declarationKey, {
            ...(subsets.length ? { subsets } : {}),
            name, statement, proof, signature,
            ...(theoremWarnings.length ? { warnings: theoremWarnings } : {}),
            capturesTacticTrace: environment.captureTacticTraces && kernel.theoremTacticTraces.has(name),
            ...(kernel.theorems.size > theoremCount + 1 && kernel.theorems.has(`${name}.generalized_induction_aux`)
              ? { auxiliary: {
                name: `${name}.generalized_induction_aux`,
                statement: kernel.theorems.get(`${name}.generalized_induction_aux`)!,
                proof: kernel.theoremProofs.get(`${name}.generalized_induction_aux`)!,
              } } : {}),
            ...(kernel.theoremTacticTraces.get(name) ? { trace: kernel.theoremTacticTraces.get(name)! } : {}),
            instance: keyword === "instance",
            annotations: [...(kernelAnnotations.get(kernel) ?? [])].filter(([term]) => !annotationsBefore.has(term)),
          });
          while (declarationCache.size > maximumTheoremDeclarations) {
            declarationCache.delete(declarationCache.keys().next().value!);
          }
        }
        const profileThreshold = Number((globalThis as typeof globalThis & {
          process?: { env?: Record<string, string | undefined> };
        }).process?.env?.GRACE_PROFILE_THEOREMS_MS ?? "0");
        if (profileStart !== undefined && profileThreshold > 0) {
          const elapsed = globalThis.performance.now() - profileStart;
          if (elapsed >= profileThreshold) console.error(`${elapsed.toFixed(2)} ms\t${name}`);
        }
      }
      const notationTrace = kernel.theoremTacticTraces.get(name);
      if (notationTrace) {
        const hypotheses = statementHypotheses(kernel.theorems.get(name)!);
        const conclusions = [statementConclusion(kernel.theorems.get(name)!)];
        const operations = displayOperations(kernel, scope(), hypotheses, conclusions);
        const predicates = displayPredicates(kernel, scope(), hypotheses);
        const functors = displayApplications(kernel, scope(), hypotheses);
        const carriers = displayCarriers(kernel, scope(), hypotheses, conclusions);
        const functions = displayFunctions(kernel, scope(), hypotheses);
        if (scope().rings?.length || operations.length || predicates.length || functors.length || carriers.length ||
            functions.length) {
          kernel.setTheoremTacticTrace(name, { ...notationTrace,
            ...(scope().rings?.length ? { rings: scope().rings } : {}),
            ...(operations.length ? { operations } : {}),
            ...(predicates.length ? { predicates } : {}),
            ...(functors.length ? { functors } : {}),
            ...(carriers.length ? { carriers } : {}),
            ...(functions.length ? { functions } : {}) });
        }
      }
      theorems.push(name);
      theoremLocations.push({
        name,
        lineStart: line.number,
        lineEnd,
      });
    }
    else if (keyword === "eval") evaluations.push(elaborateEvaluation(kernel, block, scope()));
    else if (keyword === "notation") {
      elaborateNotation(kernel, block, scope(), environment);
      notationDeclarations += 1;
    } else if (keyword === "register") {
      const before = environment.registrations.length;
      elaborateRegistration(kernel, block, scope(), environment);
      notationDeclarations += 1;
      // An exported registration would hand importers a declaration they
      // cannot name.
      const leaked = environment.registrations.slice(before).find(item => privateDeclarations.has(item.predicate));
      if (leaked) {
        throw new SurfaceError(line.number, `${shortName(leaked.predicate)} is private, so its registration cannot be exported; write local register`);
      }
    } else if (keyword === "local register") {
      // `local register …` lasts to the end of the enclosing section, or of
      // the module: it is withdrawn there and never exported.
      const text = line.text.replace(/^local\s+/u, "");
      if (/^register\s+(?:computation|ring|largecardinal)\s/u.test(text)) {
        throw new SurfaceError(line.number, "a computation rule, a ring form, or a large cardinal registration cannot be local");
      }
      const before = environment.registrations.length;
      elaborateRegistration(kernel, [{ ...block[0]!, text }, ...block.slice(1)], scope(), environment);
      const added = environment.registrations.slice(before);
      const frame = sections.at(-1);
      if (frame) (frame.locals ??= []).push(...added);
      else moduleLocals.push(...added);
      surfaceState.registrationEpoch += 1;
    } else if (keyword === "tactic") elaborateTacticDeclaration(block, scope(), environment);
    else throw new SurfaceError(line.number, "expected a module directive, open/export open, datatype, structure, definition, class, theorem, lemma, instance, notation, register, tactic, recursive definition, or eval command");
    for (let i = definitionStart; i < definitions.length; i++) names.register(definitions[i]!, moduleName);
    for (let i = theoremStart; i < theorems.length; i++) names.register(theorems[i]!, moduleName);
    if (privateMatch && moduleName) {
      for (const name of [...definitions.slice(definitionStart), ...theorems.slice(theoremStart)]) {
        modulePrivate.push(name);
        privateDeclarations.set(name, moduleName);
      }
    }
    cursor = end;
  }
  if (moduleLevelAnnotations) kernelAnnotations.set(kernel, moduleLevelAnnotations);
  // Foundational definitions may need a closure lemma proved later in the
  // same module. Their annotations never supply evidence while pending.
  for (const item of pendingDefinitionTypes) {
    const result = elaborateDefinitionType(kernel, item.name, item.line, item.scope, undefined, item.hypotheses);
    if (result === "pending") throw new SurfaceError(item.line.number,
      `cannot prove declared result type of ${item.name}; add a proof block to the definition or prove ${item.name}.type in this module`);
    if (!theorems.includes(`${item.name}.type`)) {
      theorems.push(`${item.name}.type`);
      theoremLocations.push({ name: `${item.name}.type`, lineStart: item.line.number, lineEnd: item.line.number });
      names.register(`${item.name}.type`, moduleName);
    }
  }
  if (sections.length) throw new SurfaceError(sections.at(-1)!.line, `section ${sections.at(-1)!.name} is not closed`);
  if (namespaceFrames.length === 1 && namespaceFrames[0]!.implicit) {
    const frame = namespaceFrames.pop()!;
    namespaces.length = frame.depth;
    // A module that only gathers imports has nothing of its own to export;
    // opening its namespace would only make the names of its children
    // reachable through the namespace suffix, as Set.Ordinal.next via Set.
    if (moduleName && definitions.length === 0 && theorems.length === 0 && evaluations.length === 0 && !notationDeclarations) {
      const index = exportedOpens.indexOf(moduleName);
      if (index >= 0) exportedOpens.splice(index, 1);
    }
  }
  if (namespaces.length) throw new SurfaceError(lines.at(-1)?.number ?? 1, `namespace ${namespaces.at(-1)} is not closed`);
  withdrawLocals(moduleLocals);
  if (moduleName) {
    environment.modules.set(moduleName, { name: moduleName, imports, exportedOpens, definitions, theorems, namespaces: [...declaredNamespaces],
      ...(modulePrivate.length ? { privateDeclarations: modulePrivate } : {}) });
  }
  return { definitions, theorems, theoremLocations, evaluations, sorries: (surfaceSorries.get(kernel) ?? []).slice(sorryStart), warnings };
}
