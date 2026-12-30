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
import type { HypothesisPattern, SurfaceDatatypeRecord, SurfaceEnvironment, SurfaceNotationRecord, SurfaceScope, SurfaceStructureRecord, SurfaceTacticRecord } from "./types.ts";
import { surfaceEnvironments } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import type { Binder, SourceLine } from "./syntax.ts";
import { registerNotationGuards } from "./notation.ts";
import { registerInstanceDeclaration, shortName } from "./theorems.ts";
import { truth } from "./tactic-support.ts";
import { substituteManySurface } from "./proof-expressions.ts";
import { replaceFormulaSubterm } from "./cases.ts";
import { qualifyDeclaration, reachableImports, resolveOptional, surfaceVisibilityCache, visibleDeclaration, visibleInstanceNames } from "./resolution.ts";
import { binderAssumptions, expandedLocalFormulas, freshSurfaceVariable, parseBinderGroups, parseBinders, resolveBinderTypes, structureFactsOfTerm, structureProjectionTerm, structureValueOf } from "./binders.ts";
import { parseFormula } from "./formula-parser.ts";
import { closedInstanceFacts } from "./hypothesis-notation.ts";
import { parseTerm, splitTopLevel } from "./term-parser.ts";

export function elaborateDatatype(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope, environment: SurfaceEnvironment,
): string {
  const header = block[0]!;
  const match = /^datatype\s+([^\s(]+)(?:\(([^)]*)\))?$/.exec(header.text);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) throw new SurfaceError(header.number, "expected `datatype List(A : Set)`");
  const predicate = qualifyDeclaration(match[1]!, scope);
  const name = `${predicate}.inductive`;
  const parameterBinders = match[2]?.trim() ? parseBinders(match[2]!, header.number) : [];
  if (parameterBinders.some(item => item.type !== "Set")) throw new SurfaceError(header.number, "datatype parameters are currently Set carriers");
  const parameters = parameterBinders.map(item => item.name);
  const constructorLines = block.slice(1);
  if (constructorLines.length === 0) throw new SurfaceError(header.number, `datatype ${predicate} needs constructors`);
  const constructors = constructorLines.map(line => {
    const constructor = /^\|\s*([^\s(]+)(?:\((.*)\))?$/.exec(line.text);
    if (!constructor || !SIMPLE_IDENTIFIER.test(constructor[1]!)) throw new SurfaceError(line.number, "malformed datatype constructor");
    const rawFields = constructor[2]?.trim() ? splitTopLevel(constructor[2]!, ",") : [];
    const fields = rawFields.flatMap(field => {
      const fieldMatch = /^\s*(.+?)\s*:\s*(\S+)\s*$/.exec(field);
      if (!fieldMatch) throw new SurfaceError(line.number, "constructor fields need types, as in `head : Set, tail : self`");
      const names = fieldMatch[1]!.trim().split(/\s+/);
      const type = fieldMatch[2]!;
      if (names.some(item => !SIMPLE_IDENTIFIER.test(item)) || !["Set", "self", ...parameters].includes(type)) {
        throw new SurfaceError(line.number, "constructor fields must have type `Set`, `self`, or a datatype parameter");
      }
      return names.map(fieldName => ({ name: fieldName, type }));
    });
    if (new Set(fields.map(item => item.name)).size !== fields.length) throw new SurfaceError(line.number, "constructor fields must be distinct");
    return { name: `${predicate}.${constructor[1]}`, fields };
  });
  try {
    kernel.declareDatatype({
      name, predicate, parameters, setTheoreticEncoding: true,
      constructors: constructors.map(item => ({
        name: item.name, arity: item.fields.length,
        recursiveFields: item.fields.flatMap((field, index) => field.type === "self" ? [index] : []),
        parameterFields: item.fields.flatMap((field, index) => {
          const parameter = parameters.indexOf(field.type);
          return parameter < 0 ? [] : [{ field: index, parameter }];
        }),
      })),
    });
  } catch (error) {
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  scope.resolution?.register(name, scope.moduleName);
  for (const constructor of constructors) scope.resolution?.register(constructor.name, scope.moduleName);
  // Each field of each constructor has a projection, `List.cons.tail`,
  // defined by structural recursion: the field of a value that constructor
  // built, and ∅ of a value another constructor built. Matching on a
  // constructor reads its fields through them.
  if (kernel.functions.get("empty") === 0) {
    for (const constructor of constructors) {
      constructor.fields.forEach((field, fieldIndex) => {
        const projection = `${constructor.name}.${field.name}`;
        if (kernel.functions.has(projection) || kernel.definitions.has(projection)) return;
        try {
          kernel.defineStructuralFunction({
            name: projection, parameters: ["self"], datatype: name, decreasingParameter: 0,
            equations: constructors.map(other => {
              const binds = other.fields.map((_, index) => `field${index}`);
              return {
                patterns: [ctor(other.name, ...binds.map(bind))],
                body: other === constructor ? v(binds[fieldIndex]!) : app("empty"),
              };
            }),
          });
        } catch (error) {
          throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
        }
        scope.resolution?.register(projection, scope.moduleName);
        environment.signatures.set(projection, { kind: "function", parameters: [{ name: "self", type: "Set" }] });
      });
    }
    // Each constructor has a recognizer, `List.nil.is`, the Boolean that its
    // constructor built the value, by structural recursion, so a test on a
    // constructor computes.
    const truth = "Grace.Core.Data.Bool.true", falsity = "Grace.Core.Data.Bool.false";
    const booleans = kernel.functions.get(truth) === 0 && kernel.functions.get(falsity) === 0;
    for (const constructor of booleans ? constructors : []) {
      const recognizer = `${constructor.name}.is`;
      if (kernel.functions.has(recognizer) || kernel.definitions.has(recognizer)) continue;
      try {
        kernel.defineStructuralFunction({
          name: recognizer, parameters: ["self"], datatype: name, decreasingParameter: 0,
          equations: constructors.map(other => ({
            patterns: [ctor(other.name, ...other.fields.map((_, index) => bind(`field${index}`)))],
            body: app(other === constructor ? truth : falsity),
          })),
        });
      } catch (error) {
        throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
      }
      scope.resolution?.register(recognizer, scope.moduleName);
      environment.signatures.set(recognizer, { kind: "function", parameters: [{ name: "self", type: "Set" }] });
    }
  }
  environment.datatypes.set(predicate, { name, predicate, parameters, constructors });
  environment.namespaces.add(predicate);
  return name;
}

/**
 * `structure Category` followed by field lines `| obj mor : Set`,
 * `| dom cod : mor → obj`, and an optional `where` block of named laws
 * declares a one-constructor datatype `Category.inductive` with the
 * refinement predicate `Category.Data`, the constructor `Category.mk`, one
 * projection `Category.obj`, … per field, defined by structural recursion
 * on the constructor, and the predicate `Category(self)` that conjoins
 * `Category.Data(self)`, the typing of the soft-typed fields, and the laws,
 * each stated at the projections of `self`. Structure parameters, as in
 * `structure Functor (C D : Set)`, follow the value in the predicate:
 * `Functor(F, C, D)`. The generated theorems are the projection laws
 * `Category.mk.obj`, …, the shape `Category.mk.data`, eta `Category.eta`,
 * and the introduction `Category.intro`, which takes the fields and asks
 * for the typing and the laws over them. Every one is a kernel proof built
 * from the datatype's own laws and the projection equations.
 */
/** Replace several variables of a term at once; the replacements mention none of the variables replaced. */
export function substituteManyTerm(term: Term, substitution: ReadonlyMap<string, Term>): Term {
  let result = term;
  for (const [name, value] of substitution) result = substituteTerm(result, name, value);
  return result;
}

/** `AbelianGroup` as `abelian_group`: the lemma-name form of a predicate name. */
export function snakeCaseName(name: string): string {
  return name.replace(/(?<=\p{Ll}|\p{N})(?=\p{Lu})/gu, "_").toLowerCase();
}

export function elaborateStructure(
  kernel: Kernel, block: readonly SourceLine[], scope: SurfaceScope, environment: SurfaceEnvironment,
): { readonly definitions: string[]; readonly theorems: string[] } {
  const header = block[0]!;
  // The header continues on the following lines up to the first field line
  // or `where`, so that a list of parents may be laid out one per line.
  let headerText = header.text;
  let bodyStart = 1;
  while (bodyStart < block.length && /\bextends\b/u.test(headerText) &&
      !block[bodyStart]!.text.startsWith("|") && block[bodyStart]!.text !== "where") {
    headerText = `${headerText} ${block[bodyStart]!.text}`;
    bodyStart += 1;
  }
  const match = /^structure\s+([^\s(]+)\s*(\((?:[^()]|\([^()]*\))*\))?(?:\s+extends\s+(.+))?$/u.exec(headerText);
  if (!match || !QUALIFIED_IDENTIFIER.test(match[1]!)) {
    throw new SurfaceError(header.number, "expected `structure Category`, `structure Functor (C D : Set)`, or `structure Ring extends AbelianGroup as additive (mul := add, one := zero, inv := neg)`");
  }
  const name = qualifyDeclaration(surfaceSymbol(match[1]!), scope);
  const parameterGroups = match[2] ? parseBinderGroups(match[2], header.number) : { binders: [] as Binder[], rest: "" };
  if (parameterGroups.rest) throw new SurfaceError(header.number, `unexpected structure header text ${parameterGroups.rest}`);
  const parameters = parameterGroups.binders;
  if (parameters.some(item => item.implicit)) {
    throw new SurfaceError(header.number, "structure parameters are explicit binders, as in `structure Functor (C D : Set)` or `structure Module (R : Ring)`");
  }
  const parameterNames = parameters.map(item => item.name);

  // The parents: `extends AbelianGroup as additive (mul := add, one := zero, inv := neg), Monoid as multiplicative (inv := ∅)`.
  // Each is a structure, or a unary predicate over one, named by `as`; its
  // fields become fields of the child under their own names unless assigned
  // another name, or are fixed to a term over the child's fields and
  // parameters, as the inverse the multiplicative monoid of a ring does not
  // carry.
  interface ParentDraft {
    readonly written: string;
    readonly name: string;
    readonly predicate: string;
    readonly record: SurfaceDatatypeRecord;
    /** For each parent field, the child field it becomes, or null when fixed. */
    readonly map: (string | null)[];
    readonly fixedTexts: (string | null)[];
  }
  const parentDrafts: ParentDraft[] = [];
  const inherited: { readonly name: string; readonly type: string; readonly from: string }[] = [];
  const parentClauses = match[3] ? splitTopLevel(match[3], ",").map(piece => piece.trim()).filter(Boolean) : [];
  for (const clause of parentClauses) {
    const parsed = /^(\S+)(?:\s+as\s+([\p{L}_][\p{L}\p{M}\p{N}_']*))?\s*(?:\((.*)\))?$/u.exec(clause);
    if (!parsed) throw new SurfaceError(header.number, "a parent is written `extends Group as group` or `extends Group as group (mul := add)`");
    const written = parsed[1]!;
    if (!parsed[2]) throw new SurfaceError(header.number, `name the parent ${written} with \`as\`, as in \`extends ${written} as base\``);
    const predicate = resolveOptional(surfaceSymbol(written), scope, candidate => kernel.predicates.get(candidate) === 1);
    if (!predicate) throw new SurfaceError(header.number, `unknown parent ${written}; a parent is a structure or a unary predicate over one`);
    const over = receiverParameters(kernel, predicate).get(0);
    const record = structureOfPredicate(kernel, predicate) ?? (over ? structureOfPredicate(kernel, over) : undefined);
    if (!record) throw new SurfaceError(header.number, `parent ${written} is not a structure or a predicate over one`);
    const structure = record.structure!;
    if (structure.parameters.length) throw new SurfaceError(header.number, `parent ${written} takes parameters, which extends does not support`);
    if (!structure.fieldTypes) throw new SurfaceError(header.number, `parent ${written} was built without field types; rebuild its module`);
    const assignments = new Map<string, string>();
    for (const piece of parsed[3] ? splitTopLevel(parsed[3], ",").map(item => item.trim()).filter(Boolean) : []) {
      const assignment = /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*:=\s*(.+)$/u.exec(piece);
      if (!assignment) throw new SurfaceError(header.number, `a parent field is renamed or fixed as \`mul := add\` or \`inv := ∅\`, not ${piece}`);
      if (!structure.fields.includes(assignment[1]!)) {
        throw new SurfaceError(header.number, `${assignment[1]} is not a field of ${shortName(structure.predicate)}`);
      }
      if (assignments.has(assignment[1]!)) throw new SurfaceError(header.number, `${assignment[1]} is assigned twice`);
      assignments.set(assignment[1]!, assignment[2]!.trim());
    }
    const rename = new Map<string, string>();
    const map: (string | null)[] = [];
    const fixedTexts: (string | null)[] = [];
    for (const field of structure.fields) {
      const target = assignments.get(field) ?? field;
      if (SIMPLE_IDENTIFIER.test(target) && !parameterNames.includes(target)) {
        map.push(target);
        fixedTexts.push(null);
        rename.set(field, target);
      } else {
        map.push(null);
        fixedTexts.push(target);
      }
    }
    structure.fields.forEach((field, index) => {
      const target = map[index];
      if (!target) return;
      const type = structure.fieldTypes![index]!.replace(/[\p{L}_][\p{L}\p{M}\p{N}_']*/gu, token => {
        if (structure.fields.includes(token) && !rename.has(token)) {
          throw new SurfaceError(header.number, `the type of ${field} in ${written} mentions ${token}, which is fixed`);
        }
        return rename.get(token) ?? token;
      });
      const existing = inherited.find(item => item.name === target);
      if (existing && existing.type !== type) {
        throw new SurfaceError(header.number, `field ${target} is inherited from ${existing.from} and ${written} with different types`);
      }
      if (!existing) inherited.push({ name: target, type, from: written });
    });
    parentDrafts.push({ written, name: parsed[2]!, predicate, record, map, fixedTexts });
  }

  const whereIndex = block.findIndex(line => line.text === "where");
  const fieldLines: SourceLine[] = [];
  for (const line of whereIndex < 0 ? block.slice(bodyStart) : block.slice(bodyStart, whereIndex)) {
    const previous = fieldLines.at(-1);
    if (line.text.startsWith("|")) fieldLines.push(line);
    else if (previous) fieldLines[fieldLines.length - 1] = { ...previous, text: `${previous.text} ${line.text}` };
    else throw new SurfaceError(line.number, "structure fields are written `| obj mor : Set` or `| dom cod : mor → obj`, one group per line, before `where`");
  }
  if (fieldLines.length === 0 && inherited.length === 0) {
    throw new SurfaceError(header.number, `structure ${shortName(name)} needs a field line such as \`| obj mor : Set\``);
  }
  const fieldGroups = [
    ...inherited.map(item => ({ line: header, binders: [{ name: item.name, type: item.type }] as Binder[] })),
    ...fieldLines.map(line => {
      const text = line.text.slice(1).trim();
      const parsed = text.startsWith("(") ? parseBinderGroups(text, line.number) : { binders: parseBinders(text, line.number), rest: "" };
      if (parsed.rest || parsed.binders.some(item => item.implicit)) {
        throw new SurfaceError(line.number, "structure fields are written `| obj mor : Set` or `| dom cod : mor → obj`");
      }
      for (const binder of parsed.binders) {
        const owner = inherited.find(item => item.name === binder.name);
        if (owner) throw new SurfaceError(line.number, `${binder.name} is already a field of ${shortName(name)}, inherited from ${owner.from}`);
      }
      return { line, binders: parsed.binders };
    }),
  ];
  const fields = fieldGroups.flatMap(group => group.binders);
  const fieldNames = fields.map(item => item.name);
  const parentNames = parentDrafts.map(item => item.name);
  const declared = [...parameterNames, ...fieldNames];
  const reservedNames = [...declared, ...parentNames];
  if (new Set(reservedNames).size !== reservedNames.length) {
    throw new SurfaceError(header.number, "structure fields, parents, and parameters must be distinct");
  }
  if (reservedNames.includes("self")) throw new SurfaceError(header.number, "`self` names the structure value in its laws and is not a field");
  const laws: { name: string; text: string; line: SourceLine }[] = [];
  for (const line of whereIndex < 0 ? [] : block.slice(whereIndex + 1)) {
    const law = /^([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*:\s*(.+)$/u.exec(line.text);
    const previous = laws.at(-1);
    if (law && (!previous || line.indent <= previous.line.indent)) laws.push({ name: law[1]!, text: law[2]!, line });
    else if (previous) previous.text = `${previous.text} ${line.text}`;
    else throw new SurfaceError(line.number, "a structure law is written `name : formula` under `where`");
  }
  const lawNames = laws.map(item => item.name);
  if (new Set(lawNames).size !== lawNames.length || lawNames.some(item => reservedNames.includes(item))) {
    throw new SurfaceError(header.number, "structure laws need distinct names, different from the fields and the parents");
  }

  const dataPredicate = `${name}.Data`;
  const datatypeName = `${name}.inductive`;
  const constructorName = `${name}.mk`;
  const projections = fieldNames.map(field => `${name}.${field}`);
  const parentFunctions = parentNames.map(parent => `${name}.${parent}`);
  const self = "self";
  const variables = new Set(declared);
  try {
    kernel.declareDatatype({
      name: datatypeName, predicate: dataPredicate, parameters: [], setTheoreticEncoding: true,
      constructors: [{ name: constructorName, arity: fields.length, recursiveFields: [], parameterFields: [] }],
    });
    projections.forEach((projection, index) => kernel.defineStructuralFunction({
      name: projection, parameters: [self], datatype: datatypeName, decreasingParameter: 0,
      equations: [{ patterns: [ctor(constructorName, ...fieldNames.map(bind))], body: v(fieldNames[index]!) }],
    }));
  } catch (error) {
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  for (const symbol of [datatypeName, dataPredicate, constructorName, ...projections]) scope.resolution?.register(symbol, scope.moduleName);
  environment.signatures.set(constructorName, { kind: "function", parameters: fieldNames.map(field => ({ name: field, type: "Set" })) });
  for (const projection of projections) environment.signatures.set(projection, { kind: "function", parameters: [{ name: self, type: "Set" }] });

  // The typing of the parameters, `(R : Ring)`, and of the fields: a soft
  // type or a mixfix guard after the colon, read with every field and
  // parameter as a variable and the earlier guards in scope, exactly as
  // theorem binders are.
  const resolvedParameters = resolveBinderTypes(parameters, kernel, { ...scope, line: header.number }, header.number);
  const parameterTyping = binderAssumptions(resolvedParameters);
  const parameterScope: SurfaceScope = {
    ...scope, binderTypes: new Map(resolvedParameters.map(item => [item.name, item])), localFormulas: () => parameterTyping,
  };
  const resolvedFields: Binder[] = [];
  const outer = new Set(declared);
  for (const group of fieldGroups) {
    // A field typed by another field or a parameter, `zero : carrier`, is
    // a member of it: the ascription is the membership guard.
    const binders = group.binders.map(item => outer.has(item.type) ? { ...item, type: `∈ ${item.type}` } : item);
    const resolved = resolveBinderTypes(binders, kernel, {
      ...parameterScope, line: group.line.number,
      localFormulas: () => [...parameterTyping, ...binderAssumptions(resolvedFields)],
    }, group.line.number, [], outer);
    resolvedFields.push(...resolved);
  }
  const typing = binderAssumptions(resolvedFields);
  const fieldStructures = resolvedFields.map(item =>
    !item.guard && item.type !== "Set" && !item.typeArguments?.length &&
      [...environment.datatypes.values()].some(record => record.structure?.predicate === item.type) ? item.type : null);
  // The parents as values over the fields: the parent's constructor at the
  // child's fields and the fixed terms, `Group.mk(carrier, add, zero, neg)`.
  const parents = parentDrafts.map(draft => {
    const structure = draft.record.structure!;
    const args = structure.fields.map((_, index) => {
      const child = draft.map[index];
      if (child) return v(child);
      return parseTerm(draft.fixedTexts[index]!, kernel, variables, header.number, { ...parameterScope, line: header.number });
    });
    return { ...draft, structure, args, value: app(structure.constructor, ...args) };
  });
  // The laws, with the typing and the earlier laws in scope for the
  // notation they supply: `f : a ⟶ b` under an earlier `Category(C)`.
  const lawFormulas: Formula[] = [];
  const parentLaws = parents.map(parent => pred(parent.predicate, parent.value));
  const lawScope: SurfaceScope = {
    ...scope, binderTypes: new Map([...resolvedParameters, ...resolvedFields].map(item => [item.name, item])),
    localFormulas: () => [...parameterTyping, ...typing, ...parentLaws, ...lawFormulas],
  };
  for (const law of laws) {
    lawFormulas.push(parseFormula(law.text, kernel, variables, law.line.number, { ...lawScope, line: law.line.number }));
  }
  // The hypotheses over the fields, in the order of the conjuncts: the
  // typing of the parameters, the typing of the fields, the parents, the laws.
  const hypotheses = [...parameterTyping, ...typing, ...parentLaws, ...lawFormulas];
  for (const formula of hypotheses) {
    const bound = boundFormulaVariables(formula);
    const clash = declared.find(item => bound.has(item));
    if (clash) throw new SurfaceError(header.number, `a law of ${shortName(name)} binds ${clash}, which is also a field or parameter; rename the bound variable`);
  }

  // The parent values as functions of the structure value, `Ring.additive(self)`.
  const projected = new Map(fieldNames.map((field, index) => [field, app(projections[index]!, v(self))]));
  parents.forEach((parent, index) => {
    const symbol = parentFunctions[index]!;
    try {
      kernel.defineFunction(symbol, [self], substituteManyTerm(parent.value, projected));
    } catch (error) {
      throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
    }
    scope.resolution?.register(symbol, scope.moduleName);
    environment.signatures.set(symbol, { kind: "function", parameters: [{ name: self, type: "Set" }] });
  });

  // The predicate: the shape, then the typing, the parents, and the laws at
  // the projections.
  const parentConjuncts = parents.map((parent, index) => pred(parent.predicate, app(parentFunctions[index]!, v(self))));
  const projectedHypotheses = [
    ...parameterTyping, ...typing.map(formula => substituteManySurface(formula, projected)),
    ...parentConjuncts, ...lawFormulas.map(formula => substituteManySurface(formula, projected)),
  ];
  const conjuncts = [pred(dataPredicate, v(self)), ...projectedHypotheses];
  const body = conjuncts.slice(0, -1).reduceRight<Formula>((rest, item) => and(item, rest), conjuncts.at(-1)!);
  try {
    kernel.definePredicate(name, [self, ...parameterNames], body);
  } catch (error) {
    throw new SurfaceError(header.number, error instanceof Error ? error.message : String(error));
  }
  environment.signatures.set(name, { kind: "predicate", parameters: [{ name: self, type: "Set" }, ...parameters.map(item => ({ name: item.name, type: "Set" }))] });

  // The generated theorems, each a kernel proof from the datatype laws and
  // the projection equations.
  const fieldTerms = fieldNames.map(v);
  const made = app(constructorName, ...fieldTerms);
  const theorems: { name: string; statement: Formula; proof: Proof; parameters: Binder[]; requirementCount: number; instance?: true }[] = [];
  const fieldBinders = fieldNames.map(field => ({ name: field, type: "Set" }));
  const parameterBinders = parameterNames.map(parameter => ({ name: parameter, type: "Set" }));
  projections.forEach((projection, index) => theorems.push({
    name: `${constructorName}.${fieldNames[index]}`,
    statement: kernel.definitions.get(projection)!.properties.get("equation.0")!,
    proof: definition(projection, "equation.0"), parameters: fieldBinders, requirementCount: 0,
  }));
  theorems.push({
    name: `${constructorName}.data`,
    statement: foralls(fieldNames, pred(dataPredicate, made)),
    proof: fieldNames.reduceRight<Proof>((proof, field) => forallIntro(field, proof),
      at(definition(datatypeName, "constructor.mk"), ...fieldTerms)),
    parameters: fieldBinders, requirementCount: 0,
  });
  // Eta: a value of the structure is the constructor applied to its projections.
  {
    const cases = kernel.definitions.get(datatypeName)!.properties.get("cases")!;
    if (cases.tag !== "forall" || cases.body.tag !== "imp") throw new SurfaceError(header.number, "internal: malformed structure cases law");
    let existential = substituteFormula(cases.body.right, cases.variable, v(self));
    const instances: Formula[] = [];
    for (const field of fieldNames) {
      if (existential.tag !== "exists") throw new SurfaceError(header.number, "internal: malformed structure cases law");
      existential = substituteFormula(existential.body, existential.variable, v(field));
      instances.push(existential);
    }
    const witnessed = assume(existential);
    const components = projections.map(projection =>
      trans(congr(projection, witnessed), at(definition(projection, "equation.0"), ...fieldTerms)));
    let proof: Proof = trans(witnessed, symm(congr(constructorName, ...components)));
    const opened = impElim(at(definition(datatypeName, "cases"), v(self)), assume(pred(dataPredicate, v(self))));
    for (let index = fieldNames.length - 1; index >= 0; index -= 1) {
      proof = existsElim(index === 0 ? opened : assume(instances[index - 1]!), fieldNames[index]!, proof);
    }
    theorems.push({
      name: `${name}.eta`,
      statement: forall(self, imp(pred(dataPredicate, v(self)),
        eq(v(self), app(constructorName, ...projections.map(projection => app(projection, v(self))))))),
      proof: forallIntro(self, impIntro(pred(dataPredicate, v(self)), proof)),
      parameters: [{ name: self, type: "Set" }], requirementCount: 1,
    });
  }
  // Introduction: the typing, the parents, and the laws over the fields give
  // the predicate at the constructor; each hypothesis is rewritten field by
  // field to its projection of the constructed value, and a parent law to
  // the parent value of the constructed value.
  {
    const atConstructor = new Map(fieldNames.map((field, index) => [field, app(projections[index]!, made)]));
    const reserved = new Set([...declared, self, ...hypotheses.flatMap(formula => [...boundFormulaVariables(formula), ...freeFormulaVariables(formula)])]);
    let hole = "_x";
    while (reserved.has(hole)) hole = `_${hole}`;
    const parentStart = parameterTyping.length + typing.length;
    const rewritten = hypotheses.map((formula, position) => {
      let evidence: Proof = assume(formula);
      const free = freeFormulaVariables(formula);
      fieldNames.forEach((field, index) => {
        if (!free.has(field)) return;
        const assignment = new Map<string, Term>();
        for (let earlier = 0; earlier < index; earlier += 1) assignment.set(fieldNames[earlier]!, atConstructor.get(fieldNames[earlier]!)!);
        assignment.set(field, v(hole));
        const motive = substituteSimultaneously(formula, assignment, reserved);
        evidence = eqElim(at(definition(projections[index]!, "equation.0"), ...fieldTerms), hole, motive, evidence, true);
      });
      const parentIndex = position - parentStart;
      if (parentIndex >= 0 && parentIndex < parents.length) {
        const equation = at(definition(parentFunctions[parentIndex]!, "equation"), made);
        evidence = eqElim(equation, hole, pred(parents[parentIndex]!.predicate, v(hole)), evidence, true);
      }
      return evidence;
    });
    const shape = at(definition(datatypeName, "constructor.mk"), ...fieldTerms);
    const conjunction = [shape, ...rewritten].slice(0, -1).reduceRight<Proof>((rest, item) => andIntro(item, rest), [shape, ...rewritten].at(-1)!);
    const equivalence = at(definition(name, "equation"), made, ...parameterNames.map(v));
    const conclusion = pred(name, made, ...parameterNames.map(v));
    const proof = [...parameterNames, ...fieldNames].reduceRight<Proof>((inner, variable) => forallIntro(variable, inner),
      hypotheses.reduceRight<Proof>((inner, hypothesis) => impIntro(hypothesis, inner), impElim(iffElimRight(equivalence), conjunction)));
    theorems.push({
      name: `${name}.intro`,
      statement: foralls([...parameterNames, ...fieldNames], hypotheses.reduceRight<Formula>((rest, hypothesis) => imp(hypothesis, rest), conclusion)),
      proof, parameters: [...parameterBinders, ...fieldBinders], requirementCount: hypotheses.length,
    });
  }
  // The parents: the value as the parent's constructor at the projections,
  // each parent projection of it, the parent value of a constructed child,
  // the parent predicate as an instance of the child's, and the membership
  // of the shared carrier.
  parents.forEach((parent, index) => {
    const symbol = parentFunctions[index]!;
    const structure = parent.structure;
    const argsAtSelf = parent.args.map(argument => substituteManyTerm(argument, projected));
    theorems.push({
      name: `${symbol}.value`,
      statement: kernel.definitions.get(symbol)!.properties.get("equation")!,
      proof: definition(symbol, "equation"), parameters: [{ name: self, type: "Set" }], requirementCount: 0,
    });
    structure.projections.forEach((projection, position) => theorems.push({
      name: `${symbol}.${structure.fields[position]}`,
      statement: forall(self, eq(app(projection, app(symbol, v(self))), argsAtSelf[position]!)),
      proof: forallIntro(self, trans(congr(projection, at(definition(symbol, "equation"), v(self))),
        at(definition(projection, "equation.0"), ...argsAtSelf))),
      parameters: [{ name: self, type: "Set" }], requirementCount: 0,
    }));
    // `Ring.mk.additive`: the parent value of a constructed child, by the
    // projection equations under each argument.
    const atConstructed = (term: Term): Proof => {
      if (term.tag === "var") {
        const position = fieldNames.indexOf(term.name);
        return position < 0 ? refl(term) : at(definition(projections[position]!, "equation.0"), ...fieldTerms);
      }
      if (term.tag !== "app" || term.args.length === 0) return refl(term);
      return congr(term.fn, ...term.args.map(atConstructed));
    };
    theorems.push({
      name: `${constructorName}.${parent.name}`,
      statement: foralls(fieldNames, eq(app(symbol, made), parent.value)),
      proof: fieldNames.reduceRight<Proof>((proof, field) => forallIntro(field, proof),
        trans(at(definition(symbol, "equation"), made), congr(structure.constructor, ...parent.args.map(atConstructed)))),
      parameters: fieldBinders, requirementCount: 0,
    });
    {
      const hypothesis = pred(name, v(self), ...parameterNames.map(v));
      let conjunction: Proof = impElim(iffElimLeft(at(definition(name, "equation"), v(self), ...parameterNames.map(v))), assume(hypothesis));
      const position = 1 + parameterTyping.length + typing.length + index;
      for (let step = 0; step < position; step += 1) conjunction = andElimRight(conjunction);
      if (position < conjuncts.length - 1) conjunction = andElimLeft(conjunction);
      theorems.push({
        name: `${symbol}.${snakeCaseName(shortName(parent.predicate))}`,
        statement: foralls([self, ...parameterNames], imp(hypothesis, pred(parent.predicate, app(symbol, v(self))))),
        proof: [self, ...parameterNames].reduceRight<Proof>((inner, variable) => forallIntro(variable, inner), impIntro(hypothesis, conjunction)),
        parameters: [{ name: self, type: "Set" }, ...parameterBinders], requirementCount: 1, instance: true,
      });
    }
    const carrier = parent.map[0];
    if (carrier) {
      let element = "x";
      while (reservedNames.includes(element) || element === self) element = `_${element}`;
      const child = app(projections[fieldNames.indexOf(carrier)]!, v(self));
      const hypothesis = pred("in", v(element), child);
      let hole = "_h";
      while (reservedNames.includes(hole) || hole === self || hole === element) hole = `_${hole}`;
      theorems.push({
        name: `${symbol}.mem`,
        statement: forall(self, forall(element, imp(hypothesis, pred("in", v(element), app(structure.projections[0]!, app(symbol, v(self))))))),
        proof: forallIntro(self, forallIntro(element, impIntro(hypothesis,
          eqElim(at(theorem(`${symbol}.${structure.fields[0]}`), v(self)), hole, pred("in", v(element), v(hole)), assume(hypothesis), true)))),
        parameters: [{ name: self, type: "Set" }, { name: element, type: "Set" }], requirementCount: 1, instance: true,
      });
    }
  });
  theorems.push(...inheritedParentInstances(kernel, scope, name, parameterNames, parents.map((parent, index) => ({
    predicate: parent.predicate, structure: parent.structure, function: parentFunctions[index]!,
    fields: parent.structure.projections.map((_, position) => substituteManyTerm(parent.args[position]!, projected)),
  })), new Set(theorems.map(item => item.name))));
  for (const item of theorems) {
    try { kernel.addTheorem(item.name, item.statement, item.proof); }
    catch (error) { throw new SurfaceError(header.number, `structure ${shortName(name)}: ${error instanceof Error ? error.message : String(error)}`); }
    environment.signatures.set(item.name, { kind: "theorem", parameters: item.parameters, requirementCount: item.requirementCount });
    scope.resolution?.register(item.name, scope.moduleName);
    if (item.instance) registerInstanceDeclaration(kernel, item.name, scope);
  }
  const record: SurfaceDatatypeRecord = {
    name: datatypeName, predicate: dataPredicate, parameters: [],
    constructors: [{ name: constructorName, fields: fieldNames.map(field => ({ name: field, type: "Set" })) }],
    structure: {
      predicate: name, parameters: parameterNames, fields: fieldNames, projections, constructor: constructorName, fieldStructures,
      fieldTypes: fields.map(item => item.type),
      parents: parents.map((parent, index) => ({
        name: parent.name, predicate: parent.predicate, structure: parent.structure.predicate, function: parentFunctions[index]!,
        fields: parent.map,
      })),
    },
  };
  environment.datatypes.set(dataPredicate, record);
  environment.namespaces.add(name);
  registerStructureNotation(record);
  inheritParentNotations(kernel, scope, environment, record, parents.map(parent => parent.structure));
  return { definitions: [datatypeName, ...projections, ...parentFunctions, name], theorems: theorems.map(item => item.name) };
}

/**
 * The hypothesis notations of a parent whose fields keep their names apply
 * to the child: `*` via `Monoid(G) for G.carrier` becomes `*` via `Ring(R)
 * for R.carrier` when the ring's multiplication is still `mul`. A template
 * reads a parent projection of the pattern variable as the child's own
 * projection, and the bare pattern variable as the parent value; a form
 * that mentions a renamed or fixed field, or whose carrier is not a
 * projection of the child, is not inherited.
 */
export function inheritParentNotations(
  kernel: Kernel, scope: SurfaceScope, environment: SurfaceEnvironment, record: SurfaceDatatypeRecord,
  parentStructures: readonly SurfaceStructureRecord[],
): void {
  const structure = record.structure!;
  const self = "self";
  const cache = surfaceVisibilityCache(kernel, environment);
  const reachable = reachableImports(cache, environment, scope);
  const visible = environment.notations.filter(item => item.hypothesis && item.hypothesis.arity === 1 &&
    (item.module === undefined || item.module === scope.moduleName || reachable.has(item.module)));
  (structure.parents ?? []).forEach((parent, index) => {
    const parentStructure = parentStructures[index]!;
    for (const notation of visible) {
      const pattern = notation.hypothesis!;
      if (pattern.predicate !== parent.predicate) continue;
      const variable = pattern.names[0]!;
      const translate = (term: Term): Term | undefined => {
        if (term.tag === "var") return term.name === variable ? app(parent.function, v(self)) : term;
        if (term.tag !== "app") return term;
        if (term.args.length === 1 && term.args[0]!.tag === "var" && (term.args[0] as { name: string }).name === variable) {
          const position = parentStructure.projections.indexOf(term.fn);
          if (position >= 0) {
            const child = parent.fields[position];
            if (child !== parentStructure.fields[position]) return undefined;
            return app(structure.projections[structure.fields.indexOf(child)]!, v(self));
          }
        }
        const args = term.args.map(translate);
        return args.some(item => item === undefined) ? undefined : app(term.fn, ...(args as Term[]));
      };
      const output = pattern.output ? translate(pattern.output) : undefined;
      if (pattern.output && !output) continue;
      const carriers = pattern.carriers.map(translate);
      if (carriers.some(item => !item || item.tag !== "app" || !structure.projections.includes(item.fn))) continue;
      const fixed = pattern.fixed?.map(item => ({ target: item.target, template: translate(item.template) }));
      if (fixed?.some(item => !item.template)) continue;
      const hypothesis: HypothesisPattern = {
        ...pattern, predicate: structure.predicate, arity: 1 + structure.parameters.length,
        names: [self, ...structure.parameters], carriers: carriers as Term[],
        ...(output ? { output } : {}),
        ...(fixed ? { fixed: fixed as { target: number; template: Term }[] } : {}),
      };
      const same = environment.notations.some(item => item.token === notation.token && item.module === scope.moduleName &&
        item.fixity === notation.fixity && item.hypothesis && JSON.stringify(item.hypothesis) === JSON.stringify(hypothesis));
      if (same) continue;
      const inherited: SurfaceNotationRecord = { ...notation, hypothesis, module: scope.moduleName };
      environment.notations.push(inherited);
      registerNotationGuards(kernel, [inherited]);
    }
  });
}

/**
 * The instances of a parent that apply to the child, restated at the
 * child's own fields: `CommRing.parts`, `CommRing(R) → IsCommRing(R.carrier,
 * R.add, …)`, becomes `OrderedRing.ring.parts`, `OrderedRing(self) →
 * IsCommRing(self.carrier, self.add, …)`, so `ring`, `linarith`, and `with *`
 * find under the child what they find under the parent. An instance whose
 * one premise is the parent predicate, or a predicate it reaches through
 * one-variable instances such as `CommRing.to_ring`, is inherited when its
 * conclusion mentions the parent value only through projections. Each is a
 * kernel proof: the parent instance at the parent value, then the generated
 * equations that send each parent projection to the child's field. Nothing
 * is searched at proof time; the child simply carries these instances.
 */
export function inheritedParentInstances(
  kernel: Kernel, scope: SurfaceScope, name: string, parameterNames: readonly string[],
  parents: readonly { readonly predicate: string; readonly structure: SurfaceStructureRecord; readonly function: string; readonly fields: readonly Term[] }[],
  taken: ReadonlySet<string>,
): { name: string; statement: Formula; proof: Proof; parameters: Binder[]; requirementCount: number; instance: true }[] {
  const self = "self";
  const hypothesis = pred(name, v(self), ...parameterNames.map(v));
  const instances = [...visibleInstanceNames(kernel, scope)];
  // An instance `∀ R, ∀ x…, A₁ → … → Aₙ → C` with one premise Q(R) on its
  // first variable alone: the variables after it, the premises, which one
  // is Q(R), and C. `Ring.add_mem` is `∀ R, ∀ x y ∈ R.carrier, Ring(R) →
  // R.add(x, y) ∈ R.carrier`.
  const shapes = new Map<string, { variable: string; rest: readonly string[]; premise: string; position: number;
    antecedents: readonly Formula[]; conclusion: Formula }>();
  for (const instance of instances) {
    let statement = kernel.theorems.get(instance);
    if (!statement || statement.tag !== "forall") continue;
    const variable = statement.variable;
    const rest: string[] = [];
    statement = statement.body;
    while (statement.tag === "forall") { rest.push(statement.variable); statement = statement.body; }
    if (rest.includes(self) || rest.some(item => parameterNames.includes(item))) continue;
    const antecedents: Formula[] = [];
    while (statement.tag === "imp") { antecedents.push(statement.left); statement = statement.right; }
    const position = antecedents.findIndex(item => item.tag === "pred" && item.args.length === 1 && termEquals(item.args[0]!, v(variable)));
    if (position < 0) continue;
    shapes.set(instance, { variable, rest, premise: (antecedents[position] as { pred: string }).pred, position, antecedents, conclusion: statement });
  }
  const result: ReturnType<typeof inheritedParentInstances> = [];
  const names = new Set(taken);
  const statements: Formula[] = [];
  parents.forEach(parent => {
    const value = app(parent.function, v(self));
    // The predicates the parent fact reaches at the parent value, each with
    // its proof from the child hypothesis, by one-variable instances.
    const reached = new Map<string, Proof>([[parent.predicate, impElim(
      at(theorem(`${parent.function}.${snakeCaseName(shortName(parent.predicate))}`), v(self), ...parameterNames.map(v)),
      assume(hypothesis))]]);
    const queue = [parent.predicate];
    while (queue.length && reached.size < 16) {
      const current = queue.shift()!;
      for (const [instance, shape] of shapes) {
        const conclusion = shape.conclusion;
        if (shape.premise !== current || shape.rest.length || shape.antecedents.length !== 1 || conclusion.tag !== "pred" || conclusion.args.length !== 1 ||
            !termEquals(conclusion.args[0]!, v(shape.variable)) || reached.has(conclusion.pred)) continue;
        reached.set(conclusion.pred, impElim(at(theorem(instance), value), reached.get(current)!));
        queue.push(conclusion.pred);
      }
    }
    for (const [instance, shape] of shapes) {
      const premise = reached.get(shape.premise);
      if (!premise) continue;
      // The other premises stay premises; the structure premise is
      // discharged from the child hypothesis.
      const antecedents = shape.antecedents.map(item => substituteFormula(item, shape.variable, value));
      const applied = antecedents.reduce<Proof>((proof, item, index) =>
        impElim(proof, index === shape.position ? premise : assume(item)), at(theorem(instance), value, ...shape.rest.map(v)));
      const others = antecedents.filter((_, index) => index !== shape.position);
      let conclusion = others.reduceRight<Formula>((body, item) => imp(item, body), substituteFormula(shape.conclusion, shape.variable, value));
      let proof = others.reduceRight<Proof>((body, item) => impIntro(item, body), applied);
      parent.structure.projections.forEach((projection, position) => {
        const source = app(projection, value);
        const target = parent.fields[position]!;
        const hole = freshSurfaceVariable("_field", new Set([...freeFormulaVariables(conclusion), ...boundFormulaVariables(conclusion), self, ...parameterNames]));
        const motive = replaceFormulaSubterm(conclusion, source, v(hole));
        if (formulaEquals(motive, conclusion)) return;
        proof = eqElim(at(theorem(`${parent.function}.${parent.structure.fields[position]}`), v(self)), hole, motive, proof);
        conclusion = substituteFormula(motive, hole, target);
      });
      if (formulaMentionsFunction(conclusion, parent.function)) continue;
      if (statements.some(item => formulaEquals(item, conclusion))) continue;
      statements.push(conclusion);
      // Named after the instance's owner and its own name, so the name does
      // not depend on the order instances were declared: CommRing.parts
      // gives OrderedRing.ring.comm_ring_parts.
      // An instance generated for a parent, such as the inherited
      // OrderedRing.ring.ring_add_mem, already carries its owner in its last
      // segment, and its owner, OrderedRing.ring, is a parent function; it
      // keeps that segment: OrderedField.oring.ring_add_mem.
      const segments = instance.split(".");
      const owner = segments.slice(0, -1).join(".");
      const generated = kernel.definitions.has(owner) && kernel.definitions.get(owner)!.kind !== "predicate" && segments.length > 2 &&
        kernel.predicates.has(segments.slice(0, -2).join("."));
      const local = `${parent.function}.${generated ? segments.at(-1) : `${snakeCaseName(segments.at(-2) ?? "")}_${segments.at(-1)}`}`;
      if (names.has(local) || kernel.theorems.has(local)) continue;
      names.add(local);
      result.push({
        name: local,
        statement: foralls([self, ...parameterNames, ...shape.rest], imp(hypothesis, conclusion)),
        proof: [self, ...parameterNames, ...shape.rest].reduceRight<Proof>((inner, variable) => forallIntro(variable, inner), impIntro(hypothesis, proof)),
        parameters: [self, ...parameterNames, ...shape.rest].map(name => ({ name, type: "Set" })),
        requirementCount: shape.antecedents.length, instance: true,
      });
    }
  });
  return result;
}

/**
 * The field equations of a named structure value. A definition whose body is
 * a structure's constructor, `def powersetLattice (X : Set) : Set :=
 * Order.mk(𝒫(X), powersetOrder(X))`, gets one theorem per field,
 * `powersetLattice.points : ∀ X, points(powersetLattice(X)) = 𝒫(X)`, proved
 * from the definition's equation and the constructor's projection law, so
 * `rw powersetLattice.points` reaches the field without unfolding the
 * definition. They are not default `simp` rules: unfolding every named
 * structure would unbundle it wherever it occurs, as `complexRing` into
 * `complexAdd` and `complexMul`, under `ring` and goal matching. A name
 * already taken, or one the module declares a theorem under, such as the
 * value law `identityFunctor.obj : obj(identityFunctor(C))(a) = a`, is left
 * to that declaration.
 */
export function structureValueEquations(
  kernel: Kernel, environment: SurfaceEnvironment, scope: SurfaceScope, name: string, line: SourceLine,
  declared: ReadonlySet<string>,
): string[] {
  const record = kernel.definitions.get(name);
  let equation = record?.properties.get("equation");
  if (!equation) return [];
  const parameters: string[] = [];
  while (equation.tag === "forall") { parameters.push(equation.variable); equation = equation.body; }
  if (equation.tag !== "eq" || equation.right.tag !== "app") return [];
  const made = equation.right;
  const structure = [...environment.datatypes.values()].find(item => item.structure?.constructor === made.fn)?.structure;
  if (!structure || structure.projections.length !== made.args.length) return [];
  const value = equation.left;
  const result: string[] = [];
  structure.projections.forEach((projection, index) => {
    const theoremName = `${name}.${structure.fields[index]}`;
    if (kernel.theorems.has(theoremName) || kernel.definitions.has(theoremName) || kernel.functions.has(theoremName)) return;
    if ([...declared].some(written => theoremName === written || theoremName.endsWith(`.${written}`))) return;
    const statement = foralls(parameters, eq(app(projection, value), made.args[index]!));
    const proof = parameters.reduceRight<Proof>((inner, variable) => forallIntro(variable, inner), trans(
      congr(projection, at(definition(name, "equation"), ...parameters.map(v))),
      at(definition(projection, "equation.0"), ...made.args),
    ));
    try { kernel.addTheorem(theoremName, statement, proof); }
    catch (error) { throw new SurfaceError(line.number, `the field equation ${shortName(theoremName)}: ${error instanceof Error ? error.message : String(error)}`); }
    environment.signatures.set(theoremName, {
      kind: "theorem", parameters: parameters.map(parameter => ({ name: parameter, type: "Set" })), requirementCount: 0,
    });
    scope.resolution?.register(theoremName, scope.moduleName);
    result.push(theoremName);
  });
  return result;
}

/** The theorem and instance names a module's source declares, as written. */
export function declaredTheoremNames(source: string): ReadonlySet<string> {
  return new Set([...source.matchAll(/^[ \t]*(?:theorem|lemma|instance)\s+([^\s(]+)/gmu)].map(match => match[1]!));
}

/** The operation graphs a formula applies with `call2`, such as `R.add` in `call2(R.add, x, y)`. */
export function goalOperationGraphs(formula: Formula): Term[] {
  const found: Term[] = [];
  const visit = (term: Term): void => {
    if (term.tag !== "app") return;
    if (term.fn.endsWith(".Algebra.call2") && term.args[0] && !found.some(item => termEquals(item, term.args[0]!))) found.push(term.args[0]);
    term.args.forEach(visit);
  };
  const walk = (current: Formula): void => {
    switch (current.tag) {
      case "bottom": return;
      case "eq": visit(current.left); visit(current.right); return;
      case "pred": current.args.forEach(visit); return;
      case "imp": case "and": case "or": case "iff": walk(current.left); walk(current.right); return;
      case "forall": case "exists": walk(current.body); return;
    }
  };
  walk(formula);
  return found;
}

export function formulaMentionsFunction(formula: Formula, fn: string): boolean {
  const inTerm = (term: Term): boolean => term.tag === "app" && (term.fn === fn || term.args.some(inTerm));
  switch (formula.tag) {
    case "bottom": return false;
    case "eq": return inTerm(formula.left) || inTerm(formula.right);
    case "pred": return formula.args.some(inTerm);
    case "imp": case "and": case "or": case "iff": return formulaMentionsFunction(formula.left, fn) || formulaMentionsFunction(formula.right, fn);
    case "forall": case "exists": return formulaMentionsFunction(formula.body, fn);
  }
}

/** The variables a formula binds anywhere. */
export function boundFormulaVariables(formula: Formula, into = new Set<string>()): Set<string> {
  switch (formula.tag) {
    case "bottom": case "eq": case "pred": return into;
    case "imp": case "and": case "or": case "iff":
      boundFormulaVariables(formula.left, into);
      return boundFormulaVariables(formula.right, into);
    case "forall": case "exists":
      into.add(formula.variable);
      return boundFormulaVariables(formula.body, into);
  }
}

/** Replace several free variables at once; the replacements may mention the variables replaced. */
export function substituteSimultaneously(formula: Formula, assignment: ReadonlyMap<string, Term>, reserved: ReadonlySet<string>): Formula {
  const temporaries = new Map<string, string>();
  let result = formula;
  for (const variable of assignment.keys()) {
    let temporary = `_${variable}`;
    while (reserved.has(temporary) || temporaries.has(temporary)) temporary = `_${temporary}`;
    temporaries.set(variable, temporary);
    result = substituteFormula(result, variable, v(temporary));
  }
  for (const [variable, value] of assignment) result = substituteFormula(result, temporaries.get(variable)!, value);
  return result;
}

/** Make the members of a structure print as `C.obj`, `Category.mk(…)`, and `Category.Data(C)`. */
export function registerStructureNotation(record: SurfaceDatatypeRecord): void {
  const structure = record.structure;
  if (!structure) return;
  registerStructureMember(record.predicate, { structure: structure.predicate, member: "Data", role: "data" });
  registerStructureMember(structure.constructor, { structure: structure.predicate, member: "mk", role: "constructor" });
  structure.fields.forEach((field, index) =>
    registerStructureMember(structure.projections[index]!, { structure: structure.predicate, member: field, role: "projection" }));
  for (const parent of structure.parents ?? []) {
    registerStructureMember(parent.function, { structure: structure.predicate, member: parent.name, role: "parent" });
  }
}

/** Whether `field` names a field or a parent of the structure, either written `C.field`. */
export function structureHasMember(record: SurfaceDatatypeRecord, field: string): boolean {
  return record.structure!.fields.includes(field) || (record.structure!.parents ?? []).some(parent => parent.name === field);
}

/** The structures declared in modules this scope can see. */
export function visibleStructures(kernel: Kernel, scope: SurfaceScope): SurfaceDatatypeRecord[] {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return [];
  return [...environment.datatypes.values()].filter(item => item.structure && visibleDeclaration(item.name, scope));
}

/** The structure record whose predicate or data predicate is `predicate`. */
export function structureOfPredicate(kernel: Kernel, predicate: string): SurfaceDatatypeRecord | undefined {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return undefined;
  return [...environment.datatypes.values()].find(item => item.structure &&
    (item.structure.predicate === predicate || item.predicate === predicate));
}

/** The projection record declaring a function symbol, if it is one. */
export function projectionOf(kernel: Kernel, symbol: string): { readonly record: SurfaceDatatypeRecord; readonly index: number } | undefined {
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return undefined;
  for (const record of environment.datatypes.values()) {
    const index = record.structure?.projections.indexOf(symbol) ?? -1;
    if (index >= 0) return { record, index };
  }
  return undefined;
}

/**
 * `C.obj`, and `obj(C)` when no declared function answers to `obj`: the
 * projection of the one visible structure with that field, or, among
 * several, of the structure a hypothesis in scope gives the receiver, the
 * structure a soft-typed field names when the receiver is itself a
 * projection, or the result type of the receiver's head. Otherwise the
 * error names the qualified spellings.
 */
export function structureProjection(
  kernel: Kernel, scope: SurfaceScope, field: string, receiver: Term, line: number,
): Term | undefined {
  const candidates = visibleStructures(kernel, scope).filter(item => structureHasMember(item, field));
  if (candidates.length === 0) return undefined;
  const chosen = candidates.length === 1 ? candidates[0]! : selectStructureForReceiver(kernel, scope, receiver, candidates);
  if (!chosen) {
    const spellings = candidates.map(item => `${shortName(item.structure!.predicate)}.${field}(${formatTerm(receiver)})`);
    throw new SurfaceError(line, `ambiguous projection ${field} of ${formatTerm(receiver)}; no hypothesis in scope says which structure ${formatTerm(receiver)} is; write ${spellings.join(" or ")}`);
  }
  const parent = (chosen.structure!.parents ?? []).find(item => item.name === field);
  if (parent) return app(parent.function, receiver);
  return app(chosen.structure!.projections[chosen.structure!.fields.indexOf(field)]!, receiver);
}

export const receiverParameterCache = new WeakMap<Kernel, Map<string, ReadonlyMap<number, string>>>();

/**
 * The parameters a declared symbol treats as values of a structure: those
 * its defining properties apply the structure's projections or predicate to,
 * or pass to a symbol that does. `hom(C, a, b)` treats `C` as a category, and
 * so does `IsProduct(C, a, b, p, p1, p2)` through `hom`. A parameter used
 * as two structures is left out.
 */
export function receiverParameters(kernel: Kernel, symbol: string, visiting = new Set<string>()): ReadonlyMap<number, string> {
  let cache = receiverParameterCache.get(kernel);
  if (!cache) { cache = new Map(); receiverParameterCache.set(kernel, cache); }
  const known = cache.get(symbol);
  if (known) return known;
  const result = new Map<number, string>();
  const projection = projectionOf(kernel, symbol);
  if (projection) { result.set(0, projection.record.structure!.predicate); cache.set(symbol, result); return result; }
  const structure = structureOfPredicate(kernel, symbol);
  if (structure) { result.set(0, structure.structure!.predicate); cache.set(symbol, result); return result; }
  const record = kernel.definitions.get(symbol);
  if (!record || record.parameters.length === 0 || visiting.has(symbol)) return result;
  visiting.add(symbol);
  const mark = (argument: Term, structureName: string): void => {
    if (argument.tag !== "var") return;
    const index = record.parameters.indexOf(argument.name);
    if (index < 0) return;
    const previous = result.get(index);
    if (previous === undefined) result.set(index, structureName);
    else if (previous !== structureName) result.set(index, "");
  };
  const visitApplication = (applied: string, args: readonly Term[]): void => {
    if (applied === symbol) return;
    for (const [index, structureName] of receiverParameters(kernel, applied, visiting)) {
      if (structureName && args[index]) mark(args[index]!, structureName);
    }
  };
  const visitTerm = (term: Term): void => {
    if (term.tag !== "app") return;
    visitApplication(term.fn, term.args);
    term.args.forEach(visitTerm);
  };
  const visitFormula = (formula: Formula): void => {
    switch (formula.tag) {
      case "bottom": return;
      case "eq": visitTerm(formula.left); visitTerm(formula.right); return;
      case "pred": visitApplication(formula.pred, formula.args); formula.args.forEach(visitTerm); return;
      case "imp": case "and": case "or": case "iff": visitFormula(formula.left); visitFormula(formula.right); return;
      case "forall": case "exists": visitFormula(formula.body); return;
    }
  };
  for (const property of record.properties.values()) visitFormula(property);
  visiting.delete(symbol);
  cache.set(symbol, result);
  return result;
}

/** The head symbol of a plain definition's body, `Functor.mk` for `identityFunctor(C) := Functor.mk(…)`. */
export function definitionHeadSymbol(kernel: Kernel, symbol: string): string | undefined {
  let head = symbol;
  for (let depth = 0; depth < 16; depth += 1) {
    const record = kernel.definitions.get(head);
    if (record?.kind !== "function") return head === symbol ? undefined : head;
    let equation = record.properties.get("equation");
    while (equation?.tag === "forall") equation = equation.body;
    if (equation?.tag !== "eq" || equation.right.tag !== "app") return head === symbol ? undefined : head;
    head = equation.right.fn;
  }
  return head;
}

/** The field names of the ring structure, in order. */
export const RING_STRUCTURE_FIELDS = ["carrier", "add", "zero", "neg", "mul", "one"] as const;

/**
 * The ring scope a bundled hypothesis supplies for a variable: under
 * `CommRing(R)`, or any fact whose definition applies the ring structure's
 * projections to `R`, the name `R` before `[` is the scope
 * `(R.carrier, R.add, R.zero, R.neg, R.mul, R.one)`, so `R[0]`, `R[1]`, and
 * `R[2 * x]` are the ring's own constants and numerals.
 */
export function bundledRingScope(kernel: Kernel, scope: SurfaceScope, name: string, variables: ReadonlySet<string>): RingNotation | undefined {
  const record = visibleStructures(kernel, scope).find(item => item.structure!.fields.length === RING_STRUCTURE_FIELDS.length &&
    RING_STRUCTURE_FIELDS.every((field, index) => item.structure!.fields[index] === field));
  if (!record) return undefined;
  const structure = record.structure!;
  // A variable under a local hypothesis, or a declared constant such as
  // `integerRing` under a closed instance `CommRing(integerRing)`.
  const constant = variables.has(name) ? undefined : resolveOptional(name, scope, candidate => kernel.functions.get(candidate) === 0);
  if (!variables.has(name) && !constant) return undefined;
  const receiver = constant ? app(constant) : v(name);
  const facts = constant ? closedInstanceFacts(kernel, scope)
    : [...expandedLocalFormulas(kernel, scope), ...binderAssumptions([...(scope.binderTypes?.values() ?? [])])];
  const supplied = facts.some(fact => fact.tag === "pred" && fact.args.some((argument, index) =>
    termEquals(argument, receiver) &&
    (fact.pred === structure.predicate || fact.pred === record.predicate ? index === 0
      : receiverParameters(kernel, fact.pred).get(index) === structure.predicate)));
  if (!supplied) return undefined;
  const call1 = resolveOptional("apply", scope, candidate => kernel.functions.get(candidate) === 2);
  const call2 = resolveOptional("call2", scope, candidate => kernel.functions.get(candidate) === 3);
  if (!call1 || !call2) return undefined;
  const [carrier, add, zero, neg, mul, one] = structure.projections.map(projection => app(projection, receiver)) as [Term, Term, Term, Term, Term, Term];
  return { name, carrier, add, zero, neg, mul, one, call1, call2 };
}

/**
 * The ring scope of a term built by the ring constructor, or by a
 * definition whose body is one, `polynomialRing(R, I)[2]`, or of a
 * projection, `Algebra.ring(A)[2]`, when a hypothesis, a local fact, or an
 * instance supplies its ring structure under the facts in scope.
 */
export function bundledRingScopeOfTerm(kernel: Kernel, scope: SurfaceScope, term: Term): RingNotation | undefined {
  const isRing = (item: SurfaceDatatypeRecord): boolean => item.structure!.fields.length === RING_STRUCTURE_FIELDS.length &&
    RING_STRUCTURE_FIELDS.every((field, index) => item.structure!.fields[index] === field);
  const value = structureValueOf(kernel, scope, term);
  const record = value ? (isRing(value) ? value : undefined)
    : structureProjectionTerm(kernel, scope, term) ? visibleStructures(kernel, scope).find(isRing) : undefined;
  if (!record) return undefined;
  const structure = record.structure!;
  const local = expandedLocalFormulas(kernel, scope);
  const facts = [...local, ...structureFactsOfTerm(kernel, scope, term, local)];
  const supplied = facts.some(fact => fact.tag === "pred" && fact.args.some((argument, index) =>
    termEquals(argument, term) &&
    (fact.pred === structure.predicate || fact.pred === record.predicate ? index === 0
      : receiverParameters(kernel, fact.pred).get(index) === structure.predicate)));
  if (!supplied) return undefined;
  const call1 = resolveOptional("apply", scope, candidate => kernel.functions.get(candidate) === 2);
  const call2 = resolveOptional("call2", scope, candidate => kernel.functions.get(candidate) === 3);
  if (!call1 || !call2) return undefined;
  const [carrier, add, zero, neg, mul, one] = structure.projections.map(projection => app(projection, term)) as [Term, Term, Term, Term, Term, Term];
  return { name: formatTerm(term), carrier, add, zero, neg, mul, one, call1, call2 };
}

export interface ReceiverUses {
  /** The fields written on the receiver, `R.carrier`. */
  readonly fields: ReadonlySet<string>;
  /** The applications the receiver is an argument of, `quotientRing(R, I)` as `quotientRing` at 0. */
  readonly applications: readonly { readonly symbol: string; readonly index: number }[];
}

export const receiverUsesCache = new WeakMap<readonly SourceLine[], ReadonlyMap<string, ReceiverUses>>();

/**
 * How a declaration's text uses each dotted receiver: the fields written on
 * it, `R.carrier` and `R.mul` giving `R ↦ {carrier, mul}`, and the
 * applications it is an argument of, `quotientRing(R, I)`.
 */
export function dottedFieldsOf(block: readonly SourceLine[]): ReadonlyMap<string, ReceiverUses> {
  const cached = receiverUsesCache.get(block);
  if (cached) return cached;
  const fields = new Map<string, Set<string>>();
  const applications = new Map<string, { symbol: string; index: number }[]>();
  const text = block.map(line => line.text).join("\n");
  for (const match of text.matchAll(/(?<![\p{L}\p{M}\p{N}_.'])([\p{L}_][\p{L}\p{M}\p{N}_']*)\.([\p{L}_][\p{L}\p{M}\p{N}_']*)/gu)) {
    let set = fields.get(match[1]!);
    if (!set) { set = new Set(); fields.set(match[1]!, set); }
    set.add(match[2]!);
  }
  for (const match of text.matchAll(/(?<![\p{L}\p{M}\p{N}_'])([\p{L}_][\p{L}\p{M}\p{N}_.']*)\(/gu)) {
    const open = match.index! + match[0].length - 1;
    let depth = 0;
    let close = -1;
    for (let cursor = open; cursor < text.length; cursor += 1) {
      if (text[cursor] === "(") depth += 1;
      else if (text[cursor] === ")") { depth -= 1; if (depth === 0) { close = cursor; break; } }
    }
    if (close < 0) continue;
    splitTopLevel(text.slice(open + 1, close), ",").forEach((argument, index) => {
      const name = argument.trim();
      if (!SIMPLE_IDENTIFIER.test(name)) return;
      let list = applications.get(name);
      if (!list) { list = []; applications.set(name, list); }
      list.push({ symbol: match[1]!, index });
    });
  }
  const result = new Map<string, ReceiverUses>();
  for (const name of new Set([...fields.keys(), ...applications.keys()])) {
    result.set(name, { fields: fields.get(name) ?? new Set(), applications: applications.get(name) ?? [] });
  }
  receiverUsesCache.set(block, result);
  return result;
}

export function selectStructureForReceiver(
  kernel: Kernel, scope: SurfaceScope, receiver: Term, candidates: readonly SurfaceDatatypeRecord[],
): SurfaceDatatypeRecord | undefined {
  const facts = [...expandedLocalFormulas(kernel, scope), ...binderAssumptions([...(scope.binderTypes?.values() ?? [])])];
  const byHypothesis = candidates.filter(item => facts.some(fact => fact.tag === "pred" && fact.args.length > 0 &&
    (fact.pred === item.structure!.predicate || fact.pred === item.predicate) && termEquals(fact.args[0]!, receiver)));
  if (byHypothesis.length === 1) return byHypothesis[0];
  // A fact that already applies a structure's projections to the receiver,
  // directly or through a definition, as IsProduct(C, …) does to C.
  const used = new Set<string>();
  const visitApplication = (symbol: string, args: readonly Term[]): void => {
    for (const [index, structure] of receiverParameters(kernel, symbol)) {
      if (structure && args[index] && termEquals(args[index]!, receiver)) used.add(structure);
    }
  };
  const visitTerm = (term: Term): void => {
    if (term.tag !== "app") return;
    visitApplication(term.fn, term.args);
    term.args.forEach(visitTerm);
  };
  const visitFormula = (formula: Formula): void => {
    switch (formula.tag) {
      case "bottom": return;
      case "eq": visitTerm(formula.left); visitTerm(formula.right); return;
      case "pred": visitApplication(formula.pred, formula.args); formula.args.forEach(visitTerm); return;
      case "imp": case "and": case "or": case "iff": visitFormula(formula.left); visitFormula(formula.right); return;
      case "forall": case "exists": visitFormula(formula.body); return;
    }
  };
  facts.forEach(visitFormula);
  const byUsage = candidates.filter(item => used.has(item.structure!.predicate));
  if (byUsage.length === 1) return byUsage[0];
  if (receiver.tag === "var") {
    // The declaration's own text decides when it leaves one candidate: the
    // fields written on the receiver, `R.carrier` beside `R.add` and
    // `R.mul` is the ring's since no group has `add`, and the symbols the
    // receiver is passed to, `quotientRing(R, I)` treating `R` as a ring.
    const written = scope.dottedFields?.get(receiver.name);
    if (!written) return undefined;
    const byFields = candidates.filter(item => [...written.fields].every(field => structureHasMember(item, field)));
    if (byFields.length === 1) return byFields[0];
    const passed = new Set<string>();
    for (const application of written.applications) {
      const symbol = resolveOptional(surfaceSymbol(application.symbol), scope, candidate => kernel.definitions.has(candidate));
      const structure = symbol ? receiverParameters(kernel, symbol).get(application.index) : undefined;
      if (structure) passed.add(structure);
    }
    const byPassing = byFields.filter(item => passed.has(item.structure!.predicate));
    return byPassing.length === 1 ? byPassing[0] : undefined;
  }
  if (receiver.tag !== "app") return undefined;
  // A receiver built by the constructor, or by a definition whose body is
  // the constructor applied, as `identityFunctor(C) := Functor.mk(…)`.
  const head = definitionHeadSymbol(kernel, receiver.fn) ?? receiver.fn;
  const constructed = candidates.filter(item => item.structure!.constructor === head);
  if (constructed.length === 1) return constructed[0];
  const projection = receiver.args.length === 1 ? projectionOf(kernel, receiver.fn) : undefined;
  const declaredType = projection
    ? projection.record.structure!.fieldStructures[projection.index] ?? undefined
    : surfaceEnvironments.get(kernel)?.signatures.get(receiver.fn)?.resultType;
  if (!declaredType) return undefined;
  const byType = candidates.filter(item => item.structure!.predicate === declaredType);
  return byType.length === 1 ? byType[0] : undefined;
}

export function userTacticInvocation(
  kernel: Kernel, text: string, scope: SurfaceScope,
): { readonly tactic: SurfaceTacticRecord; readonly arguments: readonly string[]; readonly at?: string } | undefined {
  // `ring_additive at abelian`: a declared tactic applied at a hypothesis.
  const match = /^([^\s(]+)(?:\((.*)\))?(?:\s+at\s+(\S.*))?$/u.exec(text.trim());
  if (!match) return undefined;
  const environment = surfaceEnvironments.get(kernel);
  if (!environment) return undefined;
  const name = resolveOptional(match[1]!, scope, candidate => environment.tactics.some(item => item.name === candidate));
  if (!name) return undefined;
  const tactic = environment.tactics.find(item => item.name === name)!;
  const arguments_ = match[2]?.trim() ? splitTopLevel(match[2]!, ",").map(item => item.trim()) : [];
  return { tactic, arguments: arguments_, ...(match[3] ? { at: match[3].trim() } : {}) };
}

export function isUserTacticInvocation(kernel: Kernel, text: string, scope: SurfaceScope): boolean {
  return userTacticInvocation(kernel, text, scope) !== undefined;
}

export function expandUserTactic(kernel: Kernel, text: string, scope: SurfaceScope, line: number): string {
  let result = text;
  const seen = new Set<string>();
  for (let depth = 0; depth < 32; depth += 1) {
    const invocation = userTacticInvocation(kernel, result, scope);
    if (!invocation) return result;
    if (seen.has(invocation.tactic.name)) throw new SurfaceError(line, `recursive tactic expansion involving ${invocation.tactic.name}`);
    seen.add(invocation.tactic.name);
    if (invocation.arguments.length !== invocation.tactic.parameters.length) {
      throw new SurfaceError(line, `tactic ${invocation.tactic.name} expects ${invocation.tactic.parameters.length} arguments`);
    }
    result = invocation.tactic.body;
    invocation.tactic.parameters.forEach((parameter, index) => {
      result = result.replaceAll(`$${parameter}`, invocation.arguments[index]!);
    });
    if (invocation.at) result = `${result} at ${invocation.at}`;
  }
  throw new SurfaceError(line, "tactic expansion limit exceeded");
}
