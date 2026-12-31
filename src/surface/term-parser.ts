// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import { parseTermSyntax, TermSyntaxError, type TermGrammar, type TermSyntax } from "./term-syntax.ts";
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
import { SurfaceError, codedError } from "./errors.ts";
import type { SurfaceNotationRecord, SurfaceScope } from "./types.ts";
import { annotationsFor, bareRingNumerals, listLiteralCarriers, notationResultTypes, surfaceEnvironments, surfaceState } from "./state.ts";
import { QUALIFIED_IDENTIFIER, SIMPLE_IDENTIFIER, surfaceSymbol } from "./syntax.ts";
import { bundledRingScope, bundledRingScopeOfTerm, projectionOf, structureHasMember, structureProjection, visibleStructures } from "./structures.ts";
import { expandScopedArguments, scopedNotationFor } from "./notation.ts";
import { BINDER_BODY_PRECEDENCE, patternAliasApplication } from "./notation-forms.ts";
import { shortName } from "./theorems.ts";
import { notationIsTyped, notationOperandTypes, notationTypeLabel, resolveExisting, resolveOptional, visibleInfixNotationGroups } from "./resolution.ts";
import { boundedCarrierType, structureConstant } from "./binders.ts";
import type { ImplicitOverride, Token } from "./formula-parser.ts";
import { QUOTIENT_NAT, elaborateApplicationArguments, matchImplicitTerm, membershipPlacements, missingNumeralAdvice, naturalizeRingNumerals, placementSorts, rejectAnnotatedArguments, rejectAnnotationAgainstOperand, rejectConflictingMembership, requiredTypedNumeral, ringNatSymbol, ringNumeral, sortOrigin, structureNumeral, termHasType, termTypeNames, typedNumeral } from "./sorts.ts";
import { ANNOTATION_SORTS, ANNOTATION_TYPE_NAMES, annotationLabel, annotationSorts, functionNotationApplication, nearestFunctionName, registeredApplication, selectHypothesisOperation, selectRing, selectStructureOperation, sumStructure, typedOperandsOutsideHypothesis } from "./hypothesis-notation.ts";
import { conditionalTerm } from "./positivity.ts";
import { liftSeparation } from "../separation.ts";
import { parseFormula } from "./formula-parser.ts";

export function parseTerm(
  text: string, kernel: Kernel, variables: ReadonlySet<string>, line: number, scope: SurfaceScope, expectedSort?: string,
): Term {
  const conditional = conditionalTerm(text, kernel, variables, line, scope);
  if (conditional) return conditional;
  // Each set-builder {x ∈ A | P} stands as one placeholder name while the
  // term around it is read; its condition is a formula, read on its own.
  text = setBuilderPlaceholders(text);
  // The index of a big operator is a natural number in its body: its sort
  // and the fact Nat(k) are in scope while the body is read.
  const boundTypes = new Map(scope.binderTypes ?? []);
  const boundFacts: Formula[] = [];
  const outerFormulas = scope.localFormulas;
  scope = { ...scope, binderTypes: boundTypes, localFormulas: () => [...(outerFormulas?.() ?? []), ...boundFacts] };
  const baseGroups = visibleInfixNotationGroups(kernel, scope, line, "function");
  const basePrefixes = visibleInfixNotationGroups(kernel, scope, line, "function", "prefix");
  const postfixGroups = visibleInfixNotationGroups(kernel, scope, line, "function", "postfix");
  const constantGroups = visibleInfixNotationGroups(kernel, scope, line, "function", "constant");
  const aliasGroups = visibleInfixNotationGroups(kernel, scope, line, "function", "alias");
  const notationGroups = scope.rings?.length ? new Map(baseGroups) : baseGroups;
  const prefixGroups = scope.rings?.length ? new Map(basePrefixes) : basePrefixes;
  if (scope.rings?.length) {
    for (const [token, precedence] of [["+", 65], ["-", 65], ["*", 70]] as const)
      (notationGroups as Map<string, readonly SurfaceNotationRecord[]>).set(token, [{ token, precedence, associativity: "left", kind: "function", reversed: false, target: "$ring" }]);
    (prefixGroups as Map<string, readonly SurfaceNotationRecord[]>).set("-", [{ token: "-", precedence: 80, fixity: "prefix", associativity: "none", kind: "function", reversed: false, target: "$ring" }]);
  }
  const powerTarget = "Grace.Cumulus.Algebra.Group.Power.monoidPow";
  if (scope.rings?.length && kernel.functions.get(powerTarget) === 4)
    (notationGroups as Map<string, readonly SurfaceNotationRecord[]>).set("^", [{ token: "^", precedence: 80, associativity: "right", kind: "function", reversed: false, target: "$ringPower" }]);
  // Exponents retain natural arithmetic, even inside a selected ring.
  let exponentDepth = 0;
  const binderGroups = visibleInfixNotationGroups(kernel, scope, line, "function", "binder");
  // Variables bound by a big operator inside this term.
  const boundVariables = new Set<string>();
  // Word operators are ordinary identifier tokens; only punctuation, and a
  // modifier letter such as ᶜ, is declared to the tokenizer.
  const tokens = tokenizeWithAdvice(kernel, text, line, [...new Set([...notationGroups.keys(), ...prefixGroups.keys(), ...postfixGroups.keys(),
    ...constantGroups.keys(), ...binderGroups.keys(), ...(binderGroups.size ? ["<", "≤"] : []),
    // The binder of a lambda, (x ∈ A ↦ e), λ x ∈ A, e, or fun x ∈ A => e.
    ...(/∈[^]*↦/u.test(text) || /(?:^|[\s(])(?:λ|fun)\s+[\p{L}_][\p{L}\p{M}\p{N}_']*\s*∈/u.test(text) ? ["∈", "↦"] : [])])]
    .filter(token => !/^[\p{L}_]/u.test(token) || /^\p{Lm}+$/u.test(token)));
  // An indexed postfix form, f⁽ᵏ⁾, is keyed by its opening half.
  const indexedPostfix = new Map([...postfixGroups].filter(([token]) => token.includes("_"))
    .map(([token, records]) => [token.split("_")[0]!, records] as const));
  const coercions = [...visibleInfixNotationGroups(kernel, scope, line, "function", "coercion").values()].flat();
  // A term of a sort a coercion reads into `type`, wrapped; a numeral or a
  // term already of that sort is left alone.
  const coerced = (term: Term, types: ReadonlySet<string>, type: string): Term | undefined => {
    if (naturalValue(term) !== undefined || types.has(type)) return undefined;
    const coercion = coercions.find(item => item.resultType === type && item.operandType !== undefined && types.has(item.operandType));
    return coercion ? app(coercion.target, term) : undefined;
  };
  // Exact declared names win over suffix sugar. Thus the established constant
  // `ε₀` remains a constant, while an undeclared `uₙ` means `u[n]`.
  for (let index = tokens.length - 4; index >= 0; index -= 1) {
    const original = tokens[index]?.subscriptOriginal;
    if (!original || tokens[index + 1]?.text !== "[" || tokens[index + 3]?.text !== "]") continue;
    const raw = surfaceSymbol(original);
    const declared = variables.has(original) || Boolean(resolveOptional(raw, scope,
      candidate => kernel.functions.get(candidate) === 0));
    if (declared) tokens.splice(index, 4, { text: original, offset: tokens[index]!.offset });
  }
  // The annotations written in this term by their token spans, so that an
  // application knows which of its arguments is itself annotated.
  const annotationSpans = new Map<string, string>();
  // The tree of the term, read with the notation in scope: the tokens'
  // fixities and precedences, never their sorts.
  const grammar: TermGrammar = {
    infix: (token, exponent) => {
      const shape = (exponent ? baseGroups : notationGroups).get(token)?.[0];
      return shape ? { precedence: shape.precedence, associativity: shape.associativity, ringPower: shape.target === "$ringPower" } : undefined;
    },
    prefix: (token, exponent) => (exponent ? basePrefixes : prefixGroups).get(token)?.[0]?.precedence,
    postfix: token => postfixGroups.get(token)?.[0]?.precedence,
    indexedPostfix: token => {
      const shape = indexedPostfix.get(token)?.[0];
      if (!shape) return undefined;
      const [open, close] = shape.token.split("_");
      return { open: open!, close: close!, precedence: shape.precedence };
    },
    constant: token => Boolean(constantGroups.get(token)?.length),
    // A big operator's body extends as far as the declaration says: by
    // default over a product, so ∑ k ≤ n, uₖ * vₖ + w is the sum plus w.
    // Imported declarations of one token take the tightest of their
    // precedences; a declaration of the module itself decides.
    binder: token => {
      const candidates = binderGroups.get(token);
      if (!candidates?.length) return undefined;
      return candidates.find(item => item.module !== undefined && item.module === scope.moduleName)?.precedence ||
        Math.max(...candidates.map(item => item.precedence || BINDER_BODY_PRECEDENCE));
    },
  };
  let tree: TermSyntax;
  try { tree = parseTermSyntax(tokens, grammar); }
  catch (error) {
    if (error instanceof TermSyntaxError) throw new SurfaceError(line, error.message);
    throw error;
  }
  const numeralFor = (term: Term, type: string): Term | undefined => {
    return typedNumeral(kernel, scope, line, term, type);
  };
  const strictNumeral = (term: Term, type: string): Term | undefined =>
    requiredTypedNumeral(kernel, scope, line, term, type);
  // A literal applied to a graph reads in the graph's domain: realExp(1)
  // with realExp defined over ℝ is the exponential at the real one.
  const graphArgument = (graph: Term, argument: Term): Term => {
    const sort = graph.tag === "app" ? surfaceEnvironments.get(kernel)?.signatures.get(graph.fn)?.indexSort : undefined;
    return sort && sort !== "Set" && sort !== "Class" ? numeralFor(argument, sort) ?? strictNumeral(argument, sort) ?? argument : argument;
  };
  // The sort the position of a term fixes for it, when one does: the
  // parameter an argument fills, the other operand of an infix, or an
  // annotation around it. It decides a numeral under an overloaded prefix
  // that the operand alone leaves open, integerPow(-1, k), among the
  // typed declarations the operand fits.
  const expectedAmong = (expected: string | undefined, items: readonly SurfaceNotationRecord[]): SurfaceNotationRecord | undefined => {
    if (!expected) return undefined;
    const matching = items.filter(item => notationOperandTypes(item).every(type => type === expected));
    return matching.length === 1 ? matching[0] : undefined;
  };
  // The sorts of a term for an ambiguity message, short, deduplicated, and in declaration order.
  const sortList = (items: readonly SurfaceNotationRecord[]): string[] =>
    [...new Set(items.map(item => item.operandType ? item.operandType.split(".").at(-1)! : "untyped"))];
  // The sort an annotation label names, (t : R), if it names one.
  const annotationSort = (label: string): string | undefined => {
    const typeName = ANNOTATION_TYPE_NAMES[label];
    return typeName ? resolveOptional(typeName, scope, candidate => kernel.predicates.get(candidate) === 1) : undefined;
  };
  // The annotation written around a node, (t : R), by its token span.
  const spanAnnotationOf = (node: TermSyntax): string | undefined =>
    annotationSpans.size ? annotationSpans.get(`${node.first} ${node.last}`) : undefined;
  // A lambda, (x ∈ A ↦ e): the domain and body are read as terms of their
  // own, the body with x in scope as a member of A, and the lambda is
  // lifted to the set of pairs {(x, e) | x ∈ A} named by its content.
  const lambdaTerm = (node: Extract<TermSyntax, { kind: "lambda" }>): Term => {
    const variable = node.variable;
    if (!SIMPLE_IDENTIFIER.test(variable)) throw new SurfaceError(line, `unexpected token ${variable}`);
    if (variables.has(variable) || boundVariables.has(variable)) {
      throw new SurfaceError(line, `a lambda binds a fresh variable; ${variable} is already in scope`);
    }
    const span = (part: TermSyntax): string => text.slice(tokens[part.first]!.offset, tokens[part.last]?.offset ?? text.length).trim();
    const bodyText = span(node.body);
    const outerVariables = boundVariables.size ? new Set([...variables, ...boundVariables]) : variables;
    // A lambda written without its domain, (n ↦ e), takes the one its
    // position requires: ℕ for the sequence of ConvergesTo.
    const contextDomain = scope.lambdaDomain;
    if (!node.domain && !contextDomain) {
      throw new SurfaceError(line, `the lambda over ${variable} needs a domain: write fun ${variable} ∈ A => …, or use it where its domain is known, as the sequence of ConvergesTo is`);
    }
    const domain = node.domain ? parseTerm(span(node.domain), kernel, outerVariables, line, scope) : contextDomain!;
    const indexType = domain.tag === "app" && domain.args.length === 0
      ? domain.fn === "omega" ? "Nat" : shortName(domain.fn) === "ℝ" || shortName(domain.fn) === "reals" ? "Real" : "Set" : "Set";
    const inner = new Set(outerVariables); inner.add(variable);
    const innerTypes = new Map(scope.binderTypes ?? []);
    innerTypes.set(variable, { name: variable, type: indexType });
    const facts: Formula[] = [pred("in", v(variable), domain), ...(indexType === "Set" ? [] : [pred(indexType, v(variable))])];
    const outer = scope.localFormulas;
    // A codomain the position supplies reads the body in that sort, as an
    // annotation (body : R) would; nested terms get none.
    const codomain = scope.lambdaCodomain;
    const body = parseTerm(bodyText, kernel, inner, line,
      { ...scope, lambdaCodomain: undefined, lambdaDomain: undefined, binderTypes: innerTypes, localFormulas: () => [...(outer?.() ?? []), ...facts] },
      codomain);
    try { return liftLambda(kernel, variable, domain, body).term; }
    catch (error) {
      if (error instanceof KernelError) throw new SurfaceError(line, error.message);
      throw error;
    }
  };
  // A set-builder, {x ∈ A | P}: the bound is read as a term of its own and
  // the condition as a formula with x in scope as a member of A, and the set
  // is lifted to a Separation definition named by its content.
  const setBuilderTerm = (written: SetBuilderText): Term => {
    const variable = written.variable;
    if (variables.has(variable) || boundVariables.has(variable)) {
      throw new SurfaceError(line, `a set-builder binds a fresh variable; ${variable} is already in scope`);
    }
    const outerVariables = boundVariables.size ? new Set([...variables, ...boundVariables]) : variables;
    const bound = parseTerm(written.bound, kernel, outerVariables, line, scope);
    const indexType = bound.tag === "app" && bound.args.length === 0
      ? bound.fn === "omega" ? "Nat" : shortName(bound.fn) === "ℝ" || shortName(bound.fn) === "reals" ? "Real" : "Set" : "Set";
    const inner = new Set(outerVariables); inner.add(variable);
    const innerTypes = new Map(scope.binderTypes ?? []);
    innerTypes.set(variable, { name: variable, type: indexType });
    const facts: Formula[] = [pred("in", v(variable), bound), ...(indexType === "Set" ? [] : [pred(indexType, v(variable))])];
    const outer = scope.localFormulas;
    const condition = parseFormula(written.condition, kernel, inner, line,
      { ...scope, lambdaCodomain: undefined, binderTypes: innerTypes, localFormulas: () => [...(outer?.() ?? []), ...facts] });
    try { return liftSeparation(kernel, variable, bound, condition).term; }
    catch (error) {
      if (error instanceof KernelError) throw new SurfaceError(line, error.message);
      throw error;
    }
  };
  const elaborate = (node: TermSyntax, expected?: string): Term => {
    if (node.kind === "name") {
      const written = setBuilderTexts.get(node.text);
      if (written) return setBuilderTerm(written);
    }
    switch (node.kind) {
      case "infix": return infixTerm(node, expected);
      case "postfix": return postfixTerm(node, expected);
      case "apply": return applyTerm(node, expected);
      case "index": return indexTerm(node, expected);
      default: return primaryTerm(node, expected);
    }
  };
  const primaryTerm = (node: TermSyntax, expected?: string, ringIndex?: { readonly qualifier: RingNotation; readonly open: number; readonly close: number }): Term => {
    const finiteSet = (elements: readonly Term[]): Term => {
      const functionName = (name: string, arity: number): string =>
        resolveOptional(name, scope, candidate => kernel.functions.get(candidate) === arity) ?? name;
      const empty = functionName("empty", 0);
      const singleton = functionName("singleton", 1);
      const pair = functionName("pair", 2);
      const union2 = functionName("union2", 2);
      if (elements.length === 0) return app(empty);
      if (elements.length === 1) return app(singleton, elements[0]!);
      let result = app(pair, elements.at(-2)!, elements.at(-1)!);
      for (let index = elements.length - 3; index >= 0; index -= 1) {
        result = app(union2, app(singleton, elements[index]!), result);
      }
      return result;
    };
    if (node.kind === "conditional") {
      const source = text.slice(tokens[node.first]!.offset, tokens[node.last]?.offset ?? text.length);
      const conditional = conditionalTerm(source, kernel, boundVariables.size ? new Set([...variables, ...boundVariables]) : variables, line, scope);
      if (!conditional) throw new SurfaceError(line, "a conditional term is written if c then a else b");
      return conditional;
    }
    const binderCandidates = node.kind === "binder" ? binderGroups.get(node.token) : undefined;
    if (node.kind === "binder" && binderCandidates?.length) {
      const notation = binderCandidates[0]!;
      const index = { text: node.variable };
      if (!SIMPLE_IDENTIFIER.test(index.text) || variables.has(index.text) || boundVariables.has(index.text)) {
        throw new SurfaceError(line, `${notation.token} binds a fresh variable, as in ${notation.token} k < n, uₖ`);
      }
      const comparison = { text: node.relation };
      if (comparison.text !== "<" && comparison.text !== "≤") throw new SurfaceError(line, `expected < or ≤ after ${notation.token} ${index.text}`);
      let bound = elaborate(node.bound);
      // An inclusive bound, ∑ k ≤ n, is the sum below n + 1.
      if (comparison.text === "≤") {
        const natural = baseGroups.get("+")?.find(item => item.operandType !== undefined && shortName(item.operandType) === "Nat" &&
          !item.leftOperandType && !item.rightOperandType)?.target ??
          resolveOptional("add", scope, candidate => kernel.functions.get(candidate) === 2);
        if (!natural) throw new SurfaceError(line, `${notation.token} ${index.text} ≤ … needs natural addition in scope`);
        bound = successorNormal(app(natural, bound, nat("1")));
        notationResultTypes.set(bound, "Nat");
      }
      boundVariables.add(index.text);
      boundTypes.set(index.text, { name: index.text, type: "Nat" });
      boundFacts.push(pred("Nat", v(index.text)));
      let body: Term;
      try {
        body = elaborate(node.body);
        // A quotient of naturals in the body of a sum that has one sort, ∑ in
        // ℝ, is read in that sort: ∑ k < n, 1 / (k + 1) sums reals 1/(k+1),
        // never the natural quotients 1, 0, 0, ….
        if (containsFunction(body, QUOTIENT_NAT)) {
          const sorts = [...new Set(binderCandidates.filter(item => kernel.functions.get(item.target) === 2 && item.operandType !== undefined)
            .map(item => item.operandType!))];
          if (sorts.length === 1 && shortName(sorts[0]!) !== "Nat") body = elaborate(node.body, sorts[0]!);
        }
      } finally {
        boundVariables.delete(index.text);
        boundTypes.delete(index.text);
        boundFacts.pop();
      }
      let sequence = body.tag === "app" && body.args.length === 2 && body.fn.split(".").at(-1) === "apply" &&
        body.args[1]!.tag === "var" && body.args[1]!.name === index.text &&
        !freeTermVariables(body.args[0]!).has(index.text) ? body.args[0]! : undefined;
      // A body written out, f⁽ᵏ⁾(A) * (B - A) ^ k / k!, is the value of a
      // graph declared as a sequence, matched with its parameters as
      // pattern variables and its own index at the bound variable.
      if (!sequence) {
        for (const candidates of visibleInfixNotationGroups(kernel, scope, line, "function", "sequence").values()) {
          for (const item of candidates) {
            const bindings = new Map<string, Term>([[item.index!, v(index.text)]]);
            if (!matchImplicitTerm(item.template!, body, new Set([...item.parameters!, item.index!]), bindings)) continue;
            const arguments_ = item.parameters!.map(name => bindings.get(name));
            if (arguments_.some(argument => argument === undefined || freeTermVariables(argument).has(index.text))) continue;
            sequence = app(item.target, ...arguments_.map(argument => argument!));
            break;
          }
          if (sequence) break;
        }
      }
      // Any other body is the value of a lambda over the naturals,
      // (k ∈ ℕ ↦ body), lifted to the graph the operator sums.
      if (!sequence && lambdasAvailable(kernel)) {
        try { sequence = liftLambda(kernel, index.text, app("omega"), body).term; }
        catch (error) { if (!(error instanceof KernelError)) throw error; }
      }
      if (!sequence) throw new SurfaceError(line,
        `the body of ${notation.token} ${index.text} ${comparison.text} …, … must apply a sequence to ${index.text}, as in u(${index.text}), be the value of a graph declared as a sequence, or be any term with ${index.text} once Grace.Cumulus.Set.Lambda is imported`);
      // A sum in a structure: the declaration whose sort the body has, and
      // otherwise the monoid sum in the ring whose + the body selects.
      // The body's sort is read with the index typed, as it was read.
      boundVariables.add(index.text);
      boundTypes.set(index.text, { name: index.text, type: "Nat" });
      boundFacts.push(pred("Nat", v(index.text)));
      let typed: SurfaceNotationRecord[];
      let structure: ReturnType<typeof sumStructure>;
      const monoidSums = binderCandidates.filter(item => kernel.functions.get(item.target) === 4);
      try {
        typed = binderCandidates.filter(item => kernel.functions.get(item.target) === 2 && item.operandType !== undefined &&
          termHasType(kernel, body, item.operandType, scope));
        structure = !typed.length && monoidSums.length ? sumStructure(kernel, scope, baseGroups, body, line) : undefined;
      } finally {
        boundVariables.delete(index.text);
        boundTypes.delete(index.text);
        boundFacts.pop();
      }
      if (!typed.length && monoidSums.length) {
        // A ring whose carrier is a sort with its own ∑, ℝ with
        // realPartialSum, keeps that sort's declaration.
        const carrierSort = structure ? boundedCarrierType(kernel, structure.carrier) : undefined;
        const ownSort = carrierSort ? binderCandidates.find(item => kernel.functions.get(item.target) === 2 &&
          item.operandType !== undefined && shortName(item.operandType) === shortName(carrierSort)) : undefined;
        if (ownSort) return app(ownSort.target, sequence, bound);
        if (structure) return app(monoidSums[0]!.target, structure.add, structure.zero, sequence, bound);
      }
      const chosen = typed[0] ?? binderCandidates.find(item => kernel.functions.get(item.target) === 2);
      if (!chosen) throw new SurfaceError(line,
        `${notation.token} ${index.text} ${comparison.text} …, … sums in a commutative ring, and no ring in scope has the body in its carrier`);
      return app(chosen.target, sequence, bound);
    }
    // A constant a hypothesis supplies, such as ⊥ under BoundedLattice(P).
    const constantCandidates = node.kind === "constant" ? constantGroups.get(node.token) : undefined;
    if (constantCandidates?.length) {
      return selectHypothesisOperation(kernel, scope, constantCandidates, [], line)!.operation;
    }
    const prefixCandidates = node.kind === "prefix" ? (exponentDepth ? basePrefixes : prefixGroups).get(node.token) : undefined;
    if (node.kind === "prefix" && prefixCandidates?.length) {
      const shape = prefixCandidates[0]!;
      // A prefix keeps the sort of its operand, so the operand sits in the
      // same position as the whole: integerPow(-1, k) reads -1 as an integer.
      const operand = elaborate(node.operand, expected);
      if (shape.target === "$ring") {
        const ring = selectRing(kernel, scope, [operand], line, () => `${shape.token}${formatTerm(operand, { reparse: true })}`);
        if (termEquals(ring.neg, app(SEMIRING_NO_NEGATION))) throw new SurfaceError(line, `${ring.name} is a semiring: it has no negation`);
        return app(ring.call1, ring.neg, ringNumeral(kernel, scope, operand, ring, line));
      }
      const operandTypes = termTypeNames(kernel, operand, scope);
      const exactTyped = prefixCandidates.filter(item => item.operandType && operandTypes.has(item.operandType));
      // A unary operation a hypothesis supplies, such as -x under Ring(R),
      // unless the operand's sort names a typed declaration.
      const hypothesisPrefix = prefixCandidates.filter(item => item.hypothesis);
      if (hypothesisPrefix.length && exactTyped.length !== 1) {
        const operation = selectHypothesisOperation(kernel, scope, hypothesisPrefix, [operand], line,
          hypothesisPrefix.length < prefixCandidates.length);
        if (operation) return app(operation.notation.target, operation.operation, operand);
      }
      const plainPrefix = prefixCandidates.filter(item => !item.hypothesis);
      const typed = plainPrefix.length > 1 && exactTyped.length === 0 ? plainPrefix.filter(item => item.operandType &&
        (termHasType(kernel, operand, item.operandType, scope) || numeralFor(operand, item.operandType) !== undefined)) : [];
      const fallback = plainPrefix.filter(item => !item.operandType);
      // A numeral fits every typed declaration; the sort of its position
      // decides among them, and with none it is left to an annotation.
      const selected = plainPrefix.length === 1 ? plainPrefix[0]
        : exactTyped.length === 1 ? exactTyped[0]
        : exactTyped.length === 0 && typed.length === 1 ? typed[0]
        : exactTyped.length === 0 && typed.length > 1 ? expectedAmong(expected, typed)
        : exactTyped.length === 0 && typed.length === 0 && fallback.length === 1 ? fallback[0]
        : undefined;
      if (!selected) {
        const actual = [...operandTypes].map(item => item.split(".").at(-1)!).join("|") || "unknown";
        const value = naturalValue(operand);
        const orList = (items: readonly string[]): string =>
          items.length < 3 ? items.join(" or ") : `${items.slice(0, -1).join(", ")}, or ${items.at(-1)}`;
        if (value !== undefined && typed.length > 1) throw new SurfaceError(line,
          `cannot resolve notation ${shape.token} on the numeral ${value}: it could be the ${orList(sortList(typed))} one; ` +
          `annotate it, as in ${orList(sortList(typed).map(sort => `(${shape.token}${value}:${annotationLabel(sort)})`))}, ` +
          `or place it where its sort is fixed, as an argument of a function with a parameter of that sort`);
        throw new SurfaceError(line,
          `cannot resolve notation ${shape.token} for operand type ${actual}; candidates are ${sortList(prefixCandidates).join(", ")}`);
      }
      const result = app(selected.target, ...(selected.leadingArguments ?? []),
        selected.operandType ? strictNumeral(operand, selected.operandType) ?? operand : operand);
      if (selected.operandType) notationResultTypes.set(result, selected.operandType);
      return result;
    }
    if (node.kind === "union") {
      const symbol = resolveExisting("union", scope, candidate => kernel.functions.get(candidate) === 1, line, "union function");
      return app(symbol, elaborate(node.operand));
    }
    if (node.kind === "integral") {
      const lower = elaborate(node.lower);
      const upper = elaborate(node.upper);
      const integrand = elaborate(node.integrand);
      const symbol = resolveExisting("riemannIntegral", scope,
        candidate => kernel.functions.get(candidate) === 3, line, "Riemann integral function");
      const result = app(symbol, integrand, lower, upper);
      // The checked choice definition selects its value from the real carrier.
      const real = resolveExisting("Real", scope,
        candidate => kernel.predicates.get(candidate) === 1, line, "real carrier");
      notationResultTypes.set(result, real);
      return result;
    }
    if (node.kind === "equivalenceClass") {
      const representative = elaborate(node.representative);
      const carrier = elaborate(node.carrier);
      const relation = elaborate(node.relation);
      const symbol = resolveExisting("equivalenceClass", scope,
        candidate => kernel.functions.get(candidate) === 3, line, "equivalence-class function");
      return app(symbol, carrier, relation, representative);
    }
    if (node.kind === "list") {
      const elements: Term[] = node.items.map(item => elaborate(item));
      const carrier = finiteSet(elements);
      const nil = resolveExisting("Grace.Core.Data.List.nil", scope,
        candidate => kernel.functions.get(candidate) === 0, line, "List.nil constructor");
      const cons = resolveExisting("Grace.Core.Data.List.cons", scope,
        candidate => kernel.functions.get(candidate) === 2, line, "List.cons constructor");
      const result = elements.reduceRight<Term>((tail, element) => app(cons, element, tail), app(nil));
      listLiteralCarriers.set(result, carrier);
      return result;
    }
    if (node.kind === "finiteSet") {
      const elements: Term[] = node.items.map(item => elaborate(item));
      return finiteSet(elements);
    }
    if (node.kind === "lambda") return lambdaTerm(node);
    // An explicit numeral type takes precedence over the lexical ring scope.
    // Delay its interpretation until the annotation below is resolved.
    // An annotation on the group, (-1:Z), fixes the sort of what it
    // encloses before that is read, so the prefix inside resolves to it.
    if (node.kind === "group") {
      const open = node.first;
      const annotated = node.annotation !== undefined ? annotationSort(node.annotation) : undefined;
      const first = node.annotation !== undefined && node.head.kind === "numeral" && node.head.last === node.head.first + 1
        ? nat(node.head.text) : elaborate(node.head, annotated ?? expected);
      if (node.second) {
        const second = elaborate(node.second);
        const symbol = resolveOptional("orderedPair", scope,
          candidate => kernel.functions.get(candidate) === 2) ?? "orderedPair";
        return app(symbol, first, second);
      }
      if (node.annotation !== undefined) {
        const label = node.annotation;
        const typeName = ANNOTATION_TYPE_NAMES[label];
        if (!typeName) {
          // (1 : G) and (0 : G) under a hypothesis giving the structure
          // variable G a carrier are the structure's unit and zero.
          const constant = structureConstant(kernel, scope, first, label, variables, line);
          if (constant) {
            return constant;
          }
          throw new SurfaceError(line, `unknown expression type annotation ${label}`);
        }
        const type = resolveExisting(typeName, scope,
          candidate => kernel.predicates.get(candidate) === 1, line, "unary soft type for annotation");
        // A membership fact x ∈ ℝ in scope places x as a binder does, so
        // (x:N) beside it is an error naming the fact.
        const membership = membershipPlacements(kernel, scope, first).find(item => item.sort !== shortName(type));
        if (membership) throw new SurfaceError(line,
          `expression ${formatTerm(first)} annotated ${label} (${shortName(type)}) already has type ${membership.sort} ` +
          `from its context, by ${membership.source}; an annotation checks a sort and does not change it`);
        // Only another number sort contradicts the annotation: a refinement
        // such as IntReal(x) or NonnegativeReal(x) leaves (x:R) meaningful.
        const known = [...termTypeNames(kernel, first, scope)].filter(item => item !== "Set" &&
          !(naturalValue(first) !== undefined && item === "Nat"));
        if (known.length && !known.includes(type) && known.some(item => ANNOTATION_SORTS.has(shortName(item)))) throw new SurfaceError(line,
          `expression ${formatTerm(first)} annotated ${label} (${shortName(type)}) already has type ` +
          `${known.map(shortName).join(" or ")} ${sortOrigin(kernel, scope, first, known[0]!)}; ` +
          "an annotation checks a sort and does not change it");
        // An annotation checks a sort and never changes one: a term its
        // context already places in another number sort, by its binder or
        // declared result sort, a membership fact, or a local equation, is
        // an error rather than a term read in the annotated sort. A typing
        // rule, whose premises are not checked here, places nothing.
        if (naturalValue(first) === undefined) {
          const placed = placementSorts(kernel, scope, first, annotationSorts(kernel, scope), true, true, false);
          if (placed.length && !placed.includes(type)) throw new SurfaceError(line,
            `expression ${formatTerm(first)} annotated ${label} (${shortName(type)}) already has type ` +
            `${placed.map(shortName).join(" or ")} from its context; an annotation checks a sort and does not change it`);
        }
        const numeral = numeralFor(first, type);
        if (naturalValue(first) !== undefined && typeName !== "Nat" && !numeral) throw new SurfaceError(line,
          missingNumeralAdvice(kernel, typeName, type, naturalValue(first)!));
        const result = numeral ?? first;
        // AST nodes are interned process-wide. The annotation belongs to this
        // occurrence in this scope, not to every later occurrence of the same
        // numeral or variable in any module or kernel. Numerals get a private
        // copy; everything else is recorded against the current scope only.
        if (naturalValue(result) !== undefined) {
          const annotated = Object.freeze({ ...result });
          notationResultTypes.set(annotated, type);
          return annotated;
        }
        annotationsFor(kernel).set(termCanonical(result), type);
        annotationSpans.set(`${open} ${node.last}`, type);
        return result;
      }
      return first;
    }
    const token = { text: node.kind === "name" ? node.text : node.kind === "call" ? node.name : node.kind === "numeral" ? node.text : node.kind === "empty" ? "∅" : "" };
    if (token.text === "∅") {
      const symbol = resolveOptional("empty", scope, candidate => kernel.functions.get(candidate) === 0) ?? "empty";
      return app(symbol);
    }
    if (/^\d+$/.test(token.text)) {
      // A literal filling a parameter declared Nat stays a natural number
      // inside a ring scope: realNumeral(2) takes the natural 2.
      const natural = expected !== undefined && shortName(expected) === "Nat";
      if (exponentDepth || natural || scope.rings?.length !== 1 || scope.rings[0]!.plainLiterals) return nat(token.text);
      // The ring numeral is a private copy that remembers the literal, so
      // that an operand placed in ℕ beside it can read it as natural.
      const numeral = Object.freeze({ ...ringNumeral(kernel, scope, nat(token.text), scope.rings[0]!, line) });
      bareRingNumerals.set(numeral, BigInt(token.text));
      return numeral;
    }
    const qualifier = ringIndex?.qualifier ?? (scope.ringAliases ?? scope.rings)?.find(ring => ring.name === token.text);
    if (qualifier && ringIndex) {
      {
        {
          const ringScope = { ...scope, ringAliases: scope.ringAliases ?? scope.rings, rings: [qualifier] };
          // The variables a big operator binds around it are in scope too.
          const inner = parseTerm(text.slice(tokens[ringIndex.open]!.offset + 1, tokens[ringIndex.close]!.offset), kernel,
            boundVariables.size ? new Set([...variables, ...boundVariables]) : variables, line, ringScope);
          // A natural number that is not a literal, R[n choose k], is cast
          // into the ring as its numeral, the n-fold sum of one, as a
          // literal R[2] is; it is never left a natural inside the ring.
          if (naturalValue(inner) === undefined && termHasType(kernel, inner, "Nat", ringScope)) {
            const symbol = ringNatSymbol(kernel, scope);
            if (!symbol) throw new SurfaceError(line,
              `${qualifier.name}[…] of a natural number needs ringNat from Grace.Cumulus.Algebra.Ring.Numeral; import Grace.Cumulus.Algebra.Ring`);
            return app(symbol, qualifier.add, qualifier.zero, qualifier.one, inner);
          }
          return inner;
        }
      }
    }
    // A scoped ring name also names its carrier set, so hypotheses can say
    // `p ∈ P`. This expands immediately and introduces no kernel symbol.
    if (qualifier) return node.kind === "call" ? appliedTo(qualifier.carrier, node) : qualifier.carrier;
    if (!QUALIFIED_IDENTIFIER.test(token.text)) throw new SurfaceError(line, `unexpected token ${token.text}`);
    // `C.obj` on a variable in scope is the projection of a structure;
    // `F.src.obj` chains projections, and `C.dom(f)` applies the value.
    const access = token.text.includes(".") ? token.text.split(".") : undefined;
    // A constant may be the receiver too: `integerRing.carrier` for a declared
    // `integerRing : Set := Ring.mk(…)`, when the dotted name is not itself a
    // declared symbol and every later segment is a field of a visible structure.
    const constantReceiver = access && !variables.has(access[0]!) && !boundVariables.has(access[0]!) &&
      !resolveOptional(surfaceSymbol(token.text), scope, candidate => kernel.functions.has(candidate) || kernel.predicates.has(candidate)) &&
      access.slice(1).every(field => visibleStructures(kernel, scope).some(item => structureHasMember(item, field)))
      ? resolveOptional(access[0]!, scope, candidate => kernel.functions.get(candidate) === 0) : undefined;
    if (access && (variables.has(access[0]!) || boundVariables.has(access[0]!) || constantReceiver)) {
      let receiver: Term = constantReceiver ? app(constantReceiver) : v(access[0]!);
      for (const field of access.slice(1)) {
        const projection = structureProjection(kernel, scope, field, receiver, line);
        if (!projection) throw new SurfaceError(line, `${field} is not a field of any structure in scope, so ${token.text} has no meaning`);
        receiver = projection;
      }
      return node.kind === "call" ? appliedTo(receiver, node) : receiver;
    }
    const rawSymbol = surfaceSymbol(token.text);
    const environment = surfaceEnvironments.get(kernel);
    const className = environment
      ? resolveOptional(rawSymbol, scope, candidate => environment.classes.has(candidate))
      : undefined;
    if (className) {
      throw new SurfaceError(line, `class ${token.text} is not a Set; use class membership or bounded realization`);
    }
    const overrides: ImplicitOverride[] = [];
    if (node.kind === "call" && node.implicit) {
      for (const item of node.implicit) {
        if (item.name !== undefined) {
          if (!SIMPLE_IDENTIFIER.test(item.name)) throw new SurfaceError(line, `malformed implicit argument name ${item.name}`);
          overrides.push({ name: item.name, value: elaborate(item.value) });
        } else overrides.push({ value: elaborate(item.value) });
      }
    }
    if (node.kind === "call" && node.args) {
      const args: Term[] = [];
      const argumentSources: string[] = [];
      const argumentAnnotations: (string | undefined)[] = [];
      // The sort of the parameter each argument fills, from the signature
      // of the declared function the name reaches, by position among all
      // the parameters or among the explicit ones; the two must agree.
      // A hint only: an ambiguous name is resolved by the application itself.
      const declared = ((): string | undefined => {
        if (variables.has(token.text) || boundVariables.has(token.text)) return undefined;
        try {
          return resolveOptional(rawSymbol, scope, candidate => kernel.functions.has(candidate) || candidate === scope.pendingFunction);
        } catch (error) {
          // Ambiguity is reported where the name is applied, with its arity.
          if (error instanceof AmbiguousNameError ||
              (error instanceof SurfaceError && error.code === "ambiguous-name")) return undefined;
          throw error;
        }
      })();
      const parameters = declared ? surfaceEnvironments.get(kernel)?.signatures.get(declared)?.parameters : undefined;
      const parameterSort = (index: number): string | undefined => {
        if (!parameters) return undefined;
        const sorts = new Set([parameters[index], parameters.filter(item => !item.implicit)[index]]
          .map(item => item?.type).filter(type => type !== undefined && type !== "Set" && type !== "Class"));
        return sorts.size === 1 ? [...sorts][0] : undefined;
      };
      // A bare literal filling a parameter declared Set, in a ring scope:
      // the ring's numeral only beside an element of the ring among the
      // other arguments, complexDiv(1, s - 1); beside none it is ambiguous,
      // as the 1 of polynomialRing(complexRing, 1) is, and an error.
      const setLiterals: { readonly index: number; readonly text: string; readonly parameter: string }[] = [];
      for (const argument of node.args) {
        const parameter = parameters?.filter(item => !item.implicit)[args.length];
        if (argument.kind === "numeral" && parameter?.type === "Set" && !exponentDepth &&
            scope.rings?.length === 1 && !scope.rings[0]!.plainLiterals) {
          setLiterals.push({ index: args.length, text: argument.text, parameter: parameter.name });
        }
        args.push(elaborate(argument, parameterSort(args.length)));
        argumentAnnotations.push(spanAnnotationOf(argument));
        argumentSources.push(text.slice(tokens[argument.first]!.offset, tokens[argument.last]?.offset ?? text.length).trim());
      }
      if (setLiterals.length) {
        const ring = scope.rings![0]!;
        const pieces = [ring.add, ring.zero, ring.neg, ring.mul, ring.one];
        const mentions = (term: Term): boolean => pieces.some(piece => termEquals(piece, term)) ||
          (term.tag === "app" && term.args.some(mentions));
        const facts = scope.localFormulas?.() ?? [];
        const element = (term: Term): boolean => mentions(term) || facts.some(fact =>
          fact.tag === "pred" && fact.pred === "in" && termEquals(fact.args[0]!, term) && termEquals(fact.args[1]!, ring.carrier));
        const others = args.filter((_, index) => !setLiterals.some(item => item.index === index));
        if (!others.some(element)) {
          const literal = setLiterals[0]!;
          throw codedError(line, "ambiguous-literal",
            `the literal ${literal.text} fills ${token.text}'s parameter ${literal.parameter} : Set beside no element of the ring ${ring.name}, ` +
            `so neither reading is implied; write (${literal.text}:N) for the natural number or ${ring.name}[${literal.text}] for the ring's numeral`);
        }
      }
      if (variables.has(token.text) || boundVariables.has(token.text)) {
        // A variable applied to two arguments is a binary operation graph,
        // op(a, b) = call2(op, a, b); applied to one argument it is function
        // application f(x), which is also how a unary operation applies.
        if (overrides.length || args.length === 0 || args.length > 2) throw new SurfaceError(line,
          `set-theoretic function ${token.text} expects one argument; use ${token.text}(x)`);
        if (args.length === 2) {
          const call2 = resolveOptional("call2", scope, candidate => kernel.functions.get(candidate) === 3);
          if (!call2) throw new SurfaceError(line,
            `set-theoretic function ${token.text} expects one argument; use ${token.text}(x)`);
          return app(call2, v(token.text), args[0]!, args[1]!);
        }
        const applySymbol = resolveExisting("apply", scope,
          candidate => kernel.functions.get(candidate) === 2, line, "function application");
        return registeredApplication(kernel, scope, v(token.text), args[0]!, line) ?? app(applySymbol, v(token.text), args[0]!);
      }
      const environment = surfaceEnvironments.get(kernel);
      // A function form a hypothesis in scope supplies, ker(f) under
      // f : R →+* S; with no supplying hypothesis a declared function of
      // the name is read instead.
      if (!overrides.length) {
        const supplied = functionNotationApplication(kernel, scope, rawSymbol, args, line);
        if (supplied) return supplied;
      }
      // An alias stands for its function unless the name is a declared function itself.
      const patterned = !kernel.functions.has(rawSymbol) ? patternAliasApplication(aliasGroups.get(rawSymbol), args) : undefined;
      if (patterned) return patterned;
      const aliased = aliasGroups.get(rawSymbol)?.find(item => !item.parameters)?.target;
      if (aliased !== undefined && !kernel.functions.has(rawSymbol) && kernel.functions.get(aliased) === args.length) {
        return app(aliased, ...args);
      }
      // A field name applied to one argument, `obj(C)`, is the projection of
      // the structure the receiver belongs to unless a declared function of
      // that name answers first; `Category.obj(C)` names the projection.
      if (args.length === 1 && !overrides.length && !rawSymbol.includes(".") &&
          visibleStructures(kernel, scope).some(item => item.structure!.fields.includes(rawSymbol))) {
        const plain = resolveOptional(rawSymbol, scope, candidate => kernel.functions.get(candidate) === 1 &&
          !projectionOf(kernel, candidate));
        if (!plain) {
          const projection = structureProjection(kernel, scope, rawSymbol, args[0]!, line);
          if (projection) return projection;
        }
      }
      const symbol = resolveOptional(rawSymbol, scope, candidate => {
        if (!(kernel.functions.has(candidate) || candidate === scope.pendingFunction)) return false;
        const signature = environment?.signatures.get(candidate);
        const dropped = scope.sectionDefinitions?.get(candidate)?.length ?? 0;
        return !signature || args.length === signature.parameters.length ||
          args.length === signature.parameters.filter(item => !item.implicit).length ||
          (dropped > 0 && args.length + dropped === signature.parameters.length);
      }) ?? rawSymbol;
      if (!kernel.functions.has(symbol) && !overrides.length && scope.rings?.length) {
        const record = scopedNotationFor(kernel, scope, line, "function", rawSymbol, args.length);
        if (record) {
          const target = resolveOptional(rawSymbol, scope, name => kernel.functions.get(name) === record.expansion!.length);
          if (!target || target === record.target) {
            return app(record.target, ...expandScopedArguments(record, argumentSources, index => args[index]!, scope, line, token.text));
          }
        }
      }
      if ((args.length === 1 || args.length === 2) && !overrides.length && !kernel.functions.has(symbol)) {
        const constant = resolveOptional(rawSymbol, scope,
          candidate => kernel.functions.get(candidate) === 0);
        // A graph defined in the open section over the section variables
        // alone is a constant there: shiftBy(x) applies shiftBy(A, …, a).
        const sectionGraph = constant ? undefined : resolveOptional(rawSymbol, scope, candidate =>
          (scope.sectionDefinitions?.get(candidate)?.length ?? -1) === kernel.functions.get(candidate));
        const graph = constant ? app(constant)
          : sectionGraph ? app(sectionGraph, ...scope.sectionDefinitions!.get(sectionGraph)!.map(name => v(name))) : undefined;
        if (graph && args.length === 2) {
          // A constant operation graph applied to two arguments: op(a, b) = call2(op, a, b).
          const call2 = resolveOptional("call2", scope, candidate => kernel.functions.get(candidate) === 3);
          if (call2) return app(call2, graph, args[0]!, args[1]!);
        } else if (graph) {
          const applySymbol = resolveExisting("apply", scope,
            candidate => kernel.functions.get(candidate) === 2, line, "function application");
          rejectAnnotatedArguments(kernel, scope, line, applySymbol, [graph, args[0]!], [undefined, argumentAnnotations[0]]);
          return app(applySymbol, graph, graphArgument(graph, args[0]!));
        }
      }
      if (!kernel.functions.has(symbol) && !kernel.predicates.has(symbol) && symbol !== scope.pendingFunction &&
        !resolveOptional(rawSymbol, scope, candidate => kernel.predicates.has(candidate))) {
        const forms = visibleInfixNotationGroups(kernel, scope, line, "function", "function").get(rawSymbol);
        if (forms?.length) {
          // Only where nothing else gives the name a meaning: a hypothesis
          // about a term inside the argument supplies the form.
          const inside = !overrides.length ? functionNotationApplication(kernel, scope, rawSymbol, args, line, true) : undefined;
          if (inside) return inside;
          const shapes = [...new Set(forms.map(item => shortName(item.hypothesis!.predicate)))].join(", ");
          throw new SurfaceError(line, `no hypothesis in scope supplies ${token.text}(${forms[0]!.hypothesis!.parameters!.join(", ")}); it needs one of ${shapes}`);
        }
        const suggestion = nearestFunctionName(kernel, rawSymbol);
        throw new SurfaceError(line, `unknown function ${token.text}${suggestion ? `; did you mean ${suggestion}?` : ""}`);
      }
      const elaborated = elaborateApplicationArguments(kernel, symbol, args, overrides, variables, scope, line);
      const signature = environment?.signatures.get(symbol);
      const typedArguments = signature && signature.parameters.length === elaborated.length
        ? elaborated.map((argument, index) => {
          const parameterType = signature.parameters[index]!.type;
          // A bare literal takes the sort of its parameter; a numeral
          // annotated with another sort, (1:N), or spelled with succ keeps
          // its own, so a natural goal printed as 1 can be written back.
          const annotated = notationResultTypes.get(argument);
          return parameterType === "Set" || parameterType === "Class" || argument.tag !== "nat" ||
              (annotated !== undefined && annotated !== parameterType)
            ? argument
            : numeralFor(argument, parameterType) ?? argument;
        })
        : elaborated;
      if (typedArguments.length === args.length) rejectAnnotatedArguments(kernel, scope, line, symbol, typedArguments, argumentAnnotations);
      return app(symbol, ...typedArguments);
    }
    if (overrides.length) throw new SurfaceError(line, `implicit arguments for ${token.text} must be followed by an explicit argument list`);
    if (variables.has(token.text) || boundVariables.has(token.text)) return v(token.text);
    const symbol = resolveOptional(rawSymbol, scope, candidate => kernel.functions.get(candidate) === 0 ||
      (scope.sectionDefinitions?.get(candidate)?.length ?? -1) === kernel.functions.get(candidate));
    if (symbol) return app(symbol, ...(scope.sectionDefinitions?.get(symbol) ?? []).map(name => v(name)));
    throw new SurfaceError(line, `unknown variable or constant ${token.text}`);
  };
  // `t(a)` and `t(a, b)` after a term that is not a name.
  const applyTerm = (node: Extract<TermSyntax, { kind: "apply" }>, expected?: string): Term =>
    applyWith(elaborate(node.fn, expected), node);
  const applyWith = (result: Term, node: Extract<TermSyntax, { kind: "apply" }>): Term => {
      {
        // A binary operation graph applied to two arguments: (expr)(a, b) = call2(expr, a, b).
        const argument = elaborate(node.args[0]!);
        const annotated = spanAnnotationOf(node.args[0]!);
        if (node.args[1]) {
          const second = elaborate(node.args[1]);
          const call2 = resolveExisting("call2", scope,
            candidate => kernel.functions.get(candidate) === 3, line, "binary operation application");
          return app(call2, result, argument, second);
        }
        const symbol = resolveExisting("apply", scope,
          candidate => kernel.functions.get(candidate) === 2, line, "function application");
        rejectAnnotatedArguments(kernel, scope, line, symbol, [result, argument], [undefined, annotated]);
        const typedArgument = graphArgument(result, argument);
        return registeredApplication(kernel, scope, result, typedArgument, line) ?? app(symbol, result, typedArgument);
      }
  };
  // A ring name or a receiver applied to arguments, R(x), reads as the value applied.
  const appliedTo = (value: Term, node: Extract<TermSyntax, { kind: "call" }>): Term => {
    if (node.implicit) throw new SurfaceError(line, "unexpected token {");
    const args = node.args ?? [];
    if (args.length < 1 || args.length > 2) throw new SurfaceError(line, "expected )");
    return applyWith(value, { kind: "apply", fn: node, args, first: node.first, last: node.last });
  };
  // `t[i]`: a ring numeral R[2] or R(x)[n] when a ring names or is the
  // term before the bracket, otherwise the application at the index.
  const primaryLevel = (node: TermSyntax): boolean => !["apply", "index", "postfix", "infix"].includes(node.kind);
  const indexTerm = (node: Extract<TermSyntax, { kind: "index" }>, expected?: string): Term => {
    const base = node.base;
    if (base.kind === "name") {
      const qualifier = (scope.ringAliases ?? scope.rings)?.find(ring => ring.name === base.text) ??
        (SIMPLE_IDENTIFIER.test(base.text) ? bundledRingScope(kernel, scope, base.text, variables) : undefined);
      if (qualifier) return primaryTerm(base, expected, { qualifier, open: base.last, close: node.last - 1 });
    }
    const result = elaborate(base, expected);
    if (primaryLevel(base) && result.tag === "app" && result.args.length > 0) {
      const ring = bundledRingScopeOfTerm(kernel, scope, result);
      if (ring) {
        return parseTerm(text.slice(tokens[base.last + 1]!.offset, tokens[node.last - 1]!.offset), kernel, variables, line,
          { ...scope, ringAliases: scope.ringAliases ?? scope.rings, rings: [ring] });
      }
    }
      const index = elaborate(node.items[0]!);
      const annotated = spanAnnotationOf(node.items[0]!);
      let argument = index;
      if (node.items[1]) {
        const column = elaborate(node.items[1]);
        const pairSymbol = resolveExisting("orderedPair", scope,
          candidate => kernel.functions.get(candidate) === 2, line, "ordered pair");
        argument = app(pairSymbol, index, column);
      }
      const symbol = resolveExisting("apply", scope,
        candidate => kernel.functions.get(candidate) === 2, line, "function application");
      if (argument === index) rejectAnnotatedArguments(kernel, scope, line, symbol, [result, argument], [undefined, annotated]);
      return app(symbol, result, argument === index ? graphArgument(result, argument) : argument);
  };
  // A postfix operator, n! or f⁽ᵏ⁾, on the term before it.
  const postfixTerm = (node: Extract<TermSyntax, { kind: "postfix" }>, expected?: string): Term => {
    let left = elaborate(node.operand, expected);
    {
      const indexedCandidates = indexedPostfix.get(node.token);
      if (node.index && indexedCandidates?.length) {
        const shape = indexedCandidates[0]!;
        const index = elaborate(node.index);
        const indexType = surfaceEnvironments.get(kernel)?.signatures.get(shape.target)?.parameters[1]?.type;
        left = app(shape.target, left, indexType && indexType !== "Set" && indexType !== "Class" ? numeralFor(index, indexType) ?? index : index);
        return left;
      }
      const postfixCandidates = postfixGroups.get(node.token);
      if (postfixCandidates?.length) {
        const shape = postfixCandidates[0]!;
        const operandTypes = termTypeNames(kernel, left, scope);
        const exactTyped = postfixCandidates.filter(item => item.operandType && operandTypes.has(item.operandType));
        // A unary operation a hypothesis supplies, such as a⁻¹ under
        // Group(G), unless the operand's sort names a typed declaration.
        const hypothesisPostfix = postfixCandidates.filter(item => item.hypothesis);
        if (hypothesisPostfix.length && exactTyped.length !== 1) {
          const operation = selectHypothesisOperation(kernel, scope, hypothesisPostfix, [left], line,
            hypothesisPostfix.length < postfixCandidates.length);
          if (operation) {
            return app(operation.notation.target, operation.operation, left);
          }
        }
        const plainPostfix = postfixCandidates.filter(item => !item.hypothesis);
        const typed = plainPostfix.length > 1 && exactTyped.length === 0 ? plainPostfix.filter(item => item.operandType &&
          (termHasType(kernel, left, item.operandType, scope) || numeralFor(left, item.operandType) !== undefined)) : [];
        const fallback = plainPostfix.filter(item => !item.operandType);
        const selected = plainPostfix.length === 1 ? plainPostfix[0]
          : exactTyped.length === 1 ? exactTyped[0]
          : exactTyped.length === 0 && typed.length === 1 ? typed[0]
          : exactTyped.length === 0 && typed.length === 0 && fallback.length === 1 ? fallback[0]
          : undefined;
        if (!selected) {
          const actual = [...operandTypes].map(item => item.split(".").at(-1)!).join("|") || "unknown";
          throw new SurfaceError(line,
            `cannot resolve notation ${shape.token} for operand type ${actual}; candidates are ${postfixCandidates.map(item => item.operandType ?? "untyped").join(", ")}`);
        }
        left = app(selected.target, ...(selected.leadingArguments ?? []),
          selected.operandType ? strictNumeral(left, selected.operandType) ?? left : left);
        if (selected.operandType) notationResultTypes.set(left, selected.operandType);
        return left;
      }
    }
    throw new SurfaceError(line, `unexpected token ${node.token}`);
  };
  // An infix operator between two terms, its declaration chosen by their sorts.
  const infixTerm = (node: Extract<TermSyntax, { kind: "infix" }>, expected?: string): Term => {
    let left = elaborate(node.left, expected);
    {
      let candidates = (exponentDepth ? baseGroups : notationGroups).get(node.token);
      const shape = candidates?.[0];
      if (!candidates || !shape) throw new SurfaceError(line, `unexpected token ${node.token}`);
      if (shape.target === "$ringPower") {
        const ring = selectRing(kernel, scope, [left], line, () => `${formatTerm(left, { reparse: true })} ^ …`);
        exponentDepth++;
        let exponent: Term;
        try { exponent = elaborate(node.right); } finally { exponentDepth--; }
        return app(powerTarget, ring.mul, ring.one, ringNumeral(kernel, scope, left, ring, line), exponent);
      }
      const leftTypes = termTypeNames(kernel, left, scope);
      // The sort of the left operand, when the token has a declaration for
      // it, is the sort of the right operand's position: X * -1 with X real
      // reads -1 as a real.
      const leftSorts = [...leftTypes].filter(type => candidates.some(item => notationOperandTypes(item)[1] === type));
      // Inside a ring section the token's natural declaration applies when
      // the left operand is placed in ℕ by its syntax, a fact, a rule, or
      // an annotation; the right operand's position is then natural too.
      const naturalDeclaration = shape.target === "$ring" ? baseGroups.get(shape.token)?.find(item =>
        item.operandType !== undefined && shortName(item.operandType) === "Nat" &&
        !item.leftOperandType && !item.rightOperandType) : undefined;
      const naturalSort = naturalDeclaration?.operandType;
      const leftNatural = naturalSort !== undefined && placementSorts(kernel, scope, left, [naturalSort]).length > 0;
      // A bare literal on the left takes the sort its position expects, so
      // 1 + 1 / n read as a real reads the quotient as a real too.
      const literalExpected = naturalValue(left) !== undefined && expected !== undefined &&
        candidates.some(item => notationOperandTypes(item)[0] === expected);
      let right = elaborate(node.right,
        leftNatural ? naturalSort : literalExpected ? expected : leftSorts.length === 1 ? leftSorts[0] : expected);
      rejectAnnotationAgainstOperand(kernel, scope, line, left, right, shape.token);
      rejectConflictingMembership(kernel, scope, line, left);
      rejectConflictingMembership(kernel, scope, line, right);
      if (shape.target === "$ring") {
        // Operands placed in ℕ keep natural arithmetic inside a selected
        // ring, as exponents do: n + 1 is the next natural number, a bare
        // literal beside an operand placed in ℕ is the natural literal, and
        // an annotated natural literal fixes the operation as natural. A
        // literal beside an operand placed nowhere is the ring's numeral.
        if (naturalDeclaration) {
          const [leftRead, rightRead] = naturalizeRingNumerals(kernel, scope, left, right);
          const placed = (term: Term): boolean => naturalValue(term) !== undefined
            ? !bareRingNumerals.has(term) : placementSorts(kernel, scope, term, [naturalSort!]).length > 0;
          const annotated = (term: Term): boolean =>
            naturalValue(term) !== undefined && notationResultTypes.get(term) === naturalSort;
          if (annotated(leftRead) || annotated(rightRead) || (placed(leftRead) && placed(rightRead))) {
            left = successorNormal(app(naturalDeclaration.target, leftRead, rightRead));
            notationResultTypes.set(left, naturalSort!);
            return left;
          }
        }
        const ring = selectRing(kernel, scope, [left, right], line,
          () => `${formatTerm(left, { reparse: true })} ${shape.token} ${formatTerm(right, { reparse: true })}`);
        left = ringNumeral(kernel, scope, left, ring, line);
        right = ringNumeral(kernel, scope, right, ring, line);
        if (shape.token === "-" && termEquals(ring.neg, app(SEMIRING_NO_NEGATION))) throw new SurfaceError(line, `${ring.name} is a semiring: it has no subtraction`);
        if (shape.token === "-") right = app(ring.call1, ring.neg, right);
        left = app(ring.call2, shape.token === "*" ? ring.mul : ring.add, left, right);
        return left;
      }
      // A quotient of two numerals is the real one, 1 / 2, whenever a
      // division other than the naturals' is in scope: the natural quotient
      // of numerals rounds, so it is read only where it is the one division.
      // Otherwise the naturals' quotient is read only between naturals, so
      // X ^ n / n! with X real stays the real quotient.
      const rightTypes = termTypeNames(kernel, right, scope);
      if (shape.token === "/") {
        const numerals = naturalValue(left) !== undefined && naturalValue(right) !== undefined;
        const naturals = leftTypes.has("Nat") && (rightTypes.has("Nat") || naturalValue(right) !== undefined);
        const others = candidates.filter(item => notationOperandTypes(item)[0] !== "Nat");
        // A position that expects another sort with a division, ℝ in
        // (1 + 1 / n) ^ n : ℝ, reads the quotient there, casting n.
        const expectedOther = expected !== undefined && others.some(item => notationOperandTypes(item)[0] === expected);
        if ((numerals || !naturals || expectedOther) && others.length && others.length < candidates.length) candidates = others;
      }
      const exactTyped = candidates.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        return leftType && rightType && leftTypes.has(leftType) && rightTypes.has(rightType);
      });
      // Operands whose sorts name one typed declaration keep it, so that
      // n * m stays natural multiplication inside a group section, as does
      // a product with one operand of a typed sort and none in the carrier
      // of a supplying hypothesis; otherwise a hypothesis in scope supplies
      // the operation, and with none in scope the token falls back to its
      // typed declarations.
      // A form whose left operand is the structure itself, G ⧸ N for
      // quotientGroup(G, N), is read when the left operand is a structure of
      // a supplying hypothesis, and is otherwise out of the running.
      const structureCandidates = candidates.filter(item => item.hypothesis?.structureOperand);
      if (structureCandidates.length) {
        const structural = selectStructureOperation(kernel, scope, structureCandidates, left, line);
        if (structural) {
          left = successorNormal(app(structural.notation.target, left, right));
          return left;
        }
      }
      const hypothesisCandidates = candidates.filter(item => item.hypothesis && !item.hypothesis.structureOperand);
      const plainCandidates = candidates.filter(item => !item.hypothesis);
      const typedAlternative = hypothesisCandidates.length > 0 && plainCandidates.length > 0 && exactTyped.length !== 1 &&
        typedOperandsOutsideHypothesis(kernel, scope, hypothesisCandidates, plainCandidates, [left, right], line);
      if (hypothesisCandidates.length && exactTyped.length !== 1 && !typedAlternative) {
        const operation = selectHypothesisOperation(kernel, scope, hypothesisCandidates, [left, right], line,
          hypothesisCandidates.length < candidates.length - structureCandidates.length);
        if (operation) {
          left = app(operation.notation.target, operation.operation,
            structureNumeral(kernel, scope, line, operation, left), structureNumeral(kernel, scope, line, operation, right));
          return left;
        }
      }
      // With no supplying hypothesis the hypothesis declarations are out of
      // the running, and the token is resolved among its other declarations.
      const plain = candidates.filter(item => !item.hypothesis);
      // One operand of a declared sort and the other of a sort coerced to
      // the declaration's: n! * X is realNat(n!) * X.
      const coercible = plain.length > 1 && exactTyped.length === 0 ? plain.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        if (!leftType || !rightType) return false;
        const leftFits = leftTypes.has(leftType);
        const rightFits = rightTypes.has(rightType);
        return leftFits !== rightFits && (leftFits ? coerced(right, rightTypes, rightType) : coerced(left, leftTypes, leftType)) !== undefined;
      }) : [];
      const typed = plain.length > 1 && exactTyped.length === 0 && coercible.length !== 1 ? plain.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        return leftType && rightType &&
          (termHasType(kernel, left, leftType, scope) || numeralFor(left, leftType) !== undefined) &&
          (termHasType(kernel, right, rightType, scope) || numeralFor(right, rightType) !== undefined);
      }) : [];
      const fallback = plain.filter(item => !notationIsTyped(item));
      // When no proof places both operands, the typing rules and instances
      // of the functions they apply give a reading, cardinality(S) + f(x)
      // by cardinality.nat and f.natural, whose premises are left as proof
      // obligations, as they are for a comparison; a numeral fits every
      // sort, and an operand placed nowhere fits none. Tried only once the
      // proofs have failed, so a resolved token costs nothing more.
      const placing = plain.length > 1 && exactTyped.length === 0 && coercible.length !== 1 && typed.length === 0;
      const typedSorts = placing ? [...new Set(plain.flatMap(item =>
        notationOperandTypes(item).filter((type): type is string => type !== undefined)))] : [];
      const placedSorts = (term: Term): readonly string[] | undefined =>
        naturalValue(term) !== undefined ? undefined : placementSorts(kernel, scope, term, typedSorts);
      const placedLeft = placing ? placedSorts(left) : [];
      const placedRight = placing ? placedSorts(right) : [];
      const placed = placedLeft?.length || placedRight?.length ? plain.filter(item => {
        const [leftType, rightType] = notationOperandTypes(item);
        if (!leftType || !rightType) return false;
        return (placedLeft === undefined || placedLeft.includes(leftType)) &&
          (placedRight === undefined || placedRight.includes(rightType)) &&
          (placedLeft?.includes(leftType) === true || placedRight?.includes(rightType) === true);
      }) : [];
      if (placed.length > 1) {
        const orList = (items: readonly string[]): string =>
          items.length < 3 ? items.join(" or ") : `${items.slice(0, -1).join(", ")}, or ${items.at(-1)}`;
        const valued = (placedLeft?.length ?? 0) > 1 ? left : right;
        const sorts = [...new Set(placed.map(notationTypeLabel))];
        throw new SurfaceError(line,
          `cannot resolve notation ${shape.token} between ${formatTerm(left)} and ${formatTerm(right)}: ` +
          `${formatTerm(valued)} could be ${orList(sorts.map(sort => `the ${sort} one`))}; annotate it, as in ` +
          orList(sorts.map(sort => `(${formatTerm(valued)}:${annotationLabel(sort)})`)));
      }
      // The only declaration of the token in scope still does not take an
      // operand whose number sort is another: distance(a, b) ^ 2 with
      // distance real is never the natural power when ℝ's is not imported.
      if (plain.length === 1) {
        const operandTypes = notationOperandTypes(plain[0]!);
        const misplaced = ([term, types, required]: readonly [Term, ReadonlySet<string>, string | undefined]): string | undefined => {
          if (!required || naturalValue(term) !== undefined || numeralFor(term, required) !== undefined) return undefined;
          const sorts = [...types].filter(type => NUMBER_SORTS.has(shortName(type)));
          if (!sorts.length || sorts.includes(required) || coerced(term, types, required) !== undefined) return undefined;
          return sorts[0];
        };
        for (const operand of [[left, leftTypes, operandTypes[0]], [right, rightTypes, operandTypes[1]]] as const) {
          const sort = misplaced(operand);
          if (!sort) continue;
          const known = OPERATOR_MODULES[shape.token]?.filter(item => item.includes(`(${SORT_SYMBOLS[shortName(sort)] ?? ""})`)) ?? [];
          throw new SurfaceError(line,
            `${formatTerm(operand[0])} is ${SORT_SYMBOLS[shortName(sort)] ?? shortName(sort)}, but the only ${shape.token} in scope is ${notationTypeLabel(plain[0]!)}; ` +
            (known.length ? `import ${known.join(", ")}` : `import the module that declares ${shape.token} on ${shortName(sort)}`));
        }
      }
      const selected = plain.length === 1 ? plain[0]
        : exactTyped.length === 1 ? exactTyped[0]
        : exactTyped.length === 0 && coercible.length === 1 ? coercible[0]
        : exactTyped.length === 0 && typed.length === 1 ? typed[0]
        : exactTyped.length === 0 && typed.length > 1 ? expectedAmong(expected, typed)
        : placed.length === 1 ? placed[0]
        : exactTyped.length === 0 && typed.length === 0 && fallback.length === 1 ? fallback[0]
        : undefined;
      if (!selected) {
        const display = (types: ReadonlySet<string>): string =>
          [...types].map(item => item.split(".").at(-1)!).join("|") || "?";
        const actual = leftTypes.size || rightTypes.size ? `${display(leftTypes)}, ${display(rightTypes)}` : "unknown";
        throw new SurfaceError(line,
          `cannot resolve notation ${shape.token} for operand types ${actual}; candidates are ${[...new Set(candidates.map(notationTypeLabel))].join("; ")}`);
      }
      const [leftType, rightType] = notationOperandTypes(selected);
      if (leftType) left = numeralFor(left, leftType) ?? coerced(left, leftTypes, leftType) ?? strictNumeral(left, leftType) ?? left;
      if (rightType) right = numeralFor(right, rightType) ?? coerced(right, rightTypes, rightType) ?? strictNumeral(right, rightType) ?? right;
      left = successorNormal(app(selected.target, ...(selected.leadingArguments ?? []), left, right));
      if (selected.operandType) notationResultTypes.set(left, selected.operandType);
    }
    return left;
  };

  const result = elaborate(tree, expectedSort);
  surfaceState.wholeTermAnnotation = annotationSpans.get(`0 ${tokens.length}`);
  return result;
}


/**
 * The natural t + 1 is succ(t): one term for the successor however it is
 * written, as the recursion equations, induction, and the library's laws
 * state it. It prints as t + 1.
 */
export const NATURAL_ADDITION = "Grace.Core.Nat.Rec.add";
// The negation of a semiring scope, which has none: any use is an error.
export const SEMIRING_NO_NEGATION = "__semiring_has_no_negation";
/** The term with every add(t, 1), a literal t included, written succ(t). */
export function successorDeep(term: Term): Term {
  if (term.tag !== "app") return term;
  const args = term.args.map(successorDeep);
  if (term.fn === NATURAL_ADDITION && args.length === 2 && naturalValue(args[1]!) === 1n) return app("succ", args[0]!);
  return app(term.fn, ...args);
}

/** An equation, under its binders and premises, whose sides agree once every t + 1 is succ(t). */
export function successorTrivial(formula: Formula, strict = false): boolean {
  let body = formula;
  while (body.tag === "forall" || body.tag === "imp") body = body.tag === "forall" ? body.body : body.right;
  if (body.tag !== "eq") return false;
  // strict: a law relating two spellings, not an equation t = t.
  if (strict && termEquals(body.left, body.right)) return false;
  const deep = (term: Term): Term => term.tag === "app" ? successorNormal(app(term.fn, ...term.args.map(deep))) : term;
  return termEquals(deep(body.left), deep(body.right));
}

export function successorNormal(term: Term): Term {
  // Infix t + 1 on naturals, t not a literal, is succ(t); 1 + 1 stays a
  // sum of numerals, and add(t, 1) written
  // as a function application stays itself, so a law can relate the two.
  if (term.tag === "app" && term.fn === NATURAL_ADDITION && term.args.length === 2 &&
      naturalValue(term.args[1]!) === 1n && naturalValue(term.args[0]!) === undefined) {
    return app("succ", term.args[0]!);
  }
  return term;
}

/** A doubled or tripled prime is that many primes: f″ is f′′, the second derivative. */
export const PRIME_MULTIPLES: Readonly<Record<string, number>> = Object.freeze({ "″": 2, "‴": 3, "⁗": 4 });

/**
 * The modules that declare the common operators, for the advice when one is
 * written with no notation for it in scope. A loaded module that declares
 * the token is named first.
 */
const NUMBER_SORTS: ReadonlySet<string> = new Set(["Nat", "Int", "Integer", "Rat", "Rational", "Real", "Complex"]);
const SORT_SYMBOLS: Readonly<Record<string, string>> = { Nat: "ℕ", Int: "ℤ", Integer: "ℤ", Rat: "ℚ", Rational: "ℚ", Real: "ℝ", Complex: "ℂ" };

export const OPERATOR_MODULES: Readonly<Record<string, readonly string[]>> = {
  "^": ["Grace.Cumulus.Algebra.Ring.Pow (rings)", "Grace.Cumulus.Real.Power (ℝ)", "Grace.Cumulus.Nat.Pow (ℕ)",
    "Grace.Cumulus.Algebra.Group.Pow (groups)"],
  "/": ["Grace.Cumulus.Real.Inverse (ℝ)"],
  "∑": ["Grace.Cumulus.Real.FiniteSum (ℝ)"],
};

/** A set-builder as written: its variable, and the text of its bound and condition. */
interface SetBuilderText {
  readonly variable: string;
  readonly bound: string;
  readonly condition: string;
}

/**
 * The set-builders written in terms, by the placeholder name each stands as
 * while the term around it is read. A placeholder is named by the digest of
 * its text, so the same text is the same placeholder in every term.
 */
const setBuilderTexts = new Map<string, SetBuilderText>();

/**
 * The text with each outermost set-builder {x ∈ A | P} replaced by its
 * placeholder name: a brace whose content is a name, ∈, a bound, and a bar
 * at the top level of the braces, the condition following the bar. Inner
 * set-builders are replaced when the bound or the condition is read.
 */
export function setBuilderPlaceholders(text: string): string {
  if (!text.includes("{") || !text.includes("|")) return text;
  const opening = "([{⟨", closing = ")]}⟩";
  let result = "";
  let index = 0;
  while (index < text.length) {
    const open = text.indexOf("{", index);
    if (open < 0) break;
    const header = /^\{\s*([\p{L}_][\p{L}\p{M}\p{N}_']*)\s*∈/u.exec(text.slice(open));
    let close = -1, bar = -1;
    if (header) {
      let depth = 0;
      for (let at = open + header[0].length; at < text.length; at += 1) {
        const character = text[at]!;
        if (opening.includes(character)) depth += 1;
        else if (closing.includes(character)) {
          if (depth === 0) { if (character === "}") close = at; break; }
          depth -= 1;
        } else if (character === "|" && depth === 0 && bar < 0) bar = at;
      }
    }
    if (!header || close < 0 || bar < 0) {
      result += text.slice(index, open + 1);
      index = open + 1;
      continue;
    }
    const source = text.slice(open, close + 1);
    const placeholder = `_setBuilder_${sha256Hex(source).slice(0, 16)}`;
    setBuilderTexts.set(placeholder, {
      variable: header[1]!, bound: text.slice(open + header[0].length, bar).trim(), condition: text.slice(bar + 1, close).trim(),
    });
    result += `${text.slice(index, open)} ${placeholder} `;
    index = close + 1;
  }
  return result + text.slice(index);
}

export function tokenizeWithAdvice(kernel: Kernel, text: string, line: number, operators: readonly string[]): Token[] {
  try {
    return tokenize(text, line, operators);
  } catch (error) {
    const character = error instanceof SurfaceError && error.code === "unexpected-character" ? error.detail : undefined;
    if (!character || /[\p{L}\p{N}]/u.test(character)) throw error;
    // A set-builder written in place, { x ∈ A | P(x) }, is a definition's
    // body: the term itself has no reading yet.
    if ((character === "∈" || character === "∉") && /\{\s*[\p{L}_][\p{L}\p{N}_']*\s*∈[^{}]*\|/u.test(text)) {
      throw new SurfaceError(line, "a set-builder { x ∈ A | … } cannot be written inside a statement or a proof yet; " +
        "declare it as a definition, def name (parameters) : Set := { x ∈ A | … }, and write name(parameters) in its place");
    }
    const loaded = [...new Set((surfaceEnvironments.get(kernel)?.notations ?? [])
      .filter(item => item.token === character && item.module !== undefined).map(item => item.module!))];
    const known = OPERATOR_MODULES[character] ?? [];
    const where = loaded.length ? `it is declared in ${loaded.join(", ")}; import the one you mean`
      : known.length ? `import the module that declares it, such as ${known.join(", ")}`
      : "import the module that declares it, or declare the notation";
    throw new SurfaceError(line, `no notation for ${character} is in scope here; ${where}`);
  }
}

export function tokenize(text: string, line: number, operators: readonly string[] = []): Token[] {
  const result: Token[] = [];
  const longestOperators = [...operators].filter(item => !item.includes("_"))
    .sort((left, right) => right.length - left.length || left.localeCompare(right));
  // An indexed postfix token, ⁽_⁾, encloses an index written in superscript
  // digits, letters, and signs; the index is read as the term it spells.
  const indexed = operators.filter(item => item.includes("_")).map(item => item.split("_") as [string, string]);
  for (let offset = 0; offset < text.length;) {
    if (/\s/.test(text[offset]!)) { offset += 1; continue; }
    const source = text.slice(offset);
    const bracket = indexed.find(([open]) => source.startsWith(open));
    if (bracket) {
      const [open, close] = bracket;
      const end = source.indexOf(close, open.length);
      if (end < 0) throw new SurfaceError(line, `unclosed index after ${open}`);
      result.push({ text: open, offset });
      const inner = fromSuperscript(source.slice(open.length, end));
      for (const token of tokenize(inner, line, operators)) result.push({ ...token, offset: offset + open.length + token.offset });
      result.push({ text: close, offset: offset + end });
      offset += end + close.length;
      continue;
    }
    const primes = PRIME_MULTIPLES[source[0]!];
    if (primes && operators.includes("′")) {
      for (let count = 0; count < primes; count += 1) result.push({ text: "′", offset });
      offset += 1;
      continue;
    }
    const match = /^[ℕℤℚℝℂ][⁺⁻](?![\p{N}⁰¹²³⁴⁵⁶⁷⁸⁹ⁿ])|^[\p{L}_][\p{L}\p{M}\p{N}_.']*|^\d+|^:=|^=>|^[∅⋃∫⟦⟧]|^[(),:{}\[\]|]/u.exec(source);
    const operator = longestOperators.find(item => source.startsWith(item));
    if (operator && (!match || operator.length >= match[0].length || /^\p{Lm}/u.test(operator))) {
      result.push({ text: operator, offset });
      offset += operator.length;
      continue;
    }
    if (!match) throw codedError(line, "unexpected-character", `unexpected character ${JSON.stringify(text[offset])}`, text[offset]);
    // A modifier-letter operator such as ᶜ ends the identifier it follows.
    let identifier = match[0];
    for (const item of longestOperators) {
      if (!/^\p{Lm}/u.test(item)) continue;
      const at = identifier.indexOf(item);
      if (at > 0) identifier = identifier.slice(0, at);
    }
    const subscript = splitUnicodeSubscript(identifier);
    if (subscript) {
      result.push({ text: subscript.base, offset, subscriptOriginal: identifier });
      result.push({ text: "[", offset: offset + subscript.base.length });
      result.push({ text: subscript.index, offset: offset + subscript.base.length });
      result.push({ text: "]", offset: offset + identifier.length });
    } else result.push({ text: identifier, offset });
    offset += identifier.length;
  }
  return result;
}

export const UNICODE_SUBSCRIPT_CHARACTERS = "₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₚᵣₛₜₓ";
export const UNICODE_SUBSCRIPT_VALUES = new Map([..."0123456789aehijklmnoprstx"].map((value, index) =>
  [UNICODE_SUBSCRIPT_CHARACTERS[index]!, value] as const));

/** Split the conventional suffix in `uₙ` or `a₁₂` into postfix indexing tokens. */
export function splitUnicodeSubscript(identifier: string): { readonly base: string; readonly index: string } | undefined {
  let start = identifier.length;
  while (start > 0) {
    const character = identifier[start - 1]!;
    if (!UNICODE_SUBSCRIPT_VALUES.has(character)) break;
    start -= character.length;
  }
  if (start === identifier.length || start === 0) return undefined;
  const base = identifier.slice(0, start);
  const index = [...identifier.slice(start)].map(character => UNICODE_SUBSCRIPT_VALUES.get(character)!).join("");
  if (!/^\d+$|^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u.test(index)) return undefined;
  return { base, index };
}

export function splitTopLevel(text: string, separator: string): string[] {
  const result: string[] = [];
  let depth = 0;
  let start = 0;
  // The comma after a big-operator header, as in `∑ k < n, uₖ`, separates
  // the bound from the body, not two arguments; only a header standing at
  // the top level owns a top-level comma.
  let binderCommas = 0;
  for (let index = 0; index < text.length; index += 1) {
    if (separator === "," && depth === 0) {
      const binderHeader = /^[∑∏⋃⋂]\s*[\p{L}_][\p{L}\p{M}\p{N}_']*\s*(?:<|≤)/u.exec(text.slice(index));
      if (binderHeader) { binderCommas += 1; index += binderHeader[0].length - 1; continue; }
    }
    if (text[index] === "(" || text[index] === "{" || text[index] === "[" || text[index] === "⟨") depth += 1;
    else if (text[index] === ")" || text[index] === "}" || text[index] === "]" || text[index] === "⟩") depth -= 1;
    else if (text[index] === separator && depth === 0) {
      if (binderCommas > 0) { binderCommas -= 1; continue; }
      result.push(text.slice(start, index).trim());
      start = index + 1;
    }
    if (depth < 0) return [text];
  }
  result.push(text.slice(start).trim());
  return result;
}
