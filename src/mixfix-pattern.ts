// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

/**
 * The pattern of a mixfix notation, `_ : _ → _` or `_ ≡ _ (mod _)`: a
 * placeholder first, then after each placeholder the run of literal tokens
 * that follows it. A literal token is punctuation (which may continue with
 * modifier letters, as `→ₐ` does), a word such as `mod`, or a bracket; the
 * pattern ends with a placeholder or with a literal run, and its brackets
 * balance, so `(mod _)` closes the group it opens. This module reads and
 * prints patterns; the surface parser matches them in source.
 */

/** One literal token of a mixfix pattern. */
export interface MixfixToken {
  readonly kind: "symbol" | "word" | "open" | "close";
  readonly text: string;
}

export interface MixfixPattern {
  /** The number of placeholders. */
  readonly arity: number;
  /**
   * The literal run after each placeholder, one per placeholder; the last is
   * empty when the pattern ends with a placeholder.
   */
  readonly runs: readonly (readonly MixfixToken[])[];
  /**
   * For each run, whether the pattern writes it against the placeholder
   * before it, as the [ of _ ⊨ _[_] is: it then prints with no space, φ[s].
   */
  readonly attached?: readonly boolean[];
}

/**
 * A punctuation literal: no whitespace, no letters at the start, and no
 * parentheses, commas, or periods, which the term grammar owns; it may
 * continue with modifier letters, so that `→ₐ` and `≃ₐ` are tokens as `·ₐ`
 * and a postfix `ᵀ` are.
 */
export const mixfixLiteralToken = /^[^\p{L}\p{M}\p{N}\s_(),."](?:[^\p{L}\p{M}\p{Nd}\s_(),."]|\p{Lm})*$/u;

/** A word literal, such as the `mod` of `_ ≡ _ (mod _)`. */
export const mixfixWordToken = /^\p{L}[\p{L}\p{M}\p{N}']*$/u;

/** Words the formula grammar reads itself, which a mixfix pattern may not take as literals. */
export const MIXFIX_RESERVED_WORDS: ReadonlySet<string> = new Set(["and", "or", "not", "in", "forall", "exists", "fun", "by", "true", "false"]);

const OPENERS = "([{⟨";
const CLOSERS = ")]}⟩";

const patternCache = new Map<string, MixfixPattern | string>();

/**
 * The pattern a mixfix declaration writes, or the reason it is malformed:
 * it must start with a placeholder, put a literal run between every two
 * placeholders, and balance its brackets.
 */
export function parseMixfixPattern(pattern: string): MixfixPattern | string {
  const cached = patternCache.get(pattern);
  if (cached !== undefined) return cached;
  const result = readPattern(pattern.trim());
  patternCache.set(pattern, result);
  return result;
}

function readPattern(pattern: string): MixfixPattern | string {
  const pieces = pattern.split("_");
  if (pieces[0]!.trim() !== "") return "a mixfix pattern starts with a placeholder";
  const arity = pieces.length - 1;
  const runs: MixfixToken[][] = [];
  const attached: boolean[] = [];
  for (const piece of pieces.slice(1)) {
    attached.push(piece.length > 0 && !/^\s/u.test(piece));
    const run: MixfixToken[] = [];
    for (const chunk of piece.split(/\s+/u).filter(Boolean)) {
      const parts = /^([([{⟨]*)(.*?)([)\]}⟩]*)$/u.exec(chunk)!;
      for (const character of parts[1]!) run.push({ kind: "open", text: character });
      const middle = parts[2]!;
      if (middle) {
        if (mixfixWordToken.test(middle)) {
          if (MIXFIX_RESERVED_WORDS.has(middle)) return `the word ${middle} belongs to the formula grammar and cannot be a mixfix literal`;
          run.push({ kind: "word", text: middle });
        } else if (mixfixLiteralToken.test(middle)) {
          run.push({ kind: "symbol", text: middle });
        } else {
          return `${middle} is not a mixfix literal: a literal is punctuation, a word, or a bracket`;
        }
      }
      for (const character of parts[3]!) run.push({ kind: "close", text: character });
    }
    runs.push(run);
  }
  if (runs.every(run => run.length === 0)) return "a mixfix pattern has at least one literal token";
  if (runs.slice(0, -1).some(run => run.length === 0)) return "two placeholders of a mixfix pattern need a literal between them";
  // The brackets balance in order, so a group the pattern opens, the `(`
  // of `(mod _)`, is closed by the pattern itself.
  const stack: string[] = [];
  for (const token of runs.flat()) {
    for (const character of token.text) {
      if (OPENERS.includes(character)) stack.push(CLOSERS[OPENERS.indexOf(character)]!);
      else if (CLOSERS.includes(character) && stack.pop() !== character) return "the brackets of a mixfix pattern must balance";
    }
  }
  if (stack.length) return "the brackets of a mixfix pattern must balance";
  return { arity, runs, ...(attached.some(Boolean) ? { attached } : {}) };
}

/** The literal tokens of a pattern, in order. */
export function mixfixPatternTokens(pattern: MixfixPattern): readonly MixfixToken[] {
  return pattern.runs.flat();
}

/** The first literal token of a pattern, the `:` of `_ : _ → _`. */
export function mixfixFirstLiteral(pattern: string): string | undefined {
  const parsed = parseMixfixPattern(pattern);
  return typeof parsed === "string" ? undefined : parsed.runs[0]?.[0]?.text;
}

const opensGroup = (token: MixfixToken): boolean => OPENERS.includes(token.text.at(-1)!);
const closesGroup = (token: MixfixToken): boolean => token.kind === "close";

/** A literal run as printed: tokens spaced apart, except inside a bracket. */
function runText(run: readonly MixfixToken[]): string {
  let text = "";
  run.forEach((token, index) => {
    if (index > 0 && !opensGroup(run[index - 1]!) && !closesGroup(token)) text += " ";
    text += token.text;
  });
  return text;
}

/**
 * A mixfix form printed from its operands, already formatted, one per
 * placeholder: `a ≡ b (mod m)`, `f : A → B`, `T : V →ₗ[K] W`.
 */
export function formatMixfixPattern(pattern: MixfixPattern, operands: readonly string[]): string {
  let text = "";
  pattern.runs.forEach((run, index) => {
    text += operands[index] ?? "_";
    if (!run.length) return;
    if (!closesGroup(run[0]!) && !pattern.attached?.[index]) text += " ";
    text += runText(run);
    if (index + 1 < pattern.arity && !opensGroup(run.at(-1)!)) text += " ";
  });
  return text;
}

/**
 * The operands of a mixfix form in placeholder order, from the target's
 * arguments: `order[k]` is the placeholder written at target position k,
 * so `IntegerCongruent($3, $1, $2)` has the order 2, 0, 1.
 */
export function mixfixOperandsFromTarget<T>(args: readonly T[], order: readonly number[] | undefined): T[] {
  if (!order) return [...args];
  const result: T[] = [];
  order.forEach((placeholder, position) => { result[placeholder] = args[position]!; });
  return result;
}

/** The target's arguments from the operands in placeholder order. */
export function mixfixTargetArguments<T>(operands: readonly T[], order: readonly number[] | undefined): T[] {
  return order ? order.map(placeholder => operands[placeholder]!) : [...operands];
}
