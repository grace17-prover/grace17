// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The syntax of a tactic step, read into its parts rather than matched by
// one pattern per tactic: a head word, then clauses introduced by words at
// bracket depth zero, `at h`, `with facts`, `using e`, and bracketed lists.

import { closingBracket, topLevelIndex, topLevelWord } from "./declaration-syntax.ts";

/** A tactic step: its head word and the text after it. */
export interface TacticStepSyntax {
  readonly head: string;
  readonly rest: string;
}

const IDENTIFIER = /^[\p{L}_][\p{L}\p{M}\p{N}_']*$/u;

/** Whether text is one identifier. */
export function isIdentifier(text: string | undefined): text is string {
  return text !== undefined && IDENTIFIER.test(text);
}

/** The head word of a step and the rest. */
export function tacticStep(command: string): TacticStepSyntax {
  const match = /^(\S+)\s*/u.exec(command);
  if (!match) return { head: "", rest: "" };
  return { head: match[1]!, rest: command.slice(match[0].length).trim() };
}

/**
 * Split text at the last top-level occurrence of a word: `simp [f] at h`
 * is `simp [f]` and `h` at `at`. Undefined when the word does not occur.
 */
export function splitAtWord(text: string, word: string): { readonly before: string; readonly after: string } | undefined {
  const padded = ` ${text} `;
  let found = -1;
  for (let from = 0; ;) {
    const at = topLevelWord(padded, word, from);
    if (at < 0) break;
    found = at;
    from = at + word.length;
  }
  if (found < 0) return undefined;
  return { before: padded.slice(0, found).trim(), after: padded.slice(found + word.length).trim() };
}

/** Split text at the first top-level occurrence of a word. */
export function splitAtFirstWord(text: string, word: string): { readonly before: string; readonly after: string } | undefined {
  const padded = ` ${text} `;
  const at = topLevelWord(padded, word);
  if (at < 0) return undefined;
  return { before: padded.slice(0, at).trim(), after: padded.slice(at + word.length).trim() };
}

/** Split text at the first top-level `token`, `:=` or `=>`. */
export function splitAtToken(text: string, token: string): { readonly before: string; readonly after: string } | undefined {
  const at = topLevelIndex(text, token);
  if (at < 0) return undefined;
  return { before: text.slice(0, at).trim(), after: text.slice(at + token.length).trim() };
}

/**
 * A text that is wholly one bracketed group, `[a, b]` or `(x)`: its
 * contents; undefined otherwise.
 */
export function bracketed(text: string, open: "[" | "(" | "⟨"): string | undefined {
  if (!text.startsWith(open)) return undefined;
  const end = closingBracket(text, 0);
  return end === text.length - 1 ? text.slice(1, -1) : undefined;
}
