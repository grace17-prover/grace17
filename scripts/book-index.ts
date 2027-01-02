// The index of the book Mathematics in Grace17, from its curated list of terms.
// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore
//
// docs/book-index.md lists the terms; see the comment at its top for the
// format. The site build hands this module the rendered chapters, and it
//
//  - finds where each term occurs (in prose and headings, never in code
//    blocks, and never in a chapter's Solutions);
//  - keeps, for each term, the section where it is defined (an italic or bold
//    occurrence, or a heading) and the sections that discuss it most, up to
//    a cap of a few;
//  - wraps the first character of the first occurrence in each kept section
//    (or the whole inline code) in an <ix-m data-n="N"> element, which the
//    PDF build turns into a page number;
//  - writes the web page of the index, whose links open those sections, and
//    the index as JSON for the PDF build.

import { escape } from "./site-render.ts";

type Find = { kind: "text"; re: RegExp } | { kind: "code"; token: string };

export interface IndexTerm {
  heading: string;
  finds: Find[];
  chapters?: string[];
  see: string[];
  also: string[];
  def?: string;
  max: number;
  subs: IndexTerm[];
  line: number;
}

export interface BookChapter {
  /** The page, e.g. math-settheory.html. */
  page: string;
  /** The short name used in docs/book-index.md, e.g. settheory or introduction. */
  name: string;
  /** The label of a locator: "Intro", "15", "A". */
  label: string;
  /** Its title, for the tooltip of a link. */
  title: string;
  html: string;
}

export interface Locator { n: number; page: string; label: string; anchor: string; section: string; def: boolean; order: number }
export interface IndexNode { heading: string; html: string; key: string; id: string; see: string[]; also: string[]; locators: Locator[]; subs: IndexNode[] }
export interface BookIndex { letters: { letter: string; entries: IndexNode[] }[]; count: number; warnings: string[]; pages: Map<string, string> }

const DEFAULT_MAX = 3;

// ---------------------------------------------------------------- the source

function phrase(text: string): RegExp {
  const body = [...text].map(c =>
    c === " " ? "\\s+" : c === "'" || c === "’" ? "['’]" : c === "-" || c === "–" ? "[-–]" : c.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("");
  const flags = /\p{Lu}/u.test(text) ? "gu" : "giu";
  return new RegExp(`(?<![\\p{L}\\p{N}])${body}(?:s|es)?(?![\\p{L}\\p{N}])`, flags);
}

function parseFind(spec: string): Find {
  const s = spec.trim();
  const code = /^`([^`]+)`$/.exec(s);
  if (code) return { kind: "code", token: code[1]! };
  const re = /^\/(.+)\/([a-z]*)$/.exec(s);
  if (re) return { kind: "text", re: new RegExp(re[1]!, "gu" + re[2]!.replace(/[gu]/g, "")) };
  return { kind: "text", re: phrase(s) };
}

/** The display heading with its markup taken off: what a term is searched for by default. */
const plainHeading = (h: string) => h.replace(/\*([^*]+)\*/g, "$1");

export function parseIndexSource(source: string): IndexTerm[] {
  const terms: IndexTerm[] = [];
  let inComment = false;
  source.split("\n").forEach((raw, i) => {
    if (inComment) { if (raw.includes("-->")) inComment = false; return; }
    if (raw.trimStart().startsWith("<!--")) { inComment = !raw.includes("-->"); return; }
    const m = /^( *)- (.+)$/.exec(raw);
    if (!m) return;
    const [head, ...fields] = m[2]!.split(" | ");
    const term: IndexTerm = { heading: head!.trim(), finds: [], see: [], also: [], max: DEFAULT_MAX, subs: [], line: i + 1 };
    let findSpecs: string[] | undefined;
    for (const field of fields) {
      const kv = /^(find|in|see|also|def|max):\s*(.*)$/.exec(field.trim());
      if (!kv) throw new Error(`docs/book-index.md:${i + 1}: unknown field "${field}"`);
      const [, key, value] = kv;
      if (key === "find") findSpecs = value!.split(/\s*;\s*/).filter(Boolean);
      else if (key === "in") term.chapters = value!.split(/\s+/).filter(Boolean);
      else if (key === "see") term.see = value!.split(/\s*;\s*/).filter(Boolean);
      else if (key === "also") term.also = value!.split(/\s*;\s*/).filter(Boolean);
      else if (key === "def") term.def = value!.trim();
      else if (key === "max") term.max = Number(value);
    }
    if (!term.see.length) term.finds = (findSpecs ?? [plainHeading(term.heading)]).map(parseFind);
    if (findSpecs?.length === 0) term.finds = [];
    if (m[1]!.length > 0) {
      const parent = terms.at(-1);
      if (!parent) throw new Error(`docs/book-index.md:${i + 1}: a subentry needs an entry above it`);
      parent.subs.push(term);
    } else terms.push(term);
  });
  return terms;
}

// ---------------------------------------------------------- the chapters' text

interface Scan {
  text: string;          // the prose, with each inline code as U+FFFC
  pos: number[];         // html offset of each character of text
  emph: [number, number][];   // text ranges of <em> and <strong>
  heads: [number, number][];  // text ranges of <h2> and <h3>
  codes: { text: string; at: number; end: number; textPos: number; inHead: boolean }[];
  sections: { textPos: number; id: string; title: string }[];
}

const VOID = new Set(["img", "br", "hr", "input", "meta", "link", "wbr", "source", "col", "area", "base", "embed", "track"]);
const ENTITIES: Record<string, string> = { amp: "&", lt: "<", gt: ">", quot: '"', apos: "'", nbsp: " ", "#39": "'" };
const decode = (e: string) => {
  const name = e.slice(1, -1);
  if (name in ENTITIES) return ENTITIES[name]!;
  if (name.startsWith("#x")) return String.fromCodePoint(parseInt(name.slice(2), 16));
  if (name.startsWith("#")) return String.fromCodePoint(Number(name.slice(1)));
  return e;
};

function excluded(name: string, attrs: string, after: string): boolean {
  if (["pre", "h1", "aside", "script", "style", "svg"].includes(name)) return true;
  if (name === "figure" && /class="[^"]*\bcode\b/.test(attrs)) return true;
  if (name === "div" && /class="(fitch-proof|nd-rule|code-bar)/.test(attrs)) return true;
  if (name === "a" && /class="anchor"/.test(attrs)) return true;
  // the chapter's "Chapter N of ..." line and its Previous/Next navigation
  if (name === "p" && /^(<em>(Chapter \d+|Appendix [A-Z]) of |Previous:|Next:)/.test(after)) return true;
  return false;
}

function scan(html: string): Scan {
  const s: Scan = { text: "", pos: [], emph: [], heads: [], codes: [], sections: [] };
  const stack: { name: string; skip: boolean; code: boolean; textStart: number; htmlStart: number; codeText?: string }[] = [];
  let skip = 0, code = 0;
  const token = /<!--[\s\S]*?-->|<(\/?)([a-zA-Z][\w-]*)([^>]*)>|&[#\w]+;|[^<&]+|[<&]/g;
  let m: RegExpExecArray | null;
  const push = (chars: string, at: number, step: boolean) => {
    if (skip) return;
    if (code) { const c = stack.findLast(e => e.code)!; c.codeText = (c.codeText ?? "") + chars; return; }
    // one offset per UTF-16 unit, as the matches count them
    s.text += chars;
    for (let i = 0; i < chars.length; i++) s.pos.push(at + (step ? i : 0));
  };
  while ((m = token.exec(html))) {
    const t = m[0];
    if (t.startsWith("<!--")) continue;
    if (m[2]) {
      const name = m[2].toLowerCase();
      if (m[1]) {
        // a closing tag: pop to the matching element
        const i = stack.findLastIndex(e => e.name === name);
        if (i < 0) continue;
        while (stack.length > i) {
          const e = stack.pop()!;
          if (e.skip) skip--;
          if (e.code) {
            code--;
            if (!code && !skip) {
              s.codes.push({ text: (e.codeText ?? "").trim(), at: e.htmlStart, end: m.index + t.length, textPos: s.text.length, inHead: stack.some(x => x.name === "h2" || x.name === "h3") });
              s.text += "￼"; s.pos.push(e.htmlStart);
            }
          }
          if (!skip && (e.name === "em" || e.name === "strong")) s.emph.push([e.textStart, s.text.length]);
          if (!skip && (e.name === "h2" || e.name === "h3")) s.heads.push([e.textStart, s.text.length]);
        }
        continue;
      }
      if (VOID.has(name) || t.endsWith("/>")) continue;
      const isSkip = excluded(name, m[3]!, html.slice(m.index + t.length, m.index + t.length + 40));
      const isCode = name === "code" && !skip && !code;
      if ((name === "h2" || name === "h3") && !skip) {
        const id = /\bid="([^"]+)"/.exec(m[3]!)?.[1] ?? "";
        const inner = html.slice(m.index + t.length, html.indexOf(`</${name}>`, m.index));
        const title = inner.replace(/<a class="anchor"[\s\S]*?<\/a>/, "").replace(/<[^>]+>/g, "").replace(/&[#\w]+;/g, decode).trim();
        s.sections.push({ textPos: s.text.length, id, title });
      }
      stack.push({ name, skip: isSkip, code: isCode || (name === "code" && code > 0), textStart: s.text.length, htmlStart: m.index });
      if (isSkip) skip++;
      if (stack.at(-1)!.code) code++;
      continue;
    }
    if (t.startsWith("&") && t.length > 1) push(decode(t), m.index, false);
    else push(t, m.index, true);
  }
  return s;
}

// ------------------------------------------------------------------ matching

// def: 2 for an italic or bold occurrence, 1 for one in a heading, 0 otherwise
interface Occurrence { chapter: number; textPos: number; at: number; end: number; section: number; def: number }

const inside = (ranges: [number, number][], a: number, b: number, slack: number) =>
  ranges.some(([x, y]) => x <= a && b <= y && (y - x) - (b - a) <= slack);

function occurrences(term: IndexTerm, scans: Scan[], chapters: BookChapter[], names: Map<string, number>): Occurrence[] {
  const allowed = term.chapters ? new Set(term.chapters.map(c => {
    const i = names.get(c);
    if (i === undefined) throw new Error(`docs/book-index.md:${term.line}: no chapter named "${c}"`);
    return i;
  })) : undefined;
  const found: Occurrence[] = [];
  scans.forEach((s, ci) => {
    if (allowed && !allowed.has(ci)) return;
    const html = chapters[ci]!.html;
    // the first character at a place in the text: a whole entity, or both halves of a surrogate pair
    const wrap = (a: number) => {
      const at = s.pos[a]!;
      return { at, end: html[at] === "&" ? html.indexOf(";", at) + 1 : at + String.fromCodePoint(html.codePointAt(at)!).length };
    };
    const sectionAt = (p: number) => { let k = -1; for (let i = 0; i < s.sections.length && s.sections[i]!.textPos <= p; i++) k = i; return k; };
    for (const f of term.finds) {
      if (f.kind === "code") {
        for (const c of s.codes) {
          const first = c.text.split(/\s+/)[0]!;
          // `ring`, or a name in its namespace: `elementOrder.divides_order`
          if (first === f.token || first.startsWith(f.token + ".") || first.startsWith(f.token + "(") || (f.token.includes(" ") && c.text.startsWith(f.token)))
            found.push({ chapter: ci, textPos: c.textPos, at: c.at, end: c.end, section: sectionAt(c.textPos), def: c.inHead ? 1 : 0 });
        }
        // a heading that names the tactic in words: "Induction"
        const word = new RegExp(`(?<![\\p{L}\\p{N}_])${f.token.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?![\\p{L}\\p{N}_])`, "iu");
        for (const [x, y] of s.heads) {
          const m = word.exec(s.text.slice(x, y));
          if (m) found.push({ chapter: ci, textPos: x + m.index, ...wrap(x + m.index), section: sectionAt(x + m.index), def: 1 });
        }
      } else {
        f.re.lastIndex = 0;
        for (const m of s.text.matchAll(f.re)) {
          const a = m.index!, b = a + m[0].length;
          const def = inside(s.emph, a, b, 4) ? 2 : inside(s.heads, a, b, 1000) ? 1 : 0;
          found.push({ chapter: ci, textPos: a, ...wrap(a), section: sectionAt(a), def });
        }
      }
    }
  });
  // drop Solutions, and sort into book order
  return found.filter(o => {
    const sec = o.section >= 0 ? scans[o.chapter]!.sections[o.section]! : undefined;
    // the glossary restates definitions, and a chapter's opening summary italicizes for emphasis
    if ((!sec || /^glossary(-\d+)?$/.test(sec.id)) && o.def === 2) o.def = 1;
    return !sec || !/^solutions?(-\d+)?$/.test(sec.id);
  }).sort((x, y) => x.chapter - y.chapter || x.textPos - y.textPos);
}

/** Sections that mention much in passing: a chapter's opening summary, its
 * Exercises, its closing "Where Choice stands", the comparison with other
 * provers, and the glossary. A term is listed there only when it is listed
 * nowhere else. */
const minorSection = (id: string | undefined) =>
  id === undefined || /^(exercises|where-choice-(stands|enters)|coming-from-lean-isabelle-or-acl2|glossary)(-\d+)?$/.test(id);

// ------------------------------------------------------------------ the index

/** Word by word: "Cantor, Georg" before "Cantor–Bendixson theorem" before "Cantor's theorem". */
const sortKey = (h: string) => h.replace(/[`*]/g, "").replace(/^[^\p{L}\p{N}]+/u, "").normalize("NFD").replace(/\p{M}/gu, "")
  .replace(/ł/gi, "l").replace(/ø/gi, "o").toLowerCase()
  .replace(/['’]/g, "").replace(/\s*,\s*/g, "\u0001").replace(/[\s–-]+/g, " ").replace(/[()]/g, "");
const byKey = (a: { key: string; heading: string }, b: { key: string; heading: string }) =>
  a.key < b.key ? -1 : a.key > b.key ? 1 : a.heading < b.heading ? -1 : a.heading > b.heading ? 1 : 0;
const slug = (h: string) => "ix-" + sortKey(h).replace(/[^a-z0-9]+/g, "-").replace(/^-|-$/g, "");
/** A heading's HTML: `code` in code font, *words* in italics, ^{…} raised. */
export const headingHtml = (h: string) =>
  escape(h).replace(/`([^`]+)`/g, "<code>$1</code>").replace(/\*([^*]+)\*/g, "<em>$1</em>")
    .replace(/\^\{([^}]+)\}/g, "<sup>$1</sup>");

export function buildBookIndex(source: string, chapters: BookChapter[]): BookIndex {
  const terms = parseIndexSource(source);
  const scans = chapters.map(c => scan(c.html));
  const names = new Map(chapters.map((c, i) => [c.name, i]));
  const warnings: string[] = [];
  const inserts: { chapter: number; at: number; end: number; n: number }[] = [];
  let next = 1, count = 0;
  const headings = new Set(terms.map(t => t.heading));
  for (const t of terms) if (terms.filter(u => u.heading === t.heading).length > 1) warnings.push(`line ${t.line}: "${t.heading}" is listed twice`);

  const build = (term: IndexTerm, parent?: string): IndexNode => {
    count++;
    const full = parent ? `${parent} — ${term.heading}` : term.heading;
    for (const target of [...term.see, ...term.also])
      if (!headings.has(target)) warnings.push(`line ${term.line}: "${full}" refers to "${target}", which is not an entry`);
    const locators: Locator[] = [];
    if (term.finds.length) {
      const occ = occurrences(term, scans, chapters, names);
      if (!occ.length && !term.subs.length) warnings.push(`line ${term.line}: "${full}" occurs nowhere`);
      // group by section; the defining section first, then the busiest
      const groups = new Map<string, Occurrence[]>();
      for (const o of occ) { const k = `${o.chapter}:${o.section}`; groups.set(k, [...(groups.get(k) ?? []), o]); }
      const minor = (os: Occurrence[]) => minorSection(os[0]!.section >= 0 ? scans[os[0]!.chapter]!.sections[os[0]!.section]!.id : undefined);
      const has = (os: Occurrence[], d: number) => os.some(o => o.def === d);
      let defKey: string | undefined;
      if (term.def) {
        // in the chapter named: an italic or bold occurrence, else a section
        // named for the term, else the busiest section
        const ci = names.get(term.def);
        if (ci === undefined) warnings.push(`line ${term.line}: "${full}" has def: ${term.def}, not a chapter`);
        defKey = [...groups.entries()].filter(([k]) => k.startsWith(`${ci}:`))
          .sort(([, a], [, b]) => Number(has(b, 2)) - Number(has(a, 2)) || Number(minor(a)) - Number(minor(b)) || Number(has(b, 1)) - Number(has(a, 1)) || b.length - a.length)[0]?.[0];
      } else {
        // an italic or bold occurrence, the first; else a section named for the
        // term, outside the Introduction's tour, the busiest
        const intro = names.get("introduction");
        defKey = [...groups.keys()].find(k => has(groups.get(k)!, 2)) ??
          [...groups.entries()].filter(([, os]) => os.some(o => o.def))
            .sort(([, a], [, b]) => Number(a[0]!.chapter === intro) - Number(b[0]!.chapter === intro) || Number(minor(a)) - Number(minor(b)) || b.length - a.length)[0]?.[0];
      }
      const anyMajor = [...groups.values()].some(os => !minor(os));
      const ranked = [...groups.entries()].filter(([k, os]) => k === defKey || !anyMajor || !minor(os))
        .map(([k, os], i) => ({ k, os, i, score: (k === defKey ? 1e6 : 0) + os.length }))
        .sort((x, y) => y.score - x.score || x.i - y.i).slice(0, term.max)
        .sort((x, y) => x.i - y.i);
      for (const { k, os } of ranked) {
        const isDef = k === defKey;
        const o = (isDef && (os.find(x => x.def === 2) ?? os.find(x => x.def))) || os[0]!;
        const ch = chapters[o.chapter]!, sec = o.section >= 0 ? scans[o.chapter]!.sections[o.section]! : undefined;
        const n = next++;
        inserts.push({ chapter: o.chapter, at: o.at, end: o.end, n });
        locators.push({ n, page: ch.page, label: ch.label, anchor: sec?.id ?? "", section: sec?.title ?? ch.title, def: isDef, order: o.chapter * 1e7 + o.textPos });
      }
    }
    const subs = term.subs.map(s => build(s, term.heading)).sort(byKey);
    return { heading: term.heading, html: headingHtml(term.heading), key: sortKey(term.heading), id: slug(full), see: term.see, also: term.also, locators, subs };
  };
  // symbols (ω, ℵ₀) first, then the letters
  const symbol = (n: IndexNode) => !/^[a-z0-9]/.test(n.key);
  const nodes = terms.map(t => build(t)).sort((a, b) => Number(symbol(b)) - Number(symbol(a)) || byKey(a, b));
  const letters: BookIndex["letters"] = [];
  for (const node of nodes) {
    const c = node.key.charAt(0);
    const letter = /[a-z]/.test(c) ? c.toUpperCase() : "Symbols";
    if (letters.at(-1)?.letter !== letter) letters.push({ letter, entries: [] });
    letters.at(-1)!.entries.push(node);
  }
  // the chapters with their markers
  const pages = new Map<string, string>();
  chapters.forEach((c, ci) => {
    // wraps that share a start share their end, so they nest
    const starts = new Map<number, { end: number; ns: number[] }>();
    for (const x of inserts.filter(x => x.chapter === ci)) {
      const w = starts.get(x.at) ?? { end: x.end, ns: [] };
      w.ns.push(x.n); starts.set(x.at, w);
    }
    let h = c.html;
    for (const [at, { end, ns }] of [...starts].sort((a, b) => b[0] - a[0]))
      h = h.slice(0, at) + ns.map(n => `<ix-m data-n="${n}">`).join("") + h.slice(at, end) + "</ix-m>".repeat(ns.length) + h.slice(end);
    pages.set(c.page, h);
  });
  return { letters, count, warnings, pages };
}

// ---------------------------------------------------------------- the outputs

/** The index as JSON for scripts/build-book-pdf.py: entries with their markers. */
export function bookIndexJson(index: BookIndex): string {
  const node = (e: IndexNode): unknown => ({ html: e.html, id: e.id, see: e.see.map(headingHtml), also: e.also.map(headingHtml),
    locators: e.locators.map(l => ({ n: l.n, def: l.def })), subs: e.subs.map(node) });
  return JSON.stringify({ count: index.count, letters: index.letters.map(l => ({ letter: l.letter, entries: l.entries.map(node) })) }, null, 1) + "\n";
}

/** The body of the web page of the index. */
export function bookIndexPage(index: BookIndex): string {
  const ref = (target: string) => `<a href="#${slug(target)}">${headingHtml(target)}</a>`;
  const locs = (e: IndexNode) => {
    // one link per chapter, to where the term is defined there or first listed
    const byChapter = new Map<string, Locator>();
    for (const l of [...e.locators].sort((a, b) => a.order - b.order)) {
      const seen = byChapter.get(l.page);
      if (!seen || (l.def && !seen.def)) byChapter.set(l.page, l);
    }
    const parts = [...byChapter.values()].map(l => {
      const title = `${/^\d+$/.test(l.label) ? "Chapter " + l.label : l.label === "Intro" ? "Introduction" : "Appendix " + l.label}: ${l.section}`;
      const text = l.def ? `<strong>${l.label}</strong>` : l.label;
      return `<a href="${l.page}${l.anchor ? "#" + l.anchor : ""}" title="${escape(title)}">${text}</a>`;
    });
    let s = parts.length ? ", " + parts.join(", ") : "";
    if (e.see.length) s += `. <em>See</em> ${e.see.map(ref).join("; ")}`;
    if (e.also.length) s += `. <em>See also</em> ${e.also.map(ref).join("; ")}`;
    return s;
  };
  const entry = (e: IndexNode, sub = false): string =>
    `<li id="${e.id}"${sub ? "" : ' class="ix-entry"'}>${e.html}${locs(e)}${e.subs.length ? `<ul>${e.subs.map(s => entry(s, true)).join("")}</ul>` : ""}</li>`;
  const nav = index.letters.map(l => `<a href="#ix-letter-${l.letter.toLowerCase()}">${l.letter}</a>`).join(" ");
  return [
    "<h1>Index</h1>",
    "<p><em>Index of <a href=\"mathematics.html\">Mathematics in Grace17</a>.</em></p>",
    "<p>Each number after a term is a chapter (A and B are the appendices) and opens the section where the term appears; a bold number marks where the term is defined. The index of the PDF gives the same places as page numbers.</p>",
    `<p class="book-index-letters">${nav}</p>`,
    '<div class="book-index">',
    ...index.letters.map(l => `<h2 id="ix-letter-${l.letter.toLowerCase()}">${l.letter}</h2><ul>${l.entries.map(e => entry(e)).join("")}</ul>`),
    "</div>",
  ].join("\n");
}
