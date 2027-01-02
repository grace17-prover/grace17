// List the STAND-IN and FORWARD-placeholder definitions reachable by
// imports from blueprints/GRH/Proof/Main.g17, with the source declaration
// each stands for, whether a real definition of that source declaration is
// stated somewhere in blueprints/GRH (matched by the source name in the
// comments of non-stand-in definitions, or by a "Replaces <name>" note),
// and the modules that use it.
//
// Usage: node scripts/grh-standins.ts [--root blueprints/GRH/Proof/Main.g17] [--out FILE]
// Writes Markdown to stdout (or FILE).

import { readFileSync, readdirSync, statSync, writeFileSync } from "node:fs";
import { join, relative } from "node:path";

const args = process.argv.slice(2);
function opt(name: string, def: string): string {
  const i = args.indexOf(name);
  return i >= 0 && i + 1 < args.length ? args[i + 1] : def;
}
const repo = process.cwd();
const rootFile = opt("--root", "blueprints/GRH/Proof/Main.g17");
const outFile = opt("--out", "");
const blueprintDir = "blueprints/GRH";
// Directories other agents own (uses there are listed for the coordinator).
const foreign = (opt(
  "--foreign",
  "Proof/Endgame,Proof/Data,Proof/Seesaw/IndexTypes,Proof/Seesaw/BesselGeneric," +
    "Proof/Columns/ChainValuation,Proof/Heights,Proof/Rows,Proof/Filling,Proof/Selmer," +
    "Adelic/CuspForms,Analytic,LSeries,Measure",
)).split(",").filter((s) => s.length > 0);

function walk(dir: string, acc: string[]): string[] {
  for (const e of readdirSync(dir)) {
    const p = join(dir, e);
    const st = statSync(p);
    if (st.isDirectory()) walk(p, acc);
    else if (e.endsWith(".g17")) acc.push(p);
  }
  return acc;
}

type Decl = {
  kind: string;
  name: string;
  line: number;
  comment: string; // the contiguous comment block right above
  body: string; // the declaration text up to the next blank line
};
type Mod = { file: string; name: string; imports: string[]; header: string; decls: Decl[]; text: string };

const declRe = /^(def|predicate|structure)\s+([^\s(:]+)/;
function parse(file: string): Mod {
  const text = readFileSync(file, "utf8");
  const lines = text.split("\n");
  let name = "";
  const imports: string[] = [];
  const headerLines: string[] = [];
  let inHeader = true;
  const decls: Decl[] = [];
  for (let i = 0; i < lines.length; i++) {
    const l = lines[i];
    if (inHeader) {
      if (l.startsWith("--")) headerLines.push(l.slice(2).trim());
      else if (l.trim() !== "") inHeader = false;
    }
    let m = /^module\s+(\S+)/.exec(l);
    if (m) name = m[1];
    m = /^import\s+(\S+)/.exec(l);
    if (m) imports.push(m[1]);
    m = declRe.exec(l);
    if (m) {
      const c: string[] = [];
      for (let j = i - 1; j >= 0 && lines[j].startsWith("--"); j--) c.unshift(lines[j].slice(2).trim());
      const b: string[] = [];
      for (let j = i; j < lines.length && lines[j].trim() !== ""; j++) b.push(lines[j]);
      decls.push({ kind: m[1], name: m[2], line: i + 1, comment: c.join(" "), body: b.join("\n") });
    }
  }
  return { file, name, imports, header: headerLines.join(" "), decls, text };
}

const mods = new Map<string, Mod>();
for (const f of [...walk("blueprints", []), ...walk("lib", [])]) {
  const m = parse(f);
  if (m.name) mods.set(m.name, m);
}
const byFile = new Map<string, Mod>();
for (const m of mods.values()) byFile.set(relative(repo, m.file), m);

// Reachable modules.
const start = byFile.get(rootFile);
if (!start) throw new Error(`no module at ${rootFile}`);
const reach = new Set<string>([start.name]);
const queue = [start.name];
while (queue.length) {
  const n = queue.pop()!;
  for (const i of mods.get(n)?.imports ?? []) if (!reach.has(i) && mods.has(i)) { reach.add(i); queue.push(i); }
}
const grhMods = [...mods.values()].filter((m) => m.file.startsWith(blueprintDir + "/"));
const reachGrh = grhMods.filter((m) => reach.has(m.name));

const placeholderBody = (d: Decl): boolean => {
  const rhs = d.body.split(":=").slice(1).join(":=").trim();
  return rhs === "∅" || /placeholder/i.test(d.comment);
};

// Source declarations named in a comment: "File.lean, decl" and
// "File.lean (a, b, c)".
function sourceRefs(c: string): { file: string; decls: string[] }[] {
  const out: { file: string; decls: string[] }[] = [];
  const re = /([A-Za-z0-9_\/]+)\.lean(?:,\s*([\p{L}_][\p{L}\p{N}_.'₀-₉♭]*)|\s*\(([^)]*)\))?/gu;
  let m: RegExpExecArray | null;
  while ((m = re.exec(c))) {
    const file = m[1].split("/").pop()!;
    const decls: string[] = [];
    if (m[2]) decls.push(m[2].replace(/[.:]$/, ""));
    if (m[3]) for (const p of m[3].split(",")) {
      const w = /^\s*([\p{L}_][\p{L}\p{N}_.'₀-₉♭]*)/u.exec(p);
      if (w) decls.push(w[1]);
    }
    out.push({ file, decls });
  }
  return out;
}

type Entry = {
  module: string; name: string; line: number; kind: "STAND-IN" | "FORWARD";
  source: string; srcFile: string; srcDecl: string; body: string;
  real: string[]; abbreviates: string; uses: string[];
};

const entries: Entry[] = [];
const isMarked = (m: Mod, d: Decl): "STAND-IN" | "FORWARD" | null => {
  if (/STAND-IN/.test(d.comment)) return "STAND-IN";
  if (new RegExp(`STAND-IN\\s+${escape(d.name)}\\b|\\b${escape(d.name)} is a STAND-IN`).test(m.text)) return "STAND-IN";
  if (/\bFORWARD\b/.test(d.comment) && !/FORWARD \((real body|formula)\)/.test(d.comment) && placeholderBody(d)) return "FORWARD";
  if (/STAND-IN/.test(m.header) && /placeholder body/.test(m.header) && placeholderBody(d)) return "STAND-IN";
  return null;
};
function escape(s: string): string { return s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"); }

// Index of real (non-stand-in) definitions by the source names in their
// comments, and the "Replaces X" notes.
const realIndex = new Map<string, Set<string>>(); // srcDecl -> module.name
const replaces = new Map<string, Set<string>>(); // forward name -> module.name
const standinKeys = new Set<string>();
for (const m of grhMods) for (const d of m.decls) if (isMarked(m, d)) standinKeys.add(`${m.name}.${d.name}`);
for (const m of grhMods) {
  for (const d of m.decls) {
    const key = `${m.name}.${d.name}`;
    if (standinKeys.has(key)) continue;
    for (const r of sourceRefs(d.comment)) for (const s of r.decls) {
      const k = `${r.file}:${s}`;
      if (!realIndex.has(k)) realIndex.set(k, new Set());
      realIndex.get(k)!.add(key);
    }
    const rp = /Replaces\s+([A-Za-z_][\w]*)/g;
    let mm: RegExpExecArray | null;
    while ((mm = rp.exec(d.comment))) {
      if (!replaces.has(mm[1])) replaces.set(mm[1], new Set());
      replaces.get(mm[1])!.add(key);
    }
  }
  // Header notes "csNWX for X" (the csNW definitions that replace FORWARD names).
  const hp = /(csNW\w+) for (\w+)/g;
  let mm: RegExpExecArray | null;
  while ((mm = hp.exec(m.header))) {
    if (!replaces.has(mm[2])) replaces.set(mm[2], new Set());
    replaces.get(mm[2])!.add(`${m.name}.${mm[1]}`);
  }
}

for (const m of reachGrh) {
  for (const d of m.decls) {
    const kind = isMarked(m, d);
    if (!kind) continue;
    let refs = sourceRefs(d.comment);
    if (refs.length === 0 || refs.every((r) => r.decls.length === 0)) {
      // Header-level source list: pick the declaration whose name matches.
      const hr = sourceRefs(m.header);
      const bare = d.name.replace(/^[a-z]+[A-Z]{1,3}(?=[A-Z])/, "").toLowerCase();
      for (const r of hr) for (const s of r.decls) if (s.toLowerCase().replace(/^is/, "") === bare.replace(/^is/, "")) refs = [{ file: r.file, decls: [s] }];
    }
    const r0 = refs.find((r) => r.decls.length > 0) ?? refs[0];
    const srcFile = r0?.file ?? "";
    const srcDecl = r0?.decls[0] ?? "";
    const sm = /(STAND-IN[^:]*?(?:for|:)\s*|FORWARD[^.]*\.\s*)([^:]{0,160})/.exec(d.comment);
    const source = (sm ? sm[2] : d.comment.slice(0, 160)).trim();
    const real = new Set<string>();
    if (srcDecl) for (const k of realIndex.get(`${srcFile}:${srcDecl}`) ?? []) real.add(k);
    for (const k of replaces.get(d.name) ?? []) real.add(k);
    const rhs = d.body.split(":=").slice(1).join(":=").trim();
    let abbreviates = "";
    for (const k of real) { const n = k.split(".").pop()!; if (new RegExp(`^${escape(n)}\\(`).test(rhs)) abbreviates = k; }
    const uses: string[] = [];
    const wr = new RegExp(`(?<![\\w])${escape(d.name)}(?![\\w])`);
    for (const u of reachGrh) {
      if (u === m) continue;
      const code = u.text.split("\n").filter((l) => !l.startsWith("--")).join("\n");
      if (wr.test(code)) uses.push(u.name);
    }
    entries.push({ module: m.name, name: d.name, line: d.line, kind, source, srcFile, srcDecl, body: rhs, real: [...real], abbreviates, uses });
  }
}

// Header-level stand-in modules (their declarations carry no marks).
const headerMods = reachGrh.filter((m) => /Source:\s*STAND-IN for/.test(m.header));

const rel = (m: string) => mods.get(m)!.file.replace(/^blueprints\/GRH\//, "");
const isForeign = (mod: string) => foreign.some((f) => rel(mod).startsWith(f));
entries.sort((a, b) => b.uses.length - a.uses.length || a.module.localeCompare(b.module));

const out: string[] = [];
out.push("# Stand-ins and forward placeholders reachable from New.grh");
out.push("");
out.push(`Generated by \`node scripts/grh-standins.ts --out blueprints/GRH/STANDINS.md\` from \`${rootFile}\`` +
  ` (${reach.size} modules reachable, ${reachGrh.length} in ${blueprintDir}).`);
out.push("");
const pending = entries.filter((e) => !e.abbreviates);
out.push(`${entries.length} marked declarations: ${entries.filter((e) => e.kind === "FORWARD").length} FORWARD placeholders, ` +
  `${entries.filter((e) => e.kind === "STAND-IN").length} STAND-INs; ${entries.length - pending.length} already abbreviate a real definition, ` +
  `${pending.filter((e) => e.real.length > 0).length} have a real definition stated but not yet used, ` +
  `${pending.filter((e) => e.real.length === 0).length} have none stated.`);
out.push("");
out.push("Columns: the module and name; the source declaration it stands for; the real stated");
out.push("definition(s) found (matched by the source name in comments, or by a \"Replaces\" note);");
out.push("the reachable modules that use it (★ = a module another agent owns).");
out.push("");
out.push("| kind | module | name | source | real stated | status | uses |");
out.push("|---|---|---|---|---|---|---|");
for (const e of entries) {
  const status = e.abbreviates ? `abbreviates ${e.abbreviates.split(".").pop()}` : e.real.length ? "real exists: replace" :
    (e.body === "∅" ? "placeholder ∅; state real" : "state real");
  const uses = e.uses.map((u) => (isForeign(u) ? "★" : "") + u.replace(/^GRH\./, "")).join(", ");
  const src = (e.srcFile ? `${e.srcFile}.lean, ${e.srcDecl}` : e.source).replace(/\|/g, "\\|");
  out.push(`| ${e.kind} | ${e.module.replace(/^GRH\./, "")}:${e.line} | \`${e.name}\` | ${src} | ${e.real.map((r) => r.replace(/^GRH\./, "")).join(", ") || "—"} | ${status} | ${e.uses.length}: ${uses} |`);
}
out.push("");
out.push("## Modules stated wholesale as stand-ins (header \"Source: STAND-IN for …\")");
out.push("");
out.push("| module | source declarations stood in for | real stated elsewhere | importers (reachable) |");
out.push("|---|---|---|---|");
for (const m of headerMods) {
  const hr = sourceRefs(m.header.split("Encoding.")[0]);
  const found: string[] = [];
  const all: string[] = [];
  for (const r of hr) for (const s of r.decls) {
    all.push(`${r.file}.${s}`);
    const k = [...(realIndex.get(`${r.file}:${s}`) ?? [])].filter((x) => !x.startsWith(m.name + "."));
    if (k.length) found.push(`${s} → ${k.map((x) => x.replace(/^GRH\./, "")).join(", ")}`);
  }
  const importers = reachGrh.filter((u) => u.imports.includes(m.name)).map((u) => (isForeign(u.name) ? "★" : "") + u.name.replace(/^GRH\./, ""));
  out.push(`| ${m.name.replace(/^GRH\./, "")} | ${all.join(", ")} | ${found.join("; ") || "—"} | ${importers.join(", ")} |`);
}
out.push("");
const fu = new Map<string, string[]>();
for (const e of entries) if (!e.abbreviates) for (const u of e.uses) if (isForeign(u)) {
  if (!fu.has(u)) fu.set(u, []);
  fu.get(u)!.push(e.name);
}
out.push("## Uses in modules other agents own (for the coordinator)");
out.push("");
for (const [u, ns] of [...fu.entries()].sort()) out.push(`- ${u.replace(/^GRH\./, "")}: ${ns.map((n) => `\`${n}\``).join(", ")}`);
out.push("");
const unreached: string[] = [];
const byDir = new Map<string, number>();
for (const m of grhMods) {
  if (reach.has(m.name)) continue;
  const n = m.decls.filter((d) => isMarked(m, d)).length + (/Source:\s*STAND-IN for/.test(m.header) ? 1 : 0);
  if (n === 0) continue;
  unreached.push(`${m.name.replace(/^GRH\./, "")} (${n})`);
  const dir = rel(m.name).split("/").slice(0, rel(m.name).startsWith("Proof/") ? 2 : 1).join("/");
  byDir.set(dir, (byDir.get(dir) ?? 0) + n);
}
out.push("## Marked declarations not (yet) reachable from the root");
out.push("");
out.push("Modules with STAND-IN/FORWARD marks that the root does not import; they enter the");
out.push("path once a reachable definition is re-pointed to a real one built on them.");
out.push("By directory: " + [...byDir.entries()].sort().map(([d, n]) => `${d} ${n}`).join(", ") + ".");
out.push("");
out.push(unreached.join(", ") + ".");
out.push("");
const text = out.join("\n");
if (outFile) writeFileSync(outFile, text);
else process.stdout.write(text);
