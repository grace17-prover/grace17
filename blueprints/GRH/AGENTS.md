# Working on the GRH blueprint

Instructions for an agent given a task on this blueprint. The task names a
branch, a helper prefix, and what to state or prove; everything else is here.

## Setup

1. Node 24 or later. In a cloud container without it:
   `mkdir -p /tmp/n24 && cd /tmp/n24 && V=$(curl -sSfL https://nodejs.org/dist/latest-v24.x/SHASUMS256.txt | grep -o 'node-v[0-9.]*-linux-x64.tar.xz' | head -1) && curl -sSfLO https://nodejs.org/dist/latest-v24.x/$V && tar xf $V && cd -`,
   then put its `bin` first on `PATH` in every shell command (expand the
   glob once and reuse the real directory name).
2. `git fetch origin grant/grh-blueprint && git checkout -B <branch> origin/grant/grh-blueprint`, then `npm ci`.
3. Run g17 as `node --disable-warning=ExperimentalWarning bin/g17.ts …` from
   the repository root. Read `AGENTS.md`, `docs/agents.md`, the proving
   skill (`ls plugins/*/skills/*/SKILL.md .claude/skills/*/SKILL.md`), and
   this blueprint's `README.md` (conventions, Universes).
4. The working loop: `g17 check --json --no-states --heap 6144 --module-root blueprints <file>`
   (its `admitted` field lists what remains), `g17 goal`, `g17 suggest --tactic 'exact?'`,
   `g17 search`, `g17 signature`, and `g17 serve --heap 6144` for fast
   repeated checks (`docs/machine-interface.md`). A 15 GB machine runs at
   most two g17 processes at once.
5. The Lean source, read-only, for statements and proof ideas:
   `git clone --depth 1 https://github.com/lsernau/grh-lean /tmp/grh-lean`
   (`grh-compact/src/Lib`, `grh-compact/src/New`, `GUIDE.md`). Mathlib when
   a definition is needed: `git clone --depth 1 --filter=blob:none --sparse https://github.com/leanprover-community/mathlib4 /tmp/mathlib`
   and `git -C /tmp/mathlib sparse-checkout set Mathlib/<dirs>`.

## The scoreboard

The goal is a ZFC certificate of `New.grh`, layer 1's
`DirichletLNonvanishingRightOfHalf`. Its audit lists every admitted
theorem it still rests on:

    node --disable-warning=ExperimentalWarning bin/g17.ts audit --module-root blueprints \
      --theorem New.grh blueprints/GRH/Proof/Main.g17

Prefer work that removes entries from that list or replaces one entry by
smaller ones that are easier to prove. Run the audit before and after and
report both lists.

## Rules

- **Stating.** Statements in final form, every theorem admitted with
  `sorry`, definitions real and selector-free (the source's
  `Classical.choose` constructions become parameters, record fields,
  hypothesis bundles, or "the unique …" definitions with their
  well-definedness stated). Each statement carries a comment naming its
  source file and declaration. At most three imports per module. Search
  before defining (`g17 search 'name:<word>'`, grep `blueprints/GRH`);
  where an object from an unstated source group is needed, define a minimal
  local stand-in named with the task's prefix and a comment
  "STAND-IN for <source file, declaration>", and list it in the report.
- **Proving.** Statements are frozen unless the task says otherwise. If a
  statement is false or unprovable as written, leave it admitted and report
  it with a counterexample or the missing premise. Typical causes: a
  missing membership or function premise (the kernel leaves f(x)
  uninterpreted off a function's domain); argument order against a Cumulus
  predicate; `⧸` or arithmetic read in the wrong structure because no ring
  hypothesis is in scope.
- **Names.** Helpers carry the task's prefix; never define a name that
  already exists (`grep -rn "theorem <name> \|def <name> " blueprints lib`).
  Moving a theorem later in its file, unchanged, is fine (list moves).
- **Choice.** Any choice is allowed where useful (ZFC choice, Zorn via
  `lib/Grace/Cumulus/Set/Zorn`, the ZFG global selector inside proofs and
  helper definitions), but prefer a choice-free route when it is as easy.
  Frozen and final statements stay selector-free. No large cardinals.
- **Elaborator.** `≤`/`<` between operands placed in no ordered sort (even
  two bare variables) is an error: annotate `(x:R)`/`(x:N)` or place by a
  fact. An annotation lasts only for the theorem that writes it, so a
  formula elsewhere that needs a sort must place it itself; where a set
  or bound variable is placed by membership alone, write the relation it
  denotes (`relates(realLe, a, b)`). Natural literals `(0:N)` where real notation is in scope. No inline
  set-builders in theorem statements (name them). Subscripts in names parse
  as applications. Cumulus `determinant`/`characteristicPolynomial`/
  `permutationSign` only at natural index sets (use `matDet`/`matCharpoly`
  from `GRH.Matrix` otherwise); no ordering of a finite index set relies on
  `∈` unless the set is a natural.
- **Universes.** Categories of all rings and functor categories are
  formulated over the set of test rings in V(ω·2) with values in V(θ)
  (README, Universes).
- **Scope.** Edit only the files the task names (and new files it allows);
  other agents work on the rest in parallel.

## Git

- Commit per module or batch, with active, imperative messages
  ("blueprints: prove the … of the GRH port"). Never add a
  "Co-Authored-By" or "Generated with Claude" trailer.
- Push after each batch that checks: `git push -u origin <branch>`; push
  only to that branch; open no pull request (`gh` may be unauthenticated).
- Checkpoint so a session that ends without warning (a usage limit, a
  container restart) loses at most half an hour. Work in the target
  module, not in an untracked probe file; a probe you keep is committed
  under `blueprints/GRH/Scratch/`. Commit and push at least every 30
  minutes, and before every check, status run or audit that takes more
  than a few minutes, even when the module does not check yet: write
  `sorry` for the step that fails and say so in the message
  ("blueprints: checkpoint …, <theorem> unfinished"). A later round starts
  from your branch.
- If your branch `grant/grh-cloud-audit-<name>` already exists on origin
  when you start, a previous session was cut off: check it out instead of
  creating it from `origin/grant/grh-blueprint`, merge
  `origin/grant/grh-blueprint` into it, read its log, and continue.
- At the end: `git fetch origin && git merge origin/grant/grh-blueprint`
  (for a conflict in `blueprints/GRH/README.md` take either side), check
  every module you touched and its dependents (0 failed), stop any `serve`,
  run `node --disable-warning=ExperimentalWarning scripts/blueprint-status.ts --write blueprints/GRH`
  (it checks one directory at a time; allow 15–30 minutes), commit, push.
- The final status table must show no failed module. A change to a shared
  module can break modules that import it even when they look unrelated
  (an operand of `≤` read differently, a `linarith` that no longer
  closes). If a module you did not touch fails after your change, find the
  change that causes it and revert or restate it; if you cannot, revert
  that module's change before pushing and report the failure with the
  module, line and message.

## Report

Concise: branch and head commit; per module, theorems proved or stated
(before → after); the `New.grh` audit list before → after; false or
doubtful statements with the counterexample or missing premise; stand-ins;
choice use by module; moves; helpers worth promoting.
