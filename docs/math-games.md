# Games

*Chapter 18 of [Mathematics in Grace17](mathematics.md).*

A game is a set: pure strategies with a map saying who owns each, a table
of payoffs, and profiles that are points of a product of simplices. This
chapter computes two classical games by hand and then proves Nash's theorem,
that every finite game has an equilibrium in mixed strategies, through the
Brouwer fixed point theorem of chapter 16 and so through the room-and-door
count of chapter 12. The last part turns to games played move by move,
where strategies are functions on finite sequences and whether every game
has a winner turns out to be a question about the axiom of Choice.

## Strategic games and equilibria

In a strategic game the players pick strategies at once, and each gets a
payoff depending on all the picks. An *equilibrium* is a choice of
strategies from which no player gains by changing only their own. Cumulus
encodes a finite game with few sets. The pure strategies of all the
players together are numbered 0, 1, …, n − 1, so the set of them is the
natural number n. A function `blk : n → m` sends each pure strategy to the
player in m who owns it, and the strategies of player p form its *block*:

```g17 fragment
def blockSet (n blk p : Set) : Set := { i ∈ n | blk(i) = p }
```

A profile is a function x from n to [0, 1], with x(i) the probability that
the owner of i plays i; a pure profile puts 1 on one strategy of each
player. The payoffs are a family V, where V(i)(x) is the payoff to the
owner of i for playing i while everyone else plays as in x. This is Nash's
1951 setup: a game is known through the payoff of each pure strategy.

Take the Prisoner's Dilemma. Two suspects are questioned separately, and
each may cooperate by staying silent or defect by testifying. The first
payoff in each cell is the row player's:

| | Cooperate | Defect |
|---|---|---|
| **Cooperate** | 3, 3 | 0, 5 |
| **Defect** | 5, 0 | 1, 1 |

In the encoding, n = 4 and m = 2: strategies 0 and 1 are the row player's
cooperate and defect, strategies 2 and 3 the column player's, and
blk = {(0, 0), (1, 0), (2, 1), (3, 1)}. Against a column player who
cooperates with probability q, the row player's two strategies pay

  V(0)(x) = 3q + 0·(1 − q) = 3q,  V(1)(x) = 5q + 1·(1 − q) = 4q + 1.

Defecting pays more whatever the other player does: defection *strictly
dominates* cooperation, for both players by symmetry. So (defect, defect)
is the only profile from which neither wants to move, since at any other a
cooperating player gains by defecting. Yet both prefer (cooperate,
cooperate), 3 each, to the equilibrium, 1 each. That is the dilemma.

In Matching Pennies the row player wins a point if the coins match:

| | Heads | Tails |
|---|---|---|
| **Heads** | 1, −1 | −1, 1 |
| **Tails** | −1, 1 | 1, −1 |

No pure profile is an equilibrium: at every cell the loser gains by
turning their coin over, and the deviations go round a cycle.

To say "no one gains by changing", the library compares each pure
strategy with its owner's *expected payoff*, `expectedPayoff(n, blk, V, p)`,
the sum of x(i)·V(i)(x) over the block of p. Profiles are the points of
the *product of simplices*, the cube points summing to 1 on every block:

```g17 fragment
def simplexProduct (n m blk : Set) : Set :=
  { x ∈ unitCube(n) | ∀ p ∈ m, blockSum(n, blk, p)(x) = (1:R) }

predicate Equilibrium (n m blk V x : Set) :=
  x ∈ simplexProduct(n, m, blk) ∧ ∀ i ∈ n, (V(i)(x):R) ≤ (expectedPayoff(n, blk, V, blk(i))(x):R)
```

They are in `Grace.Cumulus.FixedPoint.BlockSimplex` and
`Grace.Cumulus.GameTheory.NashDeviation`, and `(V(i)(x):R)` reads V(i)(x)
as a real, as in chapter 4. So x is an equilibrium when no pure strategy
pays its owner more than the owner expects. At (defect, defect),
x = (0, 1, 0, 1), the row player has V(0) = 0 ≤ 1 and V(1) = 1 ≤ 1.

`pureProfile(n, R)` is the profile that plays the strategies in R with
probability one. Choosing one strategy `rep(q)` of each player q gives a
point of the product, `pureProfile.in_product`, so each block sums to one:

```g17 import=Grace.Cumulus.GameTheory.PureProfile
theorem pure_profile.block_sum (n : Nat) (m blk rep p : Set)
  requires blkFunction : blk : n → m
  requires repFunction : rep : m → n
  requires section : ∀ q ∈ m, blk(rep(q)) = q
  requires hp : p ∈ m
  shows blockSum(n, blk, p)(pureProfile(n, functionImage(rep, m, n))) = (1:R)
proof
  have profile := pureProfile.in_product with blkFunction, repFunction, section
  exact simplexProduct.block_sum with profile, hp
```

`section` says that `rep(q)` belongs to q; `functionImage(rep, m, n)` is
the set of chosen strategies. *Try it.* Put the cursor after the `have` and
read `profile`; then delete the hypothesis `section` and read what fails.

## Mixed strategies

Matching Pennies has no pure equilibrium, but it has an obvious way to
play: toss the coin. A *mixed strategy* is a probability distribution on a
player's pure strategies, and a mixed profile, one for each player, is
exactly a point of `simplexProduct(n, m, blk)`. For a 2×2 game it is
(p, 1 − p, q, 1 − q), with p and q in [0, 1].

For Matching Pennies, with q the probability that the column player
shows heads, the row player's strategies pay on average

  V(0)(x) = q − (1 − q) = 2q − 1,  V(1)(x) = −q + (1 − q) = 1 − 2q,

and with p the probability that the row player shows heads, the column
player's strategies pay 1 − 2p (heads) and 2p − 1 (tails).

The key to computing equilibria is the *indifference principle*: at an
equilibrium, every pure strategy used with positive probability earns
exactly its owner's expected payoff E. On paper: the terms
x(i)·(V(i)(x) − E) over the block add up to 0, since the weights add up to
1 and E is their weighted average (`deviationTerms.sum_zero`). At an
equilibrium each term is ≤ 0, and nonpositive terms with sum zero are all
zero, so x(i) > 0 forces V(i)(x) = E. A strategy strictly worse than
another of the same player is never used.

<!-- VERIFY: blocks checked on grant/cumulus-games (PR #103); recheck after merge -->

The library states the principle as `Equilibrium.support` in
`Grace.Cumulus.GameTheory.Indifference`, with its consequence
`Equilibrium.unused_of_worse`:

```g17 fragment
theorem Equilibrium.support (n : Nat) (m blk V x i : Set)
  requires blkFunction : blk : n → m
  requires family : ∀ i ∈ n, CubeFunctionContinuous(V(i), n)
  requires equilibrium : Equilibrium(n, m, blk, V, x)
  requires hi : i ∈ n
  requires used : (0:R) < (x(i):R)
  shows (V(i)(x):R) = (expectedPayoff(n, blk, V, blk(i))(x):R)
```

The converse, `Equilibrium.of_support`, says that a profile in which every
used strategy is a best reply within its block is an equilibrium. So two
used strategies of the same player pay the same:

```g17 import=Grace.Cumulus.GameTheory.Indifference
theorem indifference.equal_payoffs (n : Nat) (m blk V x i j : Set)
  requires blkFunction : blk : n → m
  requires family : ∀ i ∈ n, CubeFunctionContinuous(V(i), n)
  requires equilibrium : Equilibrium(n, m, blk, V, x)
  requires hi : i ∈ n
  requires hj : j ∈ n
  requires same : blk(i) = blk(j)
  requires usedI : (0:R) < (x(i):R)
  requires usedJ : (0:R) < (x(j):R)
  shows (V(i)(x):R) = (V(j)(x):R)
proof
  have atI := Equilibrium.support with blkFunction, family, equilibrium, hi, usedI
  have atJ := Equilibrium.support with blkFunction, family, equilibrium, hj, usedJ
  rw same at atI
  rw [atI, atJ]
```

*Try it.* Delete `rw same at atI` and read the goal: the two expectations
are for different blocks until `same` identifies them.

This settles both examples. In the Prisoner's Dilemma cooperation always
pays less than defection, so no equilibrium uses it at all: the only
equilibrium, pure or mixed, is (defect, defect). In Matching Pennies, if
q > ½ then V(0) > V(1), so p = 1; then tails pays the column player more,
so q = 0, a contradiction. So q = ½, the case q < ½ being the mirror image,
and likewise p = ½. At (½, ½; ½, ½) all four pure strategies pay 0, the
expectation, so it is the unique equilibrium. Each player's mixture makes
the *other* indifferent: that is what mixing is for. None of this needs a
fixed point theorem; existence in general is another matter.

For 2×2 games the library packages all of this in
`Grace.Cumulus.GameTheory.Bimatrix`. Strategies 0 and 1 are the row
player's and 2 and 3 the column player's, the profile
(p, 1 − p, q, 1 − q) is `mixedProfile(p, q)`, and
`twoByTwo.equilibrium_iff` turns "is an equilibrium" into four
inequalities, one for each strategy that might be used. In the
coordination game, where both players get 1 when they match and 0
otherwise, both playing their first strategy is an equilibrium, and each
inequality is a line of arithmetic:

```g17 import=Grace.Cumulus.GameTheory.Bimatrix
theorem coordination.both_first
  shows Equilibrium(4, 2, twoByTwoBlocks, twoByTwoPayoffs((1:R), (0:R), (0:R), (1:R), (1:R), (0:R), (0:R), (1:R)), mixedProfile((1:R), (1:R)))
proof
  have real : (1:R) ∈ ℝ by typecheck
  have lower : (0:R) ≤ (1:R) by linarith
  have upper : (1:R) ≤ (1:R) by linarith
  have unit : (1:R) ∈ closedInterval((0:R), (1:R)) by exact closedInterval.membership.backward with ⟨real, lower, upper⟩
  have iff := twoByTwo.equilibrium_iff at (1:R), (0:R), (0:R), (1:R), (1:R), (0:R), (0:R), (1:R), (1:R), (1:R) with unit, unit
  apply iff.backward
  refine ⟨?_, ?_, ?_, ?_⟩
  . intro positive
    linarith
  . intro below
    linarith
  . intro positive
    linarith
  . intro below
    linarith
```

*Try it.* Make the row player's payoff for (first, first) −1 instead of 1:
change the first `(1:R)` in the statement to `-(1:R)`, and the first
argument of `twoByTwo.equilibrium_iff` likewise. The first `linarith`
fails: when the column player plays first, the row player's second
strategy pays 0 > −1, so the first is no longer a best reply.

The two examples are `prisonersDilemma` and `matchingPennies`, with
strategy 0 being *cooperate* and *heads*. Their theorems say exactly
what the argument above found. `prisonersDilemma.equilibrium_iff`: x is
an equilibrium exactly when x = `mixedProfile((0:R), (0:R))`, probability
0 of cooperating. `matchingPennies.equilibrium_iff`: exactly when
x = `mixedProfile((1:R) / (2:R), (1:R) / (2:R))`. And
`matchingPennies.no_pure_equilibrium` rules out the four pure profiles:

```g17 import=Grace.Cumulus.GameTheory.MatchingPennies
theorem pennies.heads_heads
  shows ¬Equilibrium(4, 2, twoByTwoBlocks, matchingPennies, mixedProfile((1:R), (1:R)))
proof
  have heads : (1:R) = (0:R) ∨ (1:R) = (1:R) by simp
  exact matchingPennies.no_pure_equilibrium at (1:R), (1:R) with heads, heads
```

None of these uses Choice: their audits report ZF.

## Nash's theorem

**Theorem (Nash, 1951).** Every finite game has an equilibrium in mixed
strategies.

The library states it, as `nash.exists_equilibrium` in
`Grace.Cumulus.GameTheory.NashDeviation`, for any game whose payoffs are
continuous on the cube, in the largest coordinate distance, with a point
`a` of the product as evidence that every player has a strategy:

```g17 fragment
theorem nash.exists_equilibrium (n : Nat) (m blk V a : Set)
  requires blkFunction : blk : n → m
  requires ha : a ∈ simplexProduct(n, m, blk)
  requires family : ∀ i ∈ n, CubeFunctionContinuous(V(i), n)
  shows ∃ x, Equilibrium(n, m, blk, V, x)
```

![On the left, the Matching Pennies table: rows H and T for player 1, columns H and T for player 2, entries 1, −1 on the diagonal and −1, 1 off it, with four arrows circling the centre of the table from cell to cell, one for each profitable deviation, above the note no pure equilibrium; on the right, the unit square of mixed strategies p and q with player 1's best response as a teal step curve and player 2's as a blue step curve, both jumping at ½ and crossing only at a red point (½, ½) labelled Nash equilibrium](images/book/games.svg "Matching Pennies. The best responses chase each other around the table, so no pure strategy pair is stable, but the mixed best responses cross at exactly one point, the Nash equilibrium (½, ½).")

Nash's second proof, the one in his 1951 paper and in the library, moves
every profile toward better replies. The *gain* of a pure strategy i at x is
how much it beats its owner's expectation, or zero:

  gain(i)(x) = max(0, V(i)(x) − E(x)),

where E is the owner's expected payoff. *Nash's map* adds each gain to
its coordinate and rescales each block to sum to 1 again:

  nashMap(x)(i) = (x(i) + gain(i)(x)) / (1 + G(x)),

where G is the total gain of the block of i (`gain`, `totalGain`,
`nashMap` in `Grace.Cumulus.GameTheory.NashMap`). It is continuous, being
built from the payoffs by sums, products, maxima, and reciprocals
(`nashMap.continuous`), and it keeps the product (`nashMap.preserves`), so
Brouwer's theorem gives it a fixed point.

A fixed point is an equilibrium. On paper: at a fixed point,
x(i)·(1 + G) = x(i) + gain(i), so gain(i) = x(i)·G (`nashMap.fixed_gain`).
If G > 0, every strategy with x(i) > 0 has V(i)(x) > E, and some strategy
in the block has x(i) > 0 (`simplexProduct.positive_coordinate`), so the
terms x(i)·(V(i)(x) − E) are ≥ 0 with one > 0, yet they sum to zero
(`deviationTerms.sum_zero`). So G = 0 (`nash.total_gain_zero`), every gain
is 0, and no pure strategy beats its owner's expectation (`nash.no_gain`).
Here is the library's proof of `nash.equilibrium` from those pieces:

```g17 import=Grace.Cumulus.GameTheory.NashEquilibrium
theorem nash.via_brouwer (n : Nat) (m blk V a : Set)
  requires blkFunction : blk : n → m
  requires ha : a ∈ simplexProduct(n, m, blk)
  requires family : ∀ i ∈ n, CubeFunctionContinuous(V(i), n)
  shows ∃ x ∈ simplexProduct(n, m, blk), ∀ i ∈ n, (V(i)(x):R) ≤ (expectedPayoff(n, blk, V, blk(i))(x):R)
proof
  have continuous := nashMap.continuous at n, blk, V with family
  have preserves := nashMap.preserves with blkFunction, family
  obtain ⟨x, hx, fixed⟩ := brouwer.simplexProduct_of_cube with blkFunction, ha, continuous, preserves
  witness x
  constructor
  . exact hx
  . intros i hi
    exact nash.no_gain with blkFunction, family, hx, fixed, hi
```

`nashMap(n, blk, V)` maps the whole cube and keeps the product, and
`brouwer.simplexProduct_of_cube` gives such a map a fixed point in the
product, by a retraction onto the product and `brouwer.cube`.

*Try it.* Put the cursor after the `obtain` and read `fixed`. Then replace
the last line by `exact?` and see whether it finds `nash.no_gain`.

**The thread back through the book.** `brouwer.cube` is the theorem of
chapter 16: every continuous map of [0, 1]ⁿ to itself has a fixed point.
Its proof finds a completely labelled Kuhn simplex on finer and finer grids,
and Kuhn's lemma is proved by induction on the dimension, each step being
the room-and-door count `handshake` of chapter 12. So a parity argument
about finite sets of pairs, compactness in the cube, and a map built from
real arithmetic combine into an existence theorem in economics.

**Games given by tables.** In a *polymatrix* game each player plays a
two-player game against each other player, and the payoff of i is the sum
of table entries T(i)(j)·x(j) over the strategies j of the other players:
`polymatrixPayoff(n, blk, T, i)`, in the family
`polymatrixPayoffs(n, blk, T)`. A two-player (bimatrix) game, such as the
two above, is the case m = 2. The library states the equilibrium as no
profitable deviation:

```g17 fragment
theorem polymatrix.equilibrium (n : Nat) (m blk T rep : Set)
  requires blkFunction : blk : n → m
  requires repFunction : rep : m → n
  requires section : ∀ q ∈ m, blk(rep(q)) = q
  requires table : T : n → functionSpace(n, ℝ)
  shows ∃ x ∈ simplexProduct(n, m, blk), ∀ p ∈ m, ∀ z ∈ simplexProduct(n, m, blk), (∀ j ∈ n, blk(j) ≠ p → z(j) = x(j)) → (expectedPayoff(n, blk, polymatrixPayoffs(n, blk, T), p)(z):R) ≤ (expectedPayoff(n, blk, polymatrixPayoffs(n, blk, T), p)(x):R)
```

Its proof anchors Nash's theorem at the pure profile of the strategies
`rep(q)`, and turns `Equilibrium` into this deviation form by
`nash.no_deviation`: comparing with pure strategies is enough, because
expected payoff is linear in a player's own mixture and, in a polymatrix
game, a player's payoffs do not depend on their own coordinates
(`polymatrixPayoff.independent`). The two exercises take those steps one at
a time. With three or more players a general payoff table is not
polymatrix; `nash.exists_equilibrium` covers it once its payoffs are
written as continuous functions on the cube, which the library does not yet
package.

**No Choice needed.** A proof of Brouwer's theorem has to pick one
completely labelled cell at each grid scale, and the easy way to write
that is "choose one". Cumulus instead takes the *lexicographically least*
such cell: the cells of a grid are finite lists of naturals, and
`lexLeast` in `Grace.Cumulus.Nat.LexLeast` names the least member of any
inhabited set of them by a unique description, with no Choice at all. So
`brouwer.cube`, and with it `nash.exists_equilibrium` and
`polymatrix.equilibrium`, are theorems of ZF, and their axiom audits say
so. Nash's theorem needs no Choice, and the audit is the proof of that
claim.
<!-- VERIFY: audits show ZF (book-gaps PR #101) -->

## Games of perfect information

<!-- VERIFY: blocks checked on grant/cumulus-games (PR #103); recheck after merge -->

In chess the players move in turn and see every move: the game has
*perfect information*. As a set, it is a set P of positions, a set
E ⊆ P × P of moves, a map saying whose turn it is, and an outcome (win,
draw, or loss) at each position with no move. Every sequence of moves is
finite exactly when the converse of E is well-founded on P.

**Theorem (Zermelo).** In a finite game of perfect information with
outcomes win, draw, and loss, exactly one of the following holds: the first
player can force a win, the second player can force a win, or each can
force at least a draw.

The theorem is traced to Zermelo's 1913 paper applying set theory to
chess. The proof is *backward induction*. A terminal position has its
outcome as its value, and any other position has the best value among its
successors for the player to move: the maximum for the first player, the
minimum for the second. That is a definition by well-founded recursion, as
in chapter 15, along the move relation instead of ∈. With the outcomes
coded as the naturals 0, 1, 2, the maximum of the successor values is their
union and the minimum their intersection, since von Neumann naturals are
ordered by inclusion. A strategy that always moves to a successor of the
same value guarantees the value, by well-founded induction.

In `Grace.Cumulus.GameTheory.Zermelo` a game is `GameGraph(P, E)`, moves
plus well-foundedness; `o(p)` is 0 where I moves and 1 where II moves;
`u(p)` is the outcome 0 (II wins), 1 (draw) or 2 (I wins) at a terminal
position; `gameValue` is the backward-induction value, and
`outcome(P, E, o, u, σ, τ, p)` is the outcome when σ plays against τ from p.
The theorem is `zermelo.trichotomy`, and `zermelo.exclusive` says the three
cases exclude each other. Here is one consequence: either I can force at
least a draw, or II can force a win.

```g17 import=Grace.Cumulus.GameTheory.Zermelo
theorem zermelo.draw_or_loss (P E o u p : Set)
  requires game : GameGraph(P, E)
  requires finite : Finite(P)
  requires owners : o : P → 2
  requires payoffs : u : P → 3
  requires hp : p ∈ P
  shows (∃ σ, StrategyFor(P, E, o, 0, σ) ∧ ∀ τ, StrategyFor(P, E, o, 1, τ) → 1 ≤ outcome(P, E, o, u, σ, τ, p)) ∨
        (∃ τ, StrategyFor(P, E, o, 1, τ) ∧ ∀ σ, StrategyFor(P, E, o, 0, σ) → outcome(P, E, o, u, σ, τ, p) = 0)
proof
  have three := zermelo.trichotomy with game, finite, owners, payoffs, hp
  rcases three with win | loss | draw
  . left
    obtain ⟨σ, hσ, all⟩ := win
    witness σ
    constructor
    . exact hσ
    . intros τ hτ
      have two := all with τ, hτ
      rw two
      arith
  . right
    exact loss
  . left
    exact draw.left
```

*Try it.* Delete `arith` and read the goal left open: `1 ≤ 2`. The
outcomes are the naturals 0, 1, 2.

A strategy is a function from positions to positions picking a legal
move wherever its owner moves, so picking a value-preserving move
everywhere looks like a choice. For a countable game it is free: code the
positions by naturals and take the optimal move with the least code
(`leastCoded`). So `zermelo` and `zermelo.trichotomy` are theorems of ZF,
and `zermelo.countable` drops finiteness for countably many positions.
With uncountably many positions the natural proof uses Choice, unless
strategies become *quasi-strategies*, relations allowing every optimal
move.

## Infinite games

<!-- VERIFY: blocks checked on grant/cumulus-games (PR #103); recheck after merge -->

In an infinite game players I and II take turns choosing elements of a set
A forever, and I wins when the play lies in a set W fixed in advance. A
play is a function ℕ → A, a position of length k a function k → A, the
play passes through p when p ⊆ x, and a strategy is a function from
positions to A. The game is *determined* if some player has a winning
strategy, and W is *open* if every play in W has a beginning all of whose
continuations are in W.

**Theorem (Gale–Stewart, 1953).** Every open game is determined.

The idea: the positions from which I can force a win form the least set
containing the positions already won and closed under "I has a move into
the set" and "every move of II stays in it", the least fixed point
`leastFixedPoint` of Knaster–Tarski (`Grace.Cumulus.FixedPoint.KnasterTarski`).
If the empty position is in it, I wins by staying in it; if not, II wins
by staying out, and by openness a play in W would have entered it.

In `Grace.Cumulus.GameTheory.GaleStewart` the set is
`forcedPositions(A, W)`, the least fixed point of `forceOperator(A, W)`,
which is monotone (`forceOperator.monotone`). The two halves of the
argument are `forcedPositions.wins_I` and `forcedPositions.wins_II`, and
together they give

```g17 fragment
theorem galeStewart (A W : Set)
  requires inhabited : Nonempty(A)
  requires open : OpenPlays(A, W)
  shows Determined(A, W)
```

Starting from the empty position:

```g17 import=Grace.Cumulus.GameTheory.GaleStewart
theorem forcedPositions.start (A W : Set)
  requires inhabited : Nonempty(A)
  requires open : OpenPlays(A, W)
  shows (∅ ∈ forcedPositions(A, W) → ∃ σ ∈ strategies(A), WinsI(A, W, σ, ∅)) ∧
        (∅ ∉ forcedPositions(A, W) → ∃ τ ∈ strategies(A), WinsII(A, W, τ, ∅))
proof
  obtain ⟨empty, emptyLength⟩ := finSeqs.empty at A
  constructor
  . intro forced
    exact forcedPositions.wins_I with inhabited, forced
  . intro outside
    exact forcedPositions.wins_II with inhabited, open, empty, outside
```

*Try it.* Delete the line `requires open : OpenPlays(A, W)`. The first
half still checks and the error is at the second `exact`: only II's half
uses openness.

Here, unlike in Zermelo's theorem, Choice does real work. I's strategy
from a position where II moves combines a winning strategy for each
reply, and II's strategy picks, at each unforced position, a move to
another unforced one. The audit of `galeStewart` reports Choice, and for
an arbitrary set of moves that cannot be helped. Let I play a nonempty
set from some family, let II answer with a move, and let I win if II's
answer is not in I's set. This game is open for I. I cannot win, since
against any one first move II just names an element of it. So if the game
is determined, II has a winning strategy, and that strategy, read at
I's first moves, is a choice function on the family. When A is ℕ, or any
well-ordered set, "the least good move" replaces each choice, as in
Zermelo's theorem.

Martin proved in 1975 that every Borel game is determined, and Friedman
had shown that any proof must use Replacement essentially, iterating the
power set uncountably often: a statement about sequences of naturals that
needs the high levels of the cumulative hierarchy of chapter 15.

## A game that no one wins

<!-- VERIFY: blocks checked on grant/cumulus-games (PR #103); recheck after merge -->

**Theorem (with Choice).** There is a set W ⊆ 2<sup>ℕ</sup> such that neither
player has a winning strategy in the game with winning set W.

There are 2<sup>ℵ₀</sup> strategies, functions from the countable set of finite
binary sequences to 2. Well-order them in the least order type κ (chapter
15's well-ordering theorem) and spoil them one at a time. At stage α there
are 2<sup>ℵ₀</sup> plays consistent with the strategy σ<sub>α</sub>, since the opponent's moves
are free, and fewer than 2<sup>ℵ₀</sup> plays have been used, since α < κ. So pick
an unused play b<sub>α</sub> consistent with σ<sub>α</sub> played by I, and keep it out of W;
then pick an unused play a<sub>α</sub> consistent with σ<sub>α</sub> played by II, and put it
into W. No strategy
wins for I, since σ<sub>α</sub> as I's strategy allows b<sub>α</sub> ∉ W, and none wins for II,
since σ<sub>α</sub> as II's strategy allows a<sub>α</sub> ∈ W.

Cumulus has no 2<sup>ℵ₀</sup> as an object, and needs none: κ is the least ordinal
in bijection with the strategies (`WellOrder.exists`, `Ordinal.least`), and
Cantor–Schröder–Bernstein shows no smaller ordinal dominates them.
The library follows this proof in `Grace.Cumulus.GameTheory.NonDetermined`,
with one simplification: a<sub>α</sub> is taken among the plays that open
differently from b<sub>α</sub>, so a<sub>α</sub> ≠ b<sub>α</sub> is automatic. The counting lemmas are
ZF. `consistentPlaysI.large` says every strategy for I is followed by at
least as many plays as there are plays, since y ↦ "σ's moves interleaved
with y" is one-to-one. The theorem is

```g17 fragment
theorem nonDetermined.exists
  shows ∃ W, W ⊆ plays(2) ∧ ¬Determined(2, W)
```

and here is half of what it says, unfolded:

```g17 import=Grace.Cumulus.GameTheory.NonDetermined
theorem nonDetermined.no_winner_for_I
  shows ∃ W, W ⊆ plays(2) ∧ ¬(∃ σ ∈ strategies(2), WinsI(2, W, σ, ∅))
proof
  obtain ⟨W, inside, undetermined⟩ := nonDetermined.exists
  witness W
  constructor
  . exact inside
  . intro win
    apply undetermined
    unfold Determined
    left
    exact win
```

*Try it.* Replace `left` by `right`. The goal becomes II's half, and the
last `exact` now fails, because `win` is a winning strategy for I.
<!-- VERIFY: this Try-it was not run through g17 -->

Here Choice cannot be avoided. The *axiom of determinacy*, that every game
on ℕ is determined, contradicts Choice, and by Woodin ZF with it is
consistent if ZFC with infinitely many Woodin cardinals is. Granted that,
ZF cannot prove an undetermined game exists: a real use of Choice, where
Brouwer's was a convenience.

## Nim

<!-- PENDING: games campaign G5 (natXor, grundy.zero_iff, nim.bouton) -->

In Nim a move removes any positive number of counters from one heap, and
the player who cannot move loses. By Zermelo someone can force a win.

**Theorem (Bouton, 1901).** A Nim position is a loss for the player to move
exactly when the nim-sum of its heaps is 0, where the nim-sum is binary
addition without carries (bitwise exclusive or).

For heaps 1, 2, 3 the nim-sum is 01 ⊕ 10 ⊕ 11 = 00, so the player to move
loses. For heaps 3, 4, 5 it is 011 ⊕ 100 ⊕ 101 = 010, and the winning move
takes a heap with a 1 in the highest place where the nim-sum has one, here
3 = 011, down to 3 ⊕ 2 = 1, leaving nim-sum 001 ⊕ 100 ⊕ 101 = 0. That is the
proof: from nim-sum 0 every move makes it nonzero, and from a nonzero
nim-sum some move makes it 0.

Sprague and Grundy extended this to every finite impartial game: the
Grundy value of a position, by well-founded recursion, is the *mex* (least
natural not in the set) of its successors' values, and the position is
lost for the player to move exactly when its value is 0. Cumulus has no
bitwise arithmetic yet; the nim-sum will be defined by halving.

## Exercises

First, start Nash's theorem at a pure profile, for any continuous game.

```g17 import=Grace.Cumulus.GameTheory.Polymatrix exercise
theorem exercise.nash_from_pure (n : Nat) (m blk V rep : Set)
  requires blkFunction : blk : n → m
  requires repFunction : rep : m → n
  requires section : ∀ q ∈ m, blk(rep(q)) = q
  requires family : ∀ i ∈ n, CubeFunctionContinuous(V(i), n)
  shows ∃ x, Equilibrium(n, m, blk, V, x)
proof
  sorry
```

The second: at an equilibrium of a polymatrix game no player gains by
changing their own mixture.

```g17 import=Grace.Cumulus.GameTheory.Polymatrix exercise
theorem exercise.polymatrix_no_deviation (n : Nat) (m blk T x z p : Set)
  requires blkFunction : blk : n → m
  requires table : T : n → functionSpace(n, ℝ)
  requires equilibrium : Equilibrium(n, m, blk, polymatrixPayoffs(n, blk, T), x)
  requires hz : z ∈ simplexProduct(n, m, blk)
  requires hp : p ∈ m
  requires agree : ∀ j ∈ n, blk(j) ≠ p → z(j) = x(j)
  shows (expectedPayoff(n, blk, polymatrixPayoffs(n, blk, T), p)(z):R) ≤ (expectedPayoff(n, blk, polymatrixPayoffs(n, blk, T), p)(x):R)
proof
  sorry
```

## Solutions

The pure profile of the chosen strategies is a point of the product, which
is all Nash's theorem needs besides continuity.

```g17 import=Grace.Cumulus.GameTheory.Polymatrix
theorem solution.nash_from_pure (n : Nat) (m blk V rep : Set)
  requires blkFunction : blk : n → m
  requires repFunction : rep : m → n
  requires section : ∀ q ∈ m, blk(rep(q)) = q
  requires family : ∀ i ∈ n, CubeFunctionContinuous(V(i), n)
  shows ∃ x, Equilibrium(n, m, blk, V, x)
proof
  have anchor := pureProfile.in_product with blkFunction, repFunction, section
  exact nash.exists_equilibrium with blkFunction, anchor, family
```

On paper: `nash.no_deviation` applies once the payoffs of p's own
strategies are the same at z as at x. For a strategy i of p, a coordinate j
outside p's block is also outside i's block, so z and x agree there, and
the payoff of i reads only those coordinates.

```g17 import=Grace.Cumulus.GameTheory.Polymatrix
theorem solution.polymatrix_no_deviation (n : Nat) (m blk T x z p : Set)
  requires blkFunction : blk : n → m
  requires table : T : n → functionSpace(n, ℝ)
  requires equilibrium : Equilibrium(n, m, blk, polymatrixPayoffs(n, blk, T), x)
  requires hz : z ∈ simplexProduct(n, m, blk)
  requires hp : p ∈ m
  requires agree : ∀ j ∈ n, blk(j) ≠ p → z(j) = x(j)
  shows (expectedPayoff(n, blk, polymatrixPayoffs(n, blk, T), p)(z):R) ≤ (expectedPayoff(n, blk, polymatrixPayoffs(n, blk, T), p)(x):R)
proof
  have family := polymatrixPayoffs.continuous at n, blk, T with table
  have hx := Equilibrium.profile with equilibrium
  have xCube := simplexProduct.cube with hx
  have zCube := simplexProduct.cube with hz
  have independent : ∀ i ∈ n, blk(i) = p → polymatrixPayoffs(n, blk, T)(i)(z) = polymatrixPayoffs(n, blk, T)(i)(x)
    intros i hi own
    have same := polymatrixPayoffs.value at n, blk, T, i with *
    have agreeI : ∀ j ∈ n, blk(j) ≠ blk(i) → z(j) = x(j)
      intros j hj notOwn
      rw own at notOwn
      exact agree with hj, notOwn
    rw same
    exact polymatrixPayoff.independent with table, hi, xCube, zCube, agreeI
  exact nash.no_deviation with blkFunction, family, equilibrium, hz, hp, independent
```

Previous: [Complex Analysis](math-complex.md). Next: [Theory of Computation](math-computation.md).
