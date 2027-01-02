# Elementary number theory

*Chapter 11 of [Mathematics in Grace17](mathematics.md).*

Number theory starts from divisibility, and its first theorems are about
the greatest common divisor, primes, and remainders. The library proves the
classical ones: Bézout's identity, Euclid's lemma, the fundamental theorem
of arithmetic, the Chinese remainder theorem, and the theorems of Fermat
and Wilson. This chapter shows how to use them as a number theorist does,
combining them into short arguments of your own.

## Divisibility

`a ∣ b` says that `a` divides `b`: there is a natural `k` with
`a * k = b`. To prove it, give `k`:

```g17 import=Grace.Cumulus.NumberTheory.Divisibility
theorem divides.example
  shows 6 ∣ 42
proof
  exact ⟨7, (by typecheck), (by arith)⟩
```

The three entries are the witness, the fact that it is a natural number,
and the equation `6 * 7 = 42`. To use a divisibility fact, take it apart
the same way. Writing `rfl` for the equation substitutes `d * k` for `a`
everywhere, so the rest of the proof is about `d * k` and `d * l`:

```g17 import=Grace.Cumulus.NumberTheory.Divisibility
theorem divides.sum (d a b : Nat)
  requires da : d ∣ a
  requires db : d ∣ b
  shows d ∣ a + b
proof
  obtain ⟨k, kN, rfl⟩ := da
  obtain ⟨l, lN, rfl⟩ := db
  exact ⟨k + l, (by typecheck), (by arith)⟩
```

The last `arith` proves `d * (k + l) = d * k + d * l`, expanding the
product of a sum.

*Try it.* Change `42` to `43` in the first example: `6 * 7 = 43` is false,
and `arith` answers `arith found no supported linear arithmetic step`. Then prove
`d ∣ a → d ∣ a * c` the same way.

Over the integers, divisibility is `IntegerDivides(d, a)`: there is an
integer `q` with `d * q = a`. The same notation writes it: with integer
operands, `d ∣ a` stands for `IntegerDivides(d, a)`, and the sort of the
operands decides which divisibility is meant. A common divisor of `a` and
`b` divides every combination `u * a + v * b`, and `ring` checks the
identity behind it:

```g17 import=Grace.Cumulus.NumberTheory.Coprime
theorem integer.divides_combination (d a b u v : Integer)
  requires da : d ∣ a
  requires db : d ∣ b
  shows d ∣ u * a + v * b
proof
  obtain ⟨q, qZ, rfl⟩ := da
  obtain ⟨r, rZ, rfl⟩ := db
  exact ⟨u * q + v * r, (by typecheck), (by ring)⟩
```

## The greatest common divisor

`gcd(a, b)` is computed by Euclid's algorithm, so `compute` evaluates it on
numerals:

```g17 import=Grace.Cumulus.NumberTheory.Coprime
theorem gcd.example
  shows gcd(12, 18) = 6
proof
  compute
```

![A 30 by 18 rectangle cut into a square of side 18, a square of side 12, and two red squares of side 6, beside the steps 30 = 1 · 18 + 12, 18 = 1 · 12 + 6, 12 = 2 · 6 and the result gcd(30, 18) = 6](images/book/ch8-numbers.svg "Euclid's algorithm as cutting squares. Cutting the largest square from the rectangle at each step leaves squares of side 6 that tile what remains, so gcd(30, 18) = gcd(18, 12) = 6.")

Its characterizing laws are that it divides both arguments,
`gcd.divides_left` and `gcd.divides_right`, and that every common divisor
divides it:

```g17 import=Grace.Cumulus.NumberTheory.Coprime
theorem gcd.common (a b d : Nat)
  requires da : d ∣ a
  requires db : d ∣ b
  shows d ∣ gcd(a, b)
proof
  exact gcd.greatest with da, db
```

*Try it.* Replace the proof with `exact?`. Its first suggestion is the
line above, `exact gcd.greatest with da, db`: the premises that `a`, `b`,
and `d` are natural numbers come from the binders, and Grace17 supplies
them itself. Then change the statement of `gcd.example` to
`gcd(12, 18) = 4`: `compute` evaluates both sides and reports
`Closed terms have different normal forms: 6 and 4`.

Bézout's identity writes the gcd as an integer combination of the two
numbers. The integer version, `integerGCD(a, b)`, is the gcd of the
absolute values, a natural number, so the identity casts it into ℤ with
`integerOfNat` (chapter 4, *Where the numbers live*). The statement is
written as the library states it, `∃ u, Integer(u) ∧ …`; `∃ u ∈ ℤ, …` says
the same, since `Integer(u)` is defined as `u ∈ ℤ`:

```g17 import=Grace.Cumulus.NumberTheory.Coprime
theorem bezout (a b : Integer)
  shows ∃ u, Integer(u) ∧ ∃ v, Integer(v) ∧ u * a + v * b = integerOfNat(integerGCD(a, b))
proof
  exact integerGCD.bezout
```

Two integers are coprime, `IntegerCoprime(a, b)`, when their gcd is one.
Here is the use of Bézout that every course makes: if `a` is coprime to
`b` and divides `b * c`, then `a` divides `c`. On paper: write
`u * a + v * b = 1` and `b * c = a * q`; then
`c = u * a * c + v * b * c = a * (u * c + v * q)`.

```g17 import=Grace.Cumulus.NumberTheory.Coprime
theorem coprime.divides_factor (a b c : Integer)
  requires coprime : IntegerCoprime(a, b)
  requires divides : a ∣ b * c
  shows a ∣ c
proof
  obtain ⟨u, uZ, v, vZ, identity⟩ := IntegerCoprime.bezout with coprime
  obtain ⟨q, qZ, equation⟩ := divides
  refine ⟨u * c + v * q, (by typecheck), ?_⟩
  linear_combination c * identity + v * equation
```

The goal after `refine` is `a * (u * c + v * q) = c`.
`linear_combination c * identity + v * equation` checks that the goal
minus `c` times the identity `u * a + v * b = 1`, minus `v` times
`a * q = b * c`, is a ring identity: the paper calculation, with the
coefficients named. The library has this theorem as `IntegerCoprime.cancel`.

*Try it.* Change the coefficient `v` to `u` in the last line. The
combination no longer matches, and `linear_combination` says that it
`does not normalize to the current goal`.

## Primes and Euclid's lemma

Chapter 3 defined primes and proved that there are infinitely many.
Euclid's lemma says that a prime dividing a product divides one of the
factors; the library proves it from Bézout's identity as
`Prime.divides_mul`. Applied twice, it handles three factors:

```g17 import=Grace.Cumulus.NumberTheory.Factorization
theorem euclid.three (p a b c : Nat)
  requires prime : Prime(p)
  requires divides : p ∣ a * b * c
  shows p ∣ a ∨ p ∣ b ∨ p ∣ c
proof
  rcases Prime.divides_mul with prime, divides with ab | pc
  . rcases Prime.divides_mul with prime, ab with pa | pb
    . left; exact pa
    . right; left; exact pb
  . right; right; exact pc
```

`a * b * c` is `(a * b) * c`, so the first use of the lemma splits off `c`,
and the second splits `a * b`.

Applied `n` times, it handles a power, and the `n` times is an induction.
A prime dividing `a ^ n` divides `a`; for `n = 0` the hypothesis says that
`p` divides `1`, which no prime does:

```g17 import=Grace.Cumulus.NumberTheory.Factorization,Grace.Cumulus.Nat
theorem prime.divides_power (p a n : Nat)
  requires prime : Prime(p)
  requires divides : p ∣ a ^ n
  shows p ∣ a
proof
  induction n
  | zero =>
    intro one
    rw pow.zero at one
    have pOne := divides.one_only with one
    arith
  | succ(m) using ih =>
    intro product
    rw pow.succ at product
    rcases Prime.divides_mul with prime, product with pa | pm
    . exact pa
    . exact ih with pm
```

The hypothesis `divides` mentions `n`, so `induction n` moves it into the
goal: each case starts with `p ∣ a ^ 0 → p ∣ a` or
`p ∣ a ^ (m + 1) → p ∣ a`, and `intro` names it. The hypothesis `ih` is
then `p ∣ a ^ m → p ∣ a`, the statement for the smaller power. In the
base case, `arith` derives the contradiction from `pOne : p = 1` and the
fact, registered for it by the library, that a prime is above one.

*Try it.* Put the cursor after `induction n` and read both goals. Then
delete `intro one`: the next line fails with `unknown local proof one`,
because the hypothesis is still the left side of the goal's implication.

## The fundamental theorem of arithmetic

Every positive natural is a product of primes, in only one way. The library
states a factorization as a list of naturals `xs` whose members are all
prime, `PrimeList(xs)`, with product `∏ xs = n`; uniqueness says that two
factorizations of `n` contain each prime the same number of times,
`multiplicity(q, xs) = multiplicity(q, ys)`. Both halves are
`primeFactorization.fundamental_theorem`, and existence alone is
`primeFactorization.exists`:

```g17 import=Grace.Cumulus.NumberTheory.Factorization
theorem factorization (n : Nat)
  requires nonzero : n ≠ 0
  shows ∃ xs, List(ℕ, xs) ∧ PrimeList(xs) ∧ ∏ xs = n
proof
  exact primeFactorization.exists with nonzero
```

For a particular number, `compute` multiplies out a list, and a list of
primes is built from the front with `PrimeList.cons`:

```g17 import=Grace.Cumulus.NumberTheory.Factorization,Grace.Cumulus.NumberTheory.Divisors
theorem twelve.product
  shows ∏ [2, 2, 3] = 12
proof
  compute

theorem twelve.primes
  shows PrimeList([2, 2, 3])
proof
  have two := Prime.two
  have three := Prime.three
  have nil := PrimeList.nil
  have last := PrimeList.cons with three, nil
  have middle := PrimeList.cons with two, last
  exact PrimeList.cons with two, middle
```

## Congruences and the Chinese remainder theorem

On the integers, `a ≡ b (mod m)` says that `m` divides `a - b`; it is
written as on paper and stands for `IntegerCongruent(m, a, b)`, the
predicate taking the modulus first. The Chinese remainder theorem says that
for coprime moduli any two residues are achieved together,
`ChineseRemainder.exists`, and that the solution is unique modulo the
product, `ChineseRemainder.unique`.

To apply it to `3` and `5`, you need them coprime. A Bézout identity is a
certificate of coprimality, `IntegerCoprime.of_bezout`, and
`2 * 3 + (-1) * 5 = 1` is one. A numeral that should be an integer is
written with its ring, `(3:Z)`, where nothing else says so; in
`x ≡ 2 (mod 3)` the integer `x` does, and the numerals are read as integers
beside it:

```g17 import=Grace.Cumulus.NumberTheory.ChineseRemainder
theorem crt.example
  shows ∃ x, Integer(x) ∧ x ≡ 2 (mod 3) ∧ x ≡ 3 (mod 5)
proof
  have coprime := IntegerCoprime.of_bezout at (3:Z), (5:Z), (2:Z), (-1:Z) with (by ring)
  exact ChineseRemainder.exists with coprime
```

The theorem promises a solution but does not name one: a proof of an
existential statement is a derivation, not a program, so there is nothing
for `compute` to run. A reader who knows a solution can check it
directly. `8` leaves remainder `2` on division by `3` and `3` on division by
`5`:

```g17 import=Grace.Cumulus.NumberTheory.ChineseRemainder
theorem crt.eight
  shows ∃ x, Integer(x) ∧ x ≡ 2 (mod 3) ∧ x ≡ 3 (mod 5)
proof
  refine ⟨(8:Z), (by typecheck), ?_, ?_⟩
  . witness (2:Z)
    ring
  . witness (1:Z)
    ring
```

Each congruence asks for a quotient: `3 * 2 = 8 - 2` and `5 * 1 = 8 - 3`.

## Fermat and Wilson

Over the naturals, congruence modulo `n` is equality of remainders,
`a % n = b % n`, and `compute` evaluates remainders of numerals. Fermat's
little theorem says that `a ^ (p - 1) % p = 1` for a prime `p` not
dividing `a`, and Wilson's theorem that `((p - 1)! + 1) % p = 0` for a
prime `p`. For `p = 7`:

```g17 import=Grace.Cumulus.NumberTheory.Wilson
theorem fermat.seven
  shows 3 ^ 6 % 7 = 1
proof
  compute

theorem wilson.seven
  shows (6! + 1) % 7 = 0
proof
  compute
```

The library proves both theorems in general, `fermat.little` (from Euler's
theorem) and `wilson.theorem`, and Wilson's converse too:
`wilson.characterization` says that `n > 1` is prime exactly when
`((n - 1)! + 1) % n = 0`.

Fermat's theorem is often stated as `a ^ p ≡ a (mod p)`, for every `a`.
For `a` not divisible by `p`, that form follows from the first one, and the
derivation is a good exercise in remainders. On paper:
`a ^ p = a * a ^ (p - 1)`, the remainder of a product is the remainder of
the product of the remainders, `mod.mul`, and the remainder of
`a ^ (p - 1)` is `1`:

```g17 import=Grace.Cumulus.NumberTheory.Euler,Grace.Cumulus.Nat.SubtractionLemmas
theorem fermat.power (a p : Nat)
  requires prime : Prime(p)
  requires notDivides : ¬(p ∣ a)
  shows a ^ p % p = a % p
proof
  have little := fermat.little with prime, notDivides
  have nonzero : p ≠ 0 by arith
  have split := sub.add_cancel at p, 1 with (by arith)
  have power : a ^ p = a * a ^ (p - 1)
    rw [← pow.succ, split]
  rw [power, (mod.mul with nonzero), little, mul.right_unit]
  exact mod.mod with nonzero
```

`split` is `p - 1 + 1 = p`, which needs `1 ≤ p`: subtraction on the
naturals is truncated, so the equation is not an identity. `arith` proves
`1 ≤ p` and `p ≠ 0` from `Prime(p)`, but not the equation with the
subtraction itself; `sub.add_cancel` supplies it. After the
rewrites the goal is `a % p % p = a % p`, and `mod.mod` says that taking a
remainder twice changes nothing.

*Try it.* Step through the `rw` list one rule at a time and watch the
goal. Then use `rw?` at the point where the goal is `a % p * 1 % p = a % p`
and see which rewrites it proposes.

The library proves the congruence form for every `a`, divisible by `p` or
not. It writes congruence modulo `n` on the naturals as on paper:
`a ≡ b (mod n)` stands for `CongruentMod(a, b, n)`, that is
`a % n = b % n`. The same form on integers is `IntegerCongruent`, and the
sort of the operands decides which is meant. `CongruentMod.fermat_pow` is
this form of the theorem:

```g17 import=Grace.Cumulus.NumberTheory.ModularMore
theorem fermat.congruence (a p : Nat)
  requires prime : Prime(p)
  shows a ^ p ≡ a (mod p)
proof
  exact CongruentMod.fermat_pow with prime

theorem fermat.congruence_seven
  shows 3 ^ 7 ≡ 3 (mod 7)
proof
  unfold CongruentMod
  compute
```

`unfold CongruentMod` turns the congruence into the equation of remainders
`3 ^ 7 % 7 = 3 % 7`, which `compute` evaluates.

## Exercises

```g17 import=Grace.Cumulus.NumberTheory.Divisibility exercise
theorem exercise.divides_trans (a b c : Nat)
  requires ab : a ∣ b
  requires bc : b ∣ c
  shows a ∣ c
proof
  sorry
```

```g17 import=Grace.Cumulus.NumberTheory.Factorization exercise
theorem exercise.euclid_other (p a b : Nat)
  requires prime : Prime(p)
  requires notA : ¬(p ∣ a)
  requires divides : p ∣ a * b
  shows p ∣ b
proof
  sorry
```

```g17 import=Grace.Cumulus.NumberTheory.ChineseRemainder exercise
theorem exercise.crt
  shows ∃ x, Integer(x) ∧ x ≡ 1 (mod 4) ∧ x ≡ 2 (mod 9)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.NumberTheory.Divisibility
theorem solution.divides_trans (a b c : Nat)
  requires ab : a ∣ b
  requires bc : b ∣ c
  shows a ∣ c
proof
  obtain ⟨k, kN, rfl⟩ := ab
  obtain ⟨l, lN, rfl⟩ := bc
  exact ⟨k * l, (by typecheck), (by ring)⟩
```

After the two substitutions the goal is `a ∣ a * k * l`, with witness
`k * l`; the equation `a * (k * l) = a * k * l` is associativity, which
`ring` proves.

```g17 import=Grace.Cumulus.NumberTheory.Factorization
theorem solution.euclid_other (p a b : Nat)
  requires prime : Prime(p)
  requires notA : ¬(p ∣ a)
  requires divides : p ∣ a * b
  shows p ∣ b
proof
  rcases Prime.divides_mul with prime, divides with pa | pb
  . contradiction
  . exact pb
```

```g17 import=Grace.Cumulus.NumberTheory.ChineseRemainder
theorem solution.crt
  shows ∃ x, Integer(x) ∧ x ≡ 1 (mod 4) ∧ x ≡ 2 (mod 9)
proof
  have coprime := IntegerCoprime.of_bezout at (4:Z), (9:Z), (-2:Z), (1:Z) with (by ring)
  exact ChineseRemainder.exists with coprime
```

The certificate is `(-2) * 4 + 1 * 9 = 1`. A direct solution is `29`, and
it can be checked as `crt.eight` was: `4 * 7 = 29 - 1` and
`9 * 3 = 29 - 2`.

```g17 import=Grace.Cumulus.NumberTheory.ChineseRemainder
theorem solution.crt_direct
  shows ∃ x, Integer(x) ∧ x ≡ 1 (mod 4) ∧ x ≡ 2 (mod 9)
proof
  refine ⟨(29:Z), (by typecheck), ?_, ?_⟩
  . witness (7:Z)
    ring
  . witness (3:Z)
    ring
```

Previous: [Cardinality](math-functions.md). Next: [Counting and Combinatorics](math-combinatorics.md).
