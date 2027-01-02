# Geometry

*Chapter 9 of [Mathematics in Grace17](mathematics.md).*

Euclid built geometry on points, lines and circles that he left undefined.
In Cumulus, though, a point is not primitive. It is a pair of real
numbers, a set like everything else. Distances, circles, triangle centres and straightedge-and-compass
constructions are then definitions, and Euclid's theorems are theorems
about sets. The chapter climbs from Pythagoras and Thales to the Euler
line, and ends with the two problems Greek geometry could not solve,
doubling the cube and trisecting the angle. Both are impossible. The proof
is a set-theoretic closure argument followed by some algebra.

There are two views of the plane. The *synthetic* view (Euclid, Hilbert,
Tarski) takes points, lines, betweenness and congruence as undefined and
states axioms about them. The *analytic* view (Descartes) fixes axes and
lets coordinates carry the argument. The two meet in a theorem: ℝ × ℝ is a
model of Tarski's axioms, and every model is F × F for a real closed field
F. So Tarski's decision procedure for elementary geometry is quantifier
elimination for real closed fields. Cumulus takes the analytic view,
because in set theory the model can simply be built. The proofs below share
one pattern. Each hypothesis becomes a polynomial equation in coordinates,
and so does the conclusion. A certificate, `linear_combination`, then shows
that the conclusion follows from the hypotheses. Finding the coefficients
of that certificate by hand soon gets tedious, and Wen-Tsün Wu showed in
1978 that for a large class of geometry theorems the search is in fact
algorithmic, so a decision procedure can carry it out. Grace17 has a tactic for it, `wu`, which
runs Wu's method, hands the certificate it finds to the kernel to check,
and keeps track of the side conditions a paper proof leaves implicit,
such as "the triangle is not flat": those that facts in context give are
discharged, and the rest come back to you as goals. The last section of
the chapter proves the Euler line with it in three steps. The library
states its
results in geometric words (midpoint, right angle, centre) and keeps the
coordinates inside a few lemmas.

The plane geometry of `Grace.Cumulus.Geometry` lives in the namespace
`Euclidean`, which each module opens for you. Every example names its
imports.

## Points are pairs of reals

`Grace.Cumulus.Geometry.Plane` starts from one definition, and builds the
metric from the dot product:

```g17 fragment
predicate Point (p : Set) := ∃ a ∈ ℝ, ∃ b ∈ ℝ, p = (a, b)

def x (p : Point) : Real := coordinateX(p)
def y (p : Point) : Real := coordinateY(p)

def vector (a b : Set) : Set := (x(b) - x(a), y(b) - y(a))
def dot (u v : Point) : Real := x(u) * x(v) + y(u) * y(v)
def normSquared (u : Point) : Real := dot(u, u)
def distanceSquared (a b : Point) : Real := normSquared(vector(a, b))
```

`coordinateX(p)` is a `defunique`: the one real `a` with `p = (a, b)` for
some real `b`. It is unique because a pair determines its components
(`orderedPair.injective`), so reading a coordinate chooses nothing. After
four laws the pair encoding never appears again: `coordinates` says
`p = (x(p), y(p))`, `x.pair` and `y.pair` say `x((a, b)) = a` and
`y((a, b)) = b`, and `point.ext` says two points with equal coordinates are
equal.

The squared distance has no square root in it. `distanceSquared.coordinates`
writes it out as `(x(b) - x(a)) * (x(b) - x(a)) + (y(b) - y(a)) * (y(b) - y(a))`,
and that one rewrite turns a question about distances into one for `ring`.
On paper: a point 3 to the right of `a` and 4 above it is at squared
distance 3² + 4² = 25.

```g17 import=Grace.Cumulus.Geometry.Plane
theorem three_four_five (a b : Point)
  requires across : x(b) = x(a) + 3
  requires up : y(b) = y(a) + 4
  shows distanceSquared(a, b) = 25
proof
  have formula := distanceSquared.coordinates at a, b with *
  rw [formula, across, up]
  ring
```

`with *` finds the evidence that `a` and `b` are points, which the binder
`(a b : Point)` put in context. After the rewrites the coordinates of `a`
cancel, and `ring` is left with 3 · 3 + 4 · 4 = 25.

*Try it.* Change `25` to `24` and read what `ring` says. Then prove
`distanceSquared(a, b) = distanceSquared(b, a)` the same way, and compare
your proof with the library's `distanceSquared.symmetric`.

## Distance and Pythagoras

The distance `distance(a, b)` is the square root of the squared distance,
with the square root of [The real numbers and inequalities](math-reals.md).
The triangle inequality `distance.triangle` rests on Cauchy–Schwarz,
`angleDot.cauchy_schwarz`, whose proof is one identity:
(u·u)(v·v) − (u·v)² is the square of u₁v₂ − u₂v₁. The angle at `b`
enters through `angleDot(a, b, c)`, the dot product of the rays from `b` to
`a` and to `c`, and `RightAngle(a, b, c)` says it is 0.
[Trigonometry](math-trig.md) divided `angleDot` by the two lengths to get
`cosAngle` and the law of cosines. Underneath both is the identity without
division, `cosine_identity`: AC² + 2 (A − B)·(C − B) = AB² + BC².

Pythagoras's theorem is this identity at a right angle. It is
`Euclidean.pythagoras`, and the same identity read backwards is
`pythagoras_converse`. The prefix tells it apart from `Plane.pythagoras`,
the same theorem over six real coordinates, which I adapted from my
Imandra proof for the Top 100 list. Heron's formula is `heron`.

A theorem that uses Pythagoras's idea rather than his statement is the
*British flag theorem*: for a rectangle ABCD and any point P,
PA² + PC² = PB² + PD².

On paper: in a parallelogram D = A + C − B. Put u = A − B, v = C − B and
q = P − B. Then PA² + PC² − PB² − PD² is
|q − u|² + |q − v|² − |q|² − |q − u − v|². The terms in q cancel, leaving
|u|² + |v|² − |u + v|² = −2 u·v, which is 0 at a right angle at B.

`Parallelogram(a, b, c, d)` says `vector(a, b) = vector(d, c)`, and
`vector.equal_iff` turns that into two coordinate equations:

```g17 import=Grace.Cumulus.Geometry.Parallelogram
theorem british_flag (a b c d p : Point)
  requires rectangle : Parallelogram(a, b, c, d)
  requires right : RightAngle(a, b, c)
  shows distanceSquared(p, a) + distanceSquared(p, c) =
    distanceSquared(p, b) + distanceSquared(p, d)
proof
  unfold Parallelogram at rectangle
  obtain ⟨horizontal, vertical⟩ := vector.equal_iff.forward with rectangle
  unfold RightAngle at right
  have corner := angleDot.coordinates at a, b, c with *
  rw corner at right
  have pa := distanceSquared.coordinates at p, a with *
  have pb := distanceSquared.coordinates at p, b with *
  have pc := distanceSquared.coordinates at p, c with *
  have pd := distanceSquared.coordinates at p, d with *
  rw [pa, pb, pc, pd]
  linear_combination -(2:R) * right -
    (x(a) + x(c) - x(b) - (2:R) * x(p) + x(d)) * horizontal -
    (y(a) + y(c) - y(b) - (2:R) * y(p) + y(d)) * vertical
```

`horizontal` is `x(b) - x(a) = x(c) - x(d)`, the first coordinate of
D = A + C − B, and `right` is now u·v = 0. `linear_combination e` checks
by `ring` that goal and `e`, each moved to one side, agree. The coefficient
of `right` is the −2 of the paper proof. The other two coefficients are
there because D is given by an equation, not by a formula. Finding such
coefficients is mechanical, and the section on Wu's method says how
Grace17 will find them for you.

*Try it.* Delete `requires right` and the term `-(2:R) * right`, add
`angleDot(a, b, c) + angleDot(a, b, c)` to the left side of the
conclusion, and rewrite with `corner` in the goal instead. That is the
theorem for every parallelogram.

## Circles and Thales

A midpoint is given by equations: `Midpoint(m, a, b)` says
`x(a) + x(b) = x(m) + x(m)` and the same for `y`. A circle is given by its
centre and a point on it: `OnCircle(p, center, through)` says
`distanceSquared(p, center) = distanceSquared(through, center)`, so the
radius needs no square root.

Thales's theorem: an angle in a semicircle is right. On paper: let M be the
midpoint of AB, and write A − M = r, P − M = s, so B − M = −r. Then
(A − P)·(B − P) = (r − s)·(−r − s) = |s|² − |r|² = |PM|² − |AM|². The dot
product at P is 0 exactly when P is as far from M as A is.

```g17 import=Grace.Cumulus.Geometry.Circle
theorem diameter (a b p m : Point)
  requires middle : Midpoint(m, a, b)
  shows angleDot(a, p, b) = distanceSquared(p, m) - distanceSquared(a, m)
proof
  obtain ⟨horizontal, vertical⟩ := middle
  have angle := angleDot.coordinates at a, p, b with *
  have toP := distanceSquared.coordinates at p, m with *
  have toA := distanceSquared.coordinates at a, m with *
  rw [angle, toP, toA]
  linear_combination (x(a) - x(p)) * horizontal + (y(a) - y(p)) * vertical

theorem semicircle (a b p m : Point)
  requires middle : Midpoint(m, a, b)
  requires onCircle : OnCircle(p, m, a)
  shows RightAngle(a, p, b)
proof
  have identity := diameter at a, b, p, m with *
  unfold OnCircle at onCircle
  unfold RightAngle
  linear_combination identity + onCircle
```

`obtain` splits the midpoint predicate into its two equations. In
`semicircle` the goal is `angleDot(a, p, b) = 0`, which is `identity` plus
`onCircle`.

The library's versions are `diameter_identity` and `thales`. `thales` also
assumes P ≠ A and P ≠ B and concludes that both rays are nonzero, so that
the right angle is one in Euclid's sense; `RightAngle` alone is
orthogonality and allows a zero ray. Both directions together are
`right_iff_on_diameter_circle`, and the first exercise asks for the
converse. The same kind of identity gives `circle_center_chord` (the
centre is on the perpendicular bisector of every chord) and
`chord.products`, the intersecting chords theorem PA · PB = PC · PD.

*Try it.* Combine `semicircle` with `Euclidean.pythagoras` to prove
`distanceSquared(a, b) = distanceSquared(a, p) + distanceSquared(p, b)` for
`p` on the circle with diameter `ab`. Then let `exact?` find that the
midpoint of the hypotenuse is equidistant from all three vertices.

## Triangle centres

The first theorems about triangle centres say that three lines meet in a
point. Cumulus states each centre by an equation and constructs it by a
formula. `Centroid(g, a, b, c)` says 3G = A + B + C, written
`x(g) + x(g) + x(g) = x(a) + x(b) + x(c)` and the same for `y`.
`MedianRatio(a, g, m)` says G − A = 2(M − G), again coordinatewise and
without division: G lies on AM, twice as far from A as from M. On paper: if M is the
midpoint of BC then B + C = 2M, so 3G = A + B + C = A + 2M, and
3G − A = 2M rearranges to G − A = 2(M − G). In the proof the two
equations are simply added.

```g17 import=Grace.Cumulus.Geometry.Circumcenter
theorem median_two_to_one (a b c g m : Point)
  requires center : Centroid(g, a, b, c)
  requires middle : Midpoint(m, b, c)
  shows MedianRatio(a, g, m)
proof
  obtain ⟨centerX, centerY⟩ := center
  obtain ⟨middleX, middleY⟩ := middle
  unfold MedianRatio
  constructor
  . linear_combination centerX + middleX
  . linear_combination centerY + middleY
```

Rotating the triangle gives the other two medians, and
`medianRatio.collinear` turns each ratio into collinearity, the vanishing
of a cross product (`Collinear(a, b, c)` is `directionCross(a, b, a, c) = 0`).
Together these are `centroid.concurrency`: the three medians meet at
`centroid(a, b, c)`.

The *circumcentre* O is equidistant from the vertices,
`Circumcenter(o, a, b, c)`. Being equidistant from A and B is one linear
equation, the perpendicular bisector (`circumcenter.bisector_equation`).
Two bisectors form a 2 × 2 system whose determinant is the cross product
of two sides. So `circumcenter(a, b, c)` is defined by Cramer's rule, and
`circumcenter.correct` proves it correct when `¬Collinear(a, b, c)`.

The *orthocentre* H lies on the three altitudes, and the library builds it
as H = A + B + C − 2O (`orthocenter(o, a, b, c)`). On paper:
H − A = (B − O) + (C − O) and C − B = (C − O) − (B − O), so
(H − A)·(C − B) = |OC|² − |OB|² = 0. That is `orthocenter.altitude`. Since
3G = A + B + C, it also follows that H − G = 2(G − O): G lies on HO, a
third of the way from O. The three centres are collinear, on Euler's line.

```g17 import=Grace.Cumulus.Geometry.Circumcenter
theorem euler_line_constructed (a b c : Point)
  requires triangle : ¬Collinear(a, b, c)
  shows ∃ h, Point(h) ∧ Orthocenter(h, a, b, c) ∧
    Collinear(h, centroid(a, b, c), circumcenter(a, b, c))
proof
  -- O, from two perpendicular bisectors by Cramer's rule
  have oPoint := circumcenter.point at a, b, c with *
  have circle := circumcenter.correct at a, b, c with *
  -- G, from the medians
  have gPoint := centroid.point at a, b, c with *
  have center := centroid.correct at a, b, c with *
  -- H = A + B + C − 2O lies on all three altitudes
  have hPoint := orthocenter.point at circumcenter(a, b, c), a, b, c with *
  have altitudes := orthocenter.correct at circumcenter(a, b, c), a, b, c with *
  -- H − G = 2(G − O), so H, G, O are collinear
  have ratio := orthocenter.centroid_ratio at circumcenter(a, b, c), a, b, c,
    centroid(a, b, c) with *
  have line := medianRatio.collinear at orthocenter(circumcenter(a, b, c), a, b, c),
    centroid(a, b, c), circumcenter(a, b, c) with *
  refine ⟨orthocenter(circumcenter(a, b, c), a, b, c), hPoint, altitudes, line⟩
```

`triangle` is used once, by `circumcenter.correct`. The definition
`circumcenter` is total, so for a collinear triple it still names a point,
but nothing useful is proved about it. The library's `euler_line.exists`
quantifies O and G as well. `circumcenter.unique` and `orthocenter.unique`
say each centre is the only one, and `orthocenter.of_two_altitudes` says a
point on two altitudes is on the third.

![The triangle A = (0, 0), B = (6, 0), C = (2, 4) inside its blue circumcircle about O; yellow medians run from each vertex to the midpoint of the opposite side and meet at G, red altitudes with right-angle marks meet at H, and a cream line labelled Euler line runs through H, G and O, over the statement HG = 2 · GO](images/book/geometry-centres.svg "The medians meet at G, the altitudes meet at H, and the circumcentre O lies on the line through them, with HG = 2 · GO.")

*Try it.* Delete `requires triangle` and step onto `have circle := …`:
nothing in context proves `¬Collinear(a, b, c)`. Then use
`medianRatio.length` to prove HG² = 4 GO².

## Straightedge and compass as a closure

Euclid's constructions start from two points. They draw the line through
two drawn points and the circle about one drawn point through another, and
each new point is an intersection. Set theory describes everything
reachable this way without counting steps: take the *least* set of points
that contains the two starting points and is closed under the three kinds
of intersection. `Grace.Cumulus.Geometry.Construction.Points`:

```g17 fragment
predicate ConstructionClosed (P : Set) :=
  P ⊆ ℝ × ℝ ∧ ((0:R), (0:R)) ∈ P ∧ ((1:R), (0:R)) ∈ P ∧
  (∀ a b c d ∈ P, ∀ p ∈ ℝ × ℝ, ∀ t u ∈ ℝ,
    directionCross(a, b, c, d) ≠ (0:R) → OnLine(p, a, b, t) →
    OnLine(p, c, d, u) → p ∈ P) ∧
  (∀ a b c w ∈ P, ∀ p ∈ ℝ × ℝ, ∀ t ∈ ℝ,
    a ≠ b → OnLine(p, a, b, t) → OnCircle(p, c, w) → p ∈ P) ∧
  (∀ c w e v ∈ P, ∀ p ∈ ℝ × ℝ,
    c ≠ e → OnCircle(p, c, w) → OnCircle(p, e, v) → p ∈ P)

def constructiblePoints : Set :=
  { p ∈ ℝ × ℝ | ∀ P, ConstructionClosed(P) → p ∈ P }
```

`OnLine(p, a, b, t)` says p = a + t(b − a). The three clauses are line with
line (not parallel), line with circle, and circle with circle (distinct
centres). The definition quantifies over *all* sets P, including sets that
contain `constructiblePoints` itself. That is harmless: Separation cuts a
subset out of ℝ × ℝ with any formula, and this is one. The least inductive
set ω is defined the same way. Two principles follow. To show that a point
is constructible, show that it lies in every closed P
(`constructiblePoints.mem_iff`). And `constructiblePoints.least` is
induction: every closed set contains all constructible points.

The *constructible numbers* of `Construction.Numbers` are the least subfield
of ℝ closed under square roots of nonnegative elements:

```g17 fragment
predicate ConstructiblyClosed (S : Set) :=
  RealSubfield(S) ∧ (∀ x ∈ S, (0:R) ≤ (x:R) → realSqrt(x) ∈ S)
def constructibles : Set :=
  { x ∈ ℝ | ∀ S, ConstructiblyClosed(S) → x ∈ S }
predicate Constructible (x : Set) := x ∈ constructibles
```

`RealSubfield(S)` says that S ⊆ ℝ contains 0 and 1 and is closed under
the field operations; [Groups and Rings](math-groups.md) treats fields in
general. `constructibles.closed` proves that the intersection is
itself closed, since each law holds in every closed S. `Constructible.add`,
`Constructible.mul`, `Constructible.neg`, `Constructible.sub` and
`Constructible.sqrt` are registered as instances, so `typecheck` proves a
term built from constructible numbers constructible.

The bridge is that a constructible point has constructible coordinates. On
paper, by induction: the set `coordinatePoints` of points with
constructible coordinates contains (0, 0) and (1, 0), and it is closed under
intersections, because

- two lines meet where a 2 × 2 linear system holds, solved by Cramer's rule
  with field operations (`lineLine.coordinates_closed`);
- a line meets a circle where a quadratic in the line's parameter vanishes,
  and a root needs one square root, of the discriminant
  (`lineCircle.coordinates_closed`, by `ConstructiblyClosed.quadratic_root`);
- two circles with distinct centres meet where one of them meets the
  radical line, the difference of their equations
  (`circleCircle.coordinates_closed`).

So `coordinatePoints.closed` holds, and leastness does the rest:

```g17 import=Grace.Cumulus.Geometry.Construction.Points
theorem constructible_coordinates (p : Point)
  requires constructible : p ∈ constructiblePoints
  shows Constructible(x(p)) ∧ Constructible(y(p))
proof
  have closed := coordinatePoints.closed
  have included := constructiblePoints.least with closed
  have pIn := included with p, constructible
  obtain ⟨_, xIn, yIn⟩ := coordinatePoints.unpack with pIn
  exact ⟨xIn, yIn⟩
```

`included` is `constructiblePoints ⊆ coordinatePoints`, and applying it to
`p` and `constructible` gives membership, which `coordinatePoints.unpack`
takes apart. The three intersection lemmas are stated for any
constructibly closed S, not only for `constructibles`. They are the whole
geometric content of the impossibility proofs. From here on the argument
is algebra.

*Try it.* Prove `(-(1:R), (0:R)) ∈ constructiblePoints`: apply
`constructiblePoints.mem_iff.backward`, take an arbitrary closed `P`, and
use its line-with-circle clause on the line through (0, 0) and (1, 0) with
t = −1 and the circle about (0, 0) through (1, 0). Most of the work is
`x.pair` and `y.pair` on concrete pairs.

## Doubling the cube and trisecting the angle

Doubling the cube asks for ∛2. Trisecting the angle of 60°, whose cosine
is 1/2, asks for c = cos 20°, and the triple-angle formula
cos 3θ = 4 cos³ θ − 3 cos θ (an exercise of [Trigonometry](math-trig.md))
says 4c³ − 3c = 1/2. Pierre Wantzel proved in 1837 that neither number is
constructible. The textbook proof uses degrees: each square root at most
doubles the degree over ℚ, and ∛2 and cos 20° have degree 3. Cumulus has
no degrees of field extensions yet. It uses an older route with no linear
algebra, in three steps.

**Towers.** A constructible number lies at the top of a tower
ℚ = F₀ ⊆ F₁ ⊆ … ⊆ Fₙ with Fᵢ₊₁ = Fᵢ(√dᵢ) for a nonnegative dᵢ in Fᵢ.
`Algebra.Field.QuadraticTower` stores a tower as the list of its dᵢ;
`towerField(ds)` is its top field, by recursion on the list through
`adjoinSqrt(F, d)`, the set of a + b√d with a, b in F. Two towers stack
into one (`towerReals.common_tower`), so the tower numbers are
constructibly closed, and leastness gives `constructibles.eq_tower`.

**Descent.** Let x³ + ax² + bx + c, written `cubic(a, b, c, x)`, have
coefficients in a subfield F of ℝ and a root r = p + q√d in F(√d). If
√d ∈ F or q = 0, then r ∈ F. Otherwise the value of the cubic at
p ± q√d is U ± V√d with U and V in F (`cubic.split`). U + V√d = 0 and
√d ∉ F force U = V = 0, so the conjugate p − q√d is a root too
(`cubic.conjugate_root`). The three roots sum to −a, so the third root
−a − 2p lies in F (`cubic.third_root`). Either way there is a root in F:
`cubic.root_descends`. Induction down the tower gives
`cubic.constructible_root_rational`: a rational cubic with a constructible
root has a rational root.

**Rational roots.** A rational root of a monic integer cubic is an integer
(`cubic.rational_root_integer`), and no integer has cube 2 (`cube.ne_two`).
So x³ − 2 has no rational root: `cubic.no_rational_cube_root_two`.

![A cream line through O and U, a blue circle about O through U and a red circle about U through O, meeting above and below the line at (½, √3/2) and (½, −√3/2) and crossing the line again at (−1, 0) and (2, 0); the equilateral triangle O, U, (½, √3/2) is filled in yellow and labelled Euclid I.1, with its 60° angle marked at O; a dashed grey ray leaves O at 20°, labelled cos 20°: not constructible; to the side, a yellow unit square stands next to a dashed grey square of side ∛2, labelled ∛2: not constructible](images/book/geometry.svg "Everything reachable is in every closed set. ∛2 and cos 20° are not.")

Here is the chain for the cube, each step labelled, and its geometric form:

```g17 import=Grace.Cumulus.Geometry.Construction.Points
theorem cube_root_two (x : Real)
  requires cube : x * x * x = 2
  shows ¬Constructible(x)
proof
  intro xC
  -- the coefficients 0, 0, −2 of x³ − 2 are rational
  have rationals := RealSubfield.rationals
  have zeroIn := rationalReals.zero_mem
  have two := realNumeral.subfield_mem at rationalReals, 2 with rationals
  have negTwo := rationalReals.neg_mem with two
  have root : cubic((0:R), (0:R), -(2:R), x) = 0
    unfold cubic
    linear_combination cube
  -- towers and descent: a constructible root gives a rational root
  obtain ⟨s, sIn, sRoot⟩ := cubic.constructible_root_rational
    with zeroIn, zeroIn, negTwo, xC, root
  -- rational roots: there is none
  have refuted := cubic.no_rational_cube_root_two with sIn
  exact refuted with sRoot

theorem no_doubling (p : Point)
  requires constructible : p ∈ constructiblePoints
  shows x(p) * x(p) * x(p) ≠ 2
proof
  intro cube
  have coordinates := constructiblePoints.coordinates with constructible
  have notConstructible := cube_root_two with cube
  exact notConstructible with coordinates.left
```

`¬Constructible(x)` is an implication to falsehood, so `intro xC` assumes
the opposite. `refuted` says `cubic(0, 0, −2, s) ≠ 0`, and applying it to
`sRoot` closes the goal. `no_doubling` says that no construction, however
long, reaches a point whose first coordinate cubes to 2. The library's
names are `cubeRootTwo.not_constructible`, `doublingTheCube.impossible` and
`doublingTheCube.no_point`.

The angle goes the same way. Divided by 8, 8c³ − 6c − 1 = 0 is the monic
cubic with coefficients 0, −3/4, −1/8. A rational root s gives the root 2s
of x³ − 3x − 1, and an integer z with z³ = 3z + 1 divides 1, which fails
for z = ±1 (`cube.ne_three_self_plus_one`). That is
`cosTwenty.not_constructible`, and `trisection.impossible` says no
constructible x has 4x³ − 3x = 1/2. The geometric form `trisection.no_point`
needs no cosine. A point p = (x, y) on the unit circle is e<sup>iθ</sup>, as in
[Trigonometry](math-trig.md), and the real part of p³ = e<sup>3iθ</sup> is
x³ − 3xy². So no constructible point on the unit circle has
x³ − 3xy² = 1/2. The angle of 60° itself can be constructed (it is the
equilateral triangle of Euclid's first proposition), but its third cannot.

*Try it.* State `¬Constructible(x)` under
`8 * (x * x * x) - 6 * x - 1 = 0` and ask `exact?`. Then prove that no
constructible point has first coordinate c with
`4 * (c * c * c) - 3 * c = 1 / 2`, as `no_doubling` does.

## Letting Grace17 find the algebra: Wu's method

<!-- VERIFY: wu blocks checked on grant/wu-tactic (PR #102); recheck after merge -->

Every proof in this chapter has the same shape. Coordinates turn the
hypotheses into polynomial equations hᵢ = 0 and the conclusion into g = 0,
and someone finds the coefficients that make g a combination of the hᵢ.
Wen-Tsün Wu showed in 1978, building on J. F. Ritt's characteristic sets,
that finding them is an algorithm.

On paper: order the variables, free points first and constructed points
last. *Triangulate* the hypotheses by pseudo-division, as in Gaussian
elimination, so that each polynomial brings in one new variable; its
leading coefficient in that variable is its *initial* cᵢ. Then
pseudo-divide g by the triangular set, from the last variable down. If the
remainder is 0, then c₁<sup>k₁</sup> ⋯ cᵣ<sup>kᵣ</sup> · g = q₁h₁ + ⋯ + qᵣhᵣ, so g = 0
wherever the initials are nonzero. The conditions cᵢ ≠ 0 are the
*non-degeneracy conditions*: the side conditions a paper statement leaves
implicit and a careful library states as hypotheses.

The tactic `wu` does this search outside the kernel and emits the identity
as an ordinary certificate, which `ring` checks as it checks a
`linear_combination`. Cancelling the initials in ℝ finishes the proof: each
initial f is cancelled by the field law f · f⁻¹ = 1, whose premise f ≠ 0 is
a non-degeneracy condition. A condition that a fact in context implies is
discharged; the rest come back to you as goals.

Thales's theorem needs no coefficients at all once the hypotheses are
coordinate equations:

```g17 import=Grace.Cumulus.Geometry.Circumcenter
theorem semicircle_by_wu (a b p m : Point)
  requires middle : Midpoint(m, a, b)
  requires onCircle : OnCircle(p, m, a)
  shows RightAngle(a, p, b)
proof
  obtain ⟨horizontal, vertical⟩ := middle
  unfold OnCircle at onCircle
  have toP := distanceSquared.coordinates at p, m with *
  have toA := distanceSquared.coordinates at a, m with *
  have angle := angleDot.coordinates at a, p, b with *
  unfold RightAngle
  wu
```

Compare `semicircle` above: the `rw` and the coefficients
`(x(a) - x(p))` and `(y(a) - y(p))` are gone. The three `have` lines only
state what `distanceSquared` and `angleDot` mean in coordinates; `wu` reads
them as equations like any other.

The Euler line is the showpiece. The hypotheses are two bisector equations
for O (`Circumcenter`), two altitude equations for H (two suffice, by
`orthocenter.of_two_altitudes`) and 3G = A + B + C. On paper, H = A + B + C − 2O,
and then H − G = 2(G − O). In Grace17 each of these is one `wu` step:

```g17 import=Grace.Cumulus.Geometry.Circumcenter
theorem euler_line_by_wu (a b c o g h : Point)
  requires triangle : ¬Collinear(a, b, c)
  requires circle : Circumcenter(o, a, b, c)
  requires center : Centroid(g, a, b, c)
  requires first : PerpendicularDirections(a, h, b, c)
  requires second : PerpendicularDirections(b, h, c, a)
  shows Collinear(h, g, o)
proof
  -- the hypotheses as coordinate equations
  obtain ⟨toB, toC⟩ := circle
  obtain ⟨centerX, centerY⟩ := center
  have oa := distanceSquared.coordinates at o, a with *
  have ob := distanceSquared.coordinates at o, b with *
  have oc := distanceSquared.coordinates at o, c with *
  have altitudeA := altitude.equation at a, h, b, c with *
  have altitudeB := altitude.equation at b, h, c, a with *
  -- H = A + B + C − 2O, where the triangle is not degenerate
  have eulerX : x(h) = x(a) + x(b) + x(c) - (x(o) + x(o))
    by wu (nondegenerate := [triangle])
  have eulerY : y(h) = y(a) + y(b) + y(c) - (y(o) + y(o))
    by wu (nondegenerate := [triangle])
  -- so H, G and O are collinear
  unfold Collinear
  wu
```

Triangulating the equations for O and for H divides by the cross product of
two sides, so the condition that Wu's method returns is
`¬Collinear(a, b, c)`, the hypothesis that `euler_line_constructed` used
once; `(nondegenerate := [triangle])` names it. The last step needs no
condition: given H and G, collinearity is a combination of `eulerX`,
`eulerY`, `centerX` and `centerY` with polynomial coefficients, and `wu`
finds them.

*Try it.* Replace `by wu (nondegenerate := [triangle])` in `eulerX` by a
plain `wu` on the next line, indented under the `have`, and step past it:
the proof of `eulerX` now has a goal,
`x(a) * y(c) + y(a) * x(b) + y(b) * x(c) ≠ x(a) * y(b) + y(a) * x(c) + x(b) * y(c)`,
the cross product of two sides written out. Prove it from `triangle` with
`intro same`, `apply triangle`, `unfold Collinear`, `unfold directionCross`
and `linear_combination -same`.

*Try it.* The whole Euler line is also one step: replace the two `have`
lines and the last `wu` by `unfold Collinear` and
`wu (nondegenerate := [triangle])`. It checks, but it multiplies by the
square of the cross product and takes about ten times as long: as on paper,
it pays to name the intermediate result.

## Where Choice stands

Nothing in this chapter chooses. Coordinates are `defunique`s. The square
root in `distance` comes from least upper bounds. Midpoints, centroids,
circumcentres and orthocentres are explicit terms. The closures
`constructiblePoints` and `constructibles` are cut out of ℝ × ℝ and ℝ by
Separation. The lowest-terms fractions of the rational root theorem come
from a greatest common divisor, not from a choice. On `main` the import
closures of `Construction.Points` (154 modules) and `Circumcenter` (79
modules) contain no `defchoose` and no Choice module. So I expect the
audits of `euler_line.exists`, `doublingTheCube.no_point` and
`trisection.no_point` to report ZF. As in
[Ordinals, Cardinals, and Choice](math-settheory.md), an audit reports
what the recorded proof used, not what is necessary. Here the two
coincide, because these are theorems of ZF. The contrast is the
Banach–Tarski paradox, in the same `Geometry` directory, which cannot be
proved without some form of Choice.
<!-- AUDIT TO CONFIRM: run `g17 check --json --audit` on
     Geometry/Circumcenter.g17 and Geometry/Construction/Points.g17 and
     replace this paragraph's expectation with the observed result. -->

## Exercises

The parallelogram law: the squares on the diagonals add up to the squares
on the four sides.

```g17 import=Grace.Cumulus.Geometry.Parallelogram exercise
theorem exercise.parallelogram_law (a b c d : Point)
  requires shape : Parallelogram(a, b, c, d)
  shows distanceSquared(a, c) + distanceSquared(b, d) =
    distanceSquared(a, b) + distanceSquared(a, b) +
    distanceSquared(b, c) + distanceSquared(b, c)
proof
  sorry
```

The converse of Thales: a right angle at P puts P on the circle with
diameter AB.

```g17 import=Grace.Cumulus.Geometry.Circle exercise
theorem exercise.thales_converse (a b p m : Point)
  requires middle : Midpoint(m, a, b)
  requires right : RightAngle(a, p, b)
  shows OnCircle(p, m, a)
proof
  sorry
```

∛16 is not constructible either. (If x³ = 16, what is (x/2)³?)

```g17 import=Grace.Cumulus.Geometry.Construction.Points exercise
theorem exercise.cube_root_sixteen (x : Real)
  requires cube : x * x * x = 16
  shows ¬Constructible(x)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Geometry.Parallelogram
theorem solution.parallelogram_law (a b c d : Point)
  requires shape : Parallelogram(a, b, c, d)
  shows distanceSquared(a, c) + distanceSquared(b, d) =
    distanceSquared(a, b) + distanceSquared(a, b) +
    distanceSquared(b, c) + distanceSquared(b, c)
proof
  unfold Parallelogram at shape
  obtain ⟨horizontal, vertical⟩ := vector.equal_iff.forward with shape
  have ac := distanceSquared.coordinates at a, c with *
  have bd := distanceSquared.coordinates at b, d with *
  have ab := distanceSquared.coordinates at a, b with *
  have bc := distanceSquared.coordinates at b, c with *
  rw [ac, bd, ab, bc]
  linear_combination (x(a) + x(c) - (3:R) * x(b) + x(d)) * horizontal +
    (y(a) + y(c) - (3:R) * y(b) + y(d)) * vertical
```

With u = A − B and v = C − B the diagonals are v − u and u + v, and
|v − u|² + |u + v|² = 2|u|² + 2|v|². As in `british_flag`, the coefficients
of `horizontal` and `vertical` are there because D is given by an equation.

```g17 import=Grace.Cumulus.Geometry.Circle
theorem solution.thales_converse (a b p m : Point)
  requires middle : Midpoint(m, a, b)
  requires right : RightAngle(a, p, b)
  shows OnCircle(p, m, a)
proof
  have identity := diameter_identity at a, b, p, m with *
  unfold RightAngle at right
  unfold OnCircle
  linear_combination right - identity
```

The dot product at P is |PM|² − |AM|² by the identity and 0 by hypothesis.
The library's form is `right_iff_on_diameter_circle.forward`.

```g17 import=Grace.Cumulus.Geometry.Construction.Points
theorem solution.cube_root_sixteen (x : Real)
  requires cube : x * x * x = 16
  shows ¬Constructible(x)
proof
  intro xC
  have rationals := RealSubfield.rationals
  have two := realNumeral.subfield_mem at rationalReals, 2 with rationals
  have twoC := Constructible.rational with two
  have twoNonzero : (2:R) ≠ 0 by arith
  have halfC := Constructible.div at x, (2:R) with xC, twoC, twoNonzero
  have halfCube : (x / 2) * (x / 2) * (x / 2) = 2
    linear_combination ((1:R) / (8:R)) * cube
  have notHalf := cubeRootTwo.not_constructible at x / 2 with halfCube
  exact notHalf with halfC
```

If x³ = 16 then (x/2)³ = 2, and x/2 would be constructible because the
constructibles form a field. So ∛16 = 2∛2 is not constructible.

Previous: [Trigonometry](math-trig.md). Next: [Cardinality](math-functions.md).
