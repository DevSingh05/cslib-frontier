# Mixed modular circuits for the alternating group on five letters

This research branch studies the size of circuits for testing whether an ordered
product of permutations in the alternating group on five letters is the identity.
The [draft](bounds.tex) gives gate and wire lower bounds. The original
XOR of MOD-3 tests on arbitrary parities remains open here.

## How much does one fewer middle gate cost?

Section 23 treats two ways of combining the bilinear tests from
Section 20. Each copy takes b bits. The new arguments are elementary.
They do not require the tensor price theorem.

**AND of t copies.** With XOR output over MOD-3 tests on literals
and pair parities, the minimum number of MOD-3 tests is exactly **4ᵗ/2** for
sufficiently large blocks. Each test can choose its own weights on
the shared parities. Theorem 61 gives the sufficient range
`b ≥ C t² 256ᵗ` for an absolute constant C. In that range the middle
count is still polynomial in total input length. For fixed t the same
minimum holds with arbitrary bottom gates of width at most three and
sufficiently small constant uniform error. Corollary 62 separately allows quadratic
scores supplemented by wide parities of sufficiently small linear rank,
at sufficiently small inverse-polynomial error.

For the AND of two copies, eight middle tests suffice on Θ(b²)
shared bottom parities. With two through seven tests the optimum rises
to Θ(b⁴) at any fixed bottom width of at least four. Both bounds
count distinct gates and allow arbitrary sharing.

**XOR of t copies.** Fix t and the budget s of MOD-3 tests under XOR.
Write `L = ⌈2t/s⌉`. At any fixed bottom width of at least 2L,
Corollary 60 gives **Θ(b^(2L))** bottom gates, even at sufficiently
small constant uniform error. Width below 2L is insufficient. The
constant can depend on t and s. Theorem 59 gives the more general
rule for an arbitrary fixed Boolean function of the ternary scores.
It counts the sets of row and column pairs whose bits must all
feed a common bottom gate.

With **unrestricted parities**, Theorem 58 gives matching exponents
whenever `⌈4t/s⌉` is even. For example, three copies and two tests
cost Θ(b⁶). The construction takes the trace of a product of two-by-two
matrices to combine an odd number of ternary nonzero tests. With
h ≥ 2 MOD-3 layers above the parities feeding an XOR of at most s
outputs, the exact total gate count for all fixed t, s, h is
`Θ(b^⌈8t/(s 2^h)⌉)`. The lower bound counts bottom gates alone.

## Trading middle gates for bottom gates

Section 22 studies the XOR of t independent bilinear tests from
Section 20. Each block has b bits, so the input length is N = tb.
Fan-in and sharing are unrestricted. Counts refer to distinct gates.

**XOR over MOD-3 over XOR.** Theorem 51 shows that 2t middle tests
need Θ(tb²) bottom parities. Reducing the middle count by any fixed
positive fraction forces **Ω(tb³) bottom parities** for sufficiently
large b. For fixed t and s middle tests the lower bound is
`Ω(b^⌈4t/s⌉)`. For example, on two copies the optimal bottom count
is quadratic with four middle tests, quartic with two and eighth
power with one. With three tests the lower and upper bounds are
cubic and quartic. Section 23 settles the fixed-width case at quartic
size. The unrestricted gap remains open. The lower bounds hold even
if the output can use an arbitrary lookup of all the ternary residues.

The rounding in the exponent comes from representing each binary
frequency by a product of linear factors in a ring where every
variable squares to zero. This turns cancellation of overlapping
parities into a dimension bound. For fixed b and growing t,
the minimum middle count compatible with polynomial size is Θ(t/log t).

**More ternary layers.** Theorem 52 gives matching total gate counts
for each fixed t and h when h layers of MOD-3 tests follow the parities,
including the output. The answer is `Θ(b^⌈8t/2^h⌉)`. For three copies
the exponents at h = 1, 2, 3, 4, 5 are 12, 6, 3, 2, 1.

**Mixed bottom moduli.** Lemma 53 uses random linear maps on input
coordinates to count surviving highest-degree terms. Corollary 54
allows bottom gates with moduli dividing any fixed M. With t = ⌈log₂ N⌉
even uniform error `2^(-(log₂ N)²)` needs `2^Ω((log₂ N)²)` bottom gates
at any fixed upper depth of bounded powers of three.

**Depth and output fan-in together.** Suppose M has a prime factor
other than three. Put h layers of MOD-3 tests above the bottom and
take the XOR of at most s outputs. Theorem 56 shows that polynomial
size is possible precisely when `t log b = O(s 2^h log N)`, for b at
least the minimum block length. With b = t and s = 1 the threshold
is within a constant of log₂ t layers. The theorem also covers
bounded powers of three and gives a small-error version.

**Other odd primes.** Theorem 55 gives a tight formula for the AND of
nonzero block-weight tests modulo an odd prime. For eight blocks
modulo three, two MOD-3 layers need quartic size over parities and
quadratic size over MOD-6 gates. A MOD-9 middle layer under a MOD-3
output needs only linear size over parities.

## Hardness amplification by XOR

Section 21 takes the XOR of `t` copies of the bilinear test below on
disjoint blocks. The total number of input bits is `N`.

* **MOD-3 over MOD-3 over unrestricted parities.** Theorem 48 gives
  **Θ(N^(2t)) gates** for exact computation for each fixed t. Two copies
  cost Θ(N⁴). At uniform error at most N^(-9), two copies still need
  Ω(N^(9/4)) gates. With `t = ⌈log₂ N⌉`, even error `2^(-(log₂ N)²)`
  requires `2^Ω((log₂ N)²)` gates. Fourier supports multiply across
  disjoint blocks. The matching construction groups the two tests from
  each block by their signs and compares the two products modulo three.
* **Prediction on uniform inputs.** With the same upper layers, any
  number of fixed-width Boolean bottom gates and extra wide parities
  of combined binary rank o(t), Theorem 49 bounds the advantage over
  guessing by `exp(-Ω(t))` for sufficiently large blocks. This stronger
  error guarantee depends on the rank restriction.
* **Mixed modular bottom gates.** Corollary 50 uses a shifted MOD-6
  sum of the answers. It allows arbitrary fixed bottom moduli and
  fixed-depth upper layers using powers of one common prime. It gives
  an exponential exact bound in t, even counting only bottom gates.

For the original **XOR over MOD-3 over XOR**, XOR repetition is cheap.
The same output gate can combine all the blocks in O(N²/t) total gates.
More generally, **any Boolean function** of t answers costs at most
(5ᵗ−1)/2 middle gates plus a possible flip on the same pair parities.
This polynomial upper bound for t = O(log N) survives overlapping
copies, arbitrary affine input maps and even a decision tree of
logarithmic depth whose only queries are such tests of polynomial
length. The unrestricted lower bound remains open.

## A tight quadratic gate bound for a different function in P

**Theorem 45 gives Θ(N²) total gates on N input bits.** It counts distinct
bottom gates, even when each one feeds arbitrarily many middle gates.
The target asks whether two bilinear scores on separate inputs are both
nonzero modulo three. Each score is `Q = xᵀAy + u + v` with two shift bits.
Section 20 gives a deterministic polynomial-time construction of A.

Two circuit models have matching bounds.

* **XOR output.** Allow polynomially many MOD-3 tests on shared pair
  parities. The lower bound still holds with any fixed mixture of middle
  moduli, arbitrary fixed-width Boolean bottom gates, and an additional
  `N^(1−δ)` arbitrary-width parities for any fixed δ > 0. If too few pairs
  of inputs interact, one can fix the wide parities on one side of a
  partition and force a matrix of larger rank than the circuit can supply.
* **Unrestricted parity inputs.** Allow any number of MOD-3 tests feeding
  one MOD-3 output test. Over the field of three elements, the target has
  Ω(N⁸) nonzero Fourier coefficients. With B bottom parities the circuit
  has only O((B+1)⁴). The argument also covers an XOR of two MOD-3 tests.

Both lower bounds tolerate sufficiently small inverse-polynomial error.
For the matching upper bounds use literals and pair parities to form two
middle tests, `[Q + Q′ = 0]` and `[Q − Q′ = 0]`. Exactly one accepts when
both scores are nonzero. Either XOR or a MOD-3 test for a sum of one
combines them. The case of unrestricted parities and arbitrarily many
MOD-3 tests under XOR remains open here.

## Mixed middle moduli and dense gates

Theorem 43 allows **any fixed mixture of middle moduli** with XOR output.
For fixed `D ≥ 2`, each bottom gate may compute any Boolean function of
at most D letter positions. Even with sharing and uniform word error at
most `n^(-C)` for a sufficiently large constant C, the circuit needs
**Ω(n³ / log² n) wires** from the bottom to the middle.

If there are polynomially many middle gates, at least Ω(n / log^(D−1) n)
of them must each use Ω(n² / log n) distinct bottom gates. None of the
selected weight rows is generated by the others modulo the common
multiple of the moduli. This gives Ω(n / log n) dense gates for D = 2.
The same count holds for any fixed D if there are `o(n³ / log² n)`
bottom gates.

Section 19 encodes generalized inner product modulo three in the right
part of the word. The [Viola–Wigderson correlation calculation](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=27)
forces a linear number of observations even if some right inputs are
decoded incorrectly. Only the left part needs an exact table on
logarithmically many bits.

**Unrestricted parities.** Corollary 44 gives a tradeoff even with
constant word error at most 1/2000 and any lookup of the middle residues.
For every block placement and coloring in that corollary, either the
middle weight rows need linearly many generators or the bottom parities
touching all colors have linear binary rank on each individual color.
High-rank wiring can satisfy this condition.

## How often can the output XOR be correct?

Section 18 uses the output equation directly. These counting results
are independent of the tensor price theorem.

* **Arbitrary parity wiring.** Fix a target and all weights except those
  on `m` independent input parities in each of `s` MOD-3 gates. The parities
  can differ between gates and have any fan-in. For sufficiently large
  `m` and `s ≤ 2^(m/8)`, at most a `2^(-Ω(ms))` fraction of the assignments
  compute the target exactly. Theorem 39 gives an error tradeoff as well.
* **Random quadratic scores.** Draw a pool with independent uniform
  ternary coefficients on the input pairs. With high probability, no
  nonempty selection of at most `2^(γn)` scores from a pool of that size
  gets within a fixed small constant error of the A₅ word problem. Each
  selected score can be given arbitrary linear terms, bias and a
  nonconstant residue test after the pool is known. Each index can be
  used once. Corollary 41 treats larger pools and sparse edits as well.
* **Reusing the scores.** Corollary 42 allows every gate to take any
  ternary linear combination of the same random generators, chosen after
  seeing them. For a sufficiently small constant η and at most ηn²
  generators, with high probability every exact solution with `s ≥ 1`
  gates needs more than ηs independent linear relations among its
  combinations. This holds even with arbitrary affine corrections and a
  small fraction of pair coefficients edited separately at each gate.

This rules out repairing the random example at the end of Section 17
by tuning the gates or selecting a subfamily. It leaves open whether
carefully chosen exceptional coefficients give small circuits.

## XOR over MOD-3 over XOR

Section 17 derives a necessary condition on unrestricted circuits for the
A₅ word problem under the Euclidean price theorem linked below. Encode each
trit by Boolean tests of affine ternary equations. Theorem 35 says that on
**every** such encoding of linear dimension and linear length, a circuit
with subexponentially many middle gates has a signal requiring linearly
many adaptive queries to ternary quadratics or binary parities.

Corollary 36 gives an exponential lower bound in the original order of
moduli under a condition on the coefficients. For instance, group data bits
in triples and use the three one-hot patterns in each triple. In a dense
quadratic score, each 3×3 cross block becomes quadratic in the trits
precisely when its row sums agree and its column sums agree modulo three.
The proof also allows low-rank deviations and a different sublinear-rank
collection of arbitrary parities at each gate. General matrices can violate
this condition.

## What many gates must do together

Theorems 37 and 38 apply to both the word problem and the MOD-5 weight
test. Encode each trit by the bit pair `00, 10, 01`. A pair of trits can
contribute cubic and quartic terms to a MOD-3 score even if the score
was quadratic on bits. Section 17 puts those coefficients into two
matrices. A pair edit changes all three such coefficients for one pair.

For a polynomial-size circuit with bottom parities on at most two
positions, the draft derives two consequences under the price theorem.

* At least Ω(n / log n) middle gates have independent weight rows.
  Each needs Ω(n² / log n) pair edits to reduce its combined coefficient
  matrix to rank at most a sufficiently small multiple of log n.
* The coefficient pairs themselves span dimension Ω(n / log⁴ n) modulo
  diagonals. In a smaller subspace of dimension at least n^(1/4), every
  nonzero combination needs Ω(n^(3/2) / log⁷ n) such edits.

For unrestricted fan-in these conclusions have explicit alternatives
involving how often bottom parities touch triples. The draft also gives a
polynomial-size family that passes the pair tests for every pairing but
fails the target at the origin. A proof for unrestricted circuits will
need more information about the output than these pair tests supply.

## Exponential gate lower bound

Under the [Euclidean price theorem, Theorem 1.1](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf),
Section 16 gives an exponential lower bound for the A₅ word problem in
the following order, from input to output.

1. Any number of shared, unbounded affine parities.
2. Weighted MOD-4 gates with arbitrary accepting sets and unrestricted fan-in.
3. One weighted MOD-6 zero or nonzero test.

**Corollary 28 forces 2^Ω(n) middle gates.** It also covers MOD-3 output
and XORs of arbitrary two-bit gates in the middle layer. If the error on
uniform valid words is at most `2^(-(log₂ n)^c)` for fixed `c > 1`, it
still forces superpolynomially many middle gates.

Theorem 27 also applies to MOD-5 on bits and to an analogue on trits.
The trit result constrains the coefficients on a binary encoding of
each trit. The [proof](bounds.tex) adapts [Liu and Zhou's controlled
swap construction](https://arxiv.org/pdf/2612.02236v1#page=5) to finite
fields. A quadratic phase has bounded price on a triangle. A projection
of the target gives many copies of a table with strictly higher price
per coordinate. The price difference forces exponentially many terms.

## Gate counts with several output primes

Under the same price theorem and its common-label copying bound,
Corollary 33 gives **2^Ω(√n) MOD-4 gates** for the A₅ word problem with
unrestricted parity inputs and any fixed zero or nonzero output modulus,
including 15 and 30. The same lower bound applies if the output is an OR
of arbitrarily many branches. Each branch can use a fixed number of layers
of modular gates with bounded powers of one prime. Different branches
can use different primes from a fixed finite set.

Theorem 32 gives an exponential bound in the input length for a separate
predicate. A control selects which pairs of registers to swap and the
predicate checks the resulting data against a supplied string. The lower
bound still works when different branches cover different parts of its
accepting set. The predicate itself is in AC⁰. The loss from n to √n in
the word problem comes from implementing a conjunction of checks by a
quadratic-length word.

## Alternating MOD-3 and XOR

Theorem 34 applies the same price theorem to MOD-3 over XOR over MOD-3
for the A₅ word problem. If each bottom gate reads at most `D ≥ 3`
letter positions, the total gate count is at least

```text
Ω(n³ / (D³ log² n)).
```

This is nearly cubic for bounded D. For D ≤ 2 the number of XOR gates
is exponential. Both statements allow unrestricted sharing. The proof
even allows arbitrary Boolean functions in the bottom layer. It looks for
triples of positions read by a single bottom gate. If all the triples
feeding an XOR can be covered by a small number of positions, fixing
those positions turns the XOR into a quadratic polynomial on a word
restriction. Each XOR can use a different cover.

For the original XOR over MOD-3 over XOR, Theorem 1 gives
Ω(n² / (D² log n)) total gates for bottom width D ≥ 2 by counting pairs.
Section 16 gives a one-variable example of why extending a phase from
bits to trits can change the sum used in the exponential proof.

## Unbounded fan-in with arbitrary fixed moduli at depth three

Theorem 26 changes the target to an address function. Use `n = 2^r` data
bits, `n` address bits split into `r` nearly equal blocks, `n` control bits
and one polarity bit. Take the parity of each block to form the address.
Return the selected data bit if every control bit is one, and zero otherwise.
Finally XOR the result with the polarity bit.

Any exact three-layer modular circuit for this function needs **Ω(n^(3/2)) wires**
in the first two layers combined. Both lower layers may mix arbitrary
fixed moduli, share gates and use unrestricted fan-in. The output may test
zero or nonzero modulo any fixed integer. This includes MOD-6 throughout.
For arbitrary two-bit bottom gates, the lower bound rises to Ω(n³ / log² n)
wires between the bottom and middle layers.

One cheap bit in each address block keeps every data position selectable.
The same partial sums must distinguish all data strings, so counting their
possible values suffices. The address function is itself in ACC⁰. This
argument bounds the cost of a three-layer modular circuit for it.

## Joint cancellation at depth three

Theorem 20 gives a wire lower bound with unrestricted fan-in and sharing.
Let `I` count input wires and `J` count wires from the bottom to the middle
layer. Bottom gates are arbitrary modular tests with moduli dividing a fixed
integer. The middle tests use divisors of one fixed prime power. The draft
derives

```text
I + J = Ω(n^(3/2) / √log n)
```

for the exact A₅ word problem with XOR output and for AND with any fixed
nonzero modular output test. With linearly many bottom gates the denominator
drops out. For bottom parities and XOR output the tradeoff on the word problem
is `I J = Ω(n³ / (1 + log(1 + B/n)))`, where `B` counts bottom gates.

The proof adapts the [idea of cancelling a collection of gates at once](https://arxiv.org/pdf/2612.00841v1#page=5)
and gives a self-contained argument using two contractions. The bound counts
wires. It still permits polynomially many gates. With bottom parities, the
same bounds allow all middle moduli dividing twice an odd prime power,
including a mixture of MOD-2, MOD-3 and MOD-6.

## Many dense gates at depth three

Theorems 22–24 cover both exact tasks with polynomially many middle
gates. Now each bottom gate may compute any Boolean function of at
most two positions. A position is a letter for the word problem and a bit
for AND. The lower bounds below count bottom-to-middle wires, including
each use of a shared bottom gate. Theorem 43 above strengthens the word
problem result and allows some error.

| Middle moduli | Bottom gates | Lower bound on `J` |
| --- | --- | --- |
| Divisors of one fixed prime power | Arbitrary on two positions | Ω(n³ / log² n) |
| Divisors of 6 | Arbitrary on two positions | Ω(n^(5/2) / log² n) |
| Divisors of 6 | Parities on at most two positions | Ω(n³ / log² n) |

In the prime-power case, Ω(n / log n) middle gates must each use
Ω(n² / log n) distinct pairs. None of their weight rows lies in the span
of the other selected rows modulo that prime power. For MOD-3 this is
linear independence over the field of three elements.

The proof selects a small set of positions. It records enough partial
sums to recover how the densely connected gates behave on every setting
of these positions. If too few sums were recorded, two inputs agreeing
on them would force the remaining gates to distinguish two different
target values. A contraction rules that out. For arbitrary fixed middle
moduli and fixed bottom width, Theorem 23 gives an exponent above two
by fixing the observations one prime at a time.

Theorem 24 improves the exponent from 7/3 to 5/2 for arbitrary
two-position gates and middle moduli dividing twice an odd prime power.
It finds a binary subspace on every translate of which all the observations
modulo two are affine. On at least one translate the target retains
exponentially many Fourier coefficients in odd characteristic. This forces
Ω(√n / log n) dense middle gates, even when the bottom gates are shared.

## MOD-6 at the output as well

Theorems 25 and 43 cover a zero or nonzero output test on the word problem.
For example, take MOD-6 at the output, a mixture of MOD-2, MOD-3 and
MOD-6 in the middle, and either of the following bottom layers.

* Unrestricted parities give `I + J = Ω(n^(3/2) / √log n)`.
* Arbitrary Boolean gates on any fixed number of positions give
  `J = Ω(n³ / log² n)`, even with error at most `n^(-C)` for large C.

These wire bounds allow arbitrary sharing and any number of gates.
In particular the second bound includes MOD-6 gates on two positions.
The case with unrestricted MOD-6 gates at all three layers remains open
for this argument.

The proof places the right word and its inverse in a commutator. For two
different right products the first pre-test sum can be made zero on the
entire left cube. The second detects a nontrivial set of weights modulo
five. This step uses [Tomar, Theorem 3.40](https://arxiv.org/pdf/2612.00720v5#page=31).
For arbitrary fixed middle and output moduli, even if all the primes
2, 3 and 5 occur, Theorem 43 gives `J = Ω(n³ / log⁴ n)` at fixed
bottom width by a separate self-contained argument.

## A necessary condition without a partition hypothesis

Corollary 19 applies to any polynomial-size XOR of Boolean signals computing
the word problem. Some single signal must have high binary matrix rank across
almost every partition of the letter positions. More precisely, for each fixed
`δ > 0` it has rank exceeding `2^(cδ n)` for some positive constant `cδ` on
all but `2^(δ n)` of the `2^n` oriented cuts of the first `n` letters. The
suffix letter can be placed on either side. The proof uses a dihedral subgroup
of A₅ and a random comparison cut.

Theorem 18 gives a related necessary condition on the independent-set target
for zero or nonzero tests of **any fixed output modulus**, including MOD-9.
It counts how many easy partitions a gate can have. The earlier theorem for a
short list of partitions uses stronger arithmetic hypotheses on the modulus.

Section 24 shows the obstruction to turning these statements into a general
size bound. A single MOD-3 gate on linearly many literals and pair parities can
already have exponential rank across every balanced partition.

## Euclidean geometry and mixed moduli

Section 11 uses the [Euclidean price theorem](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
and adapts [Sra's argument with two auxiliary sites](https://hexagonmath.org/pdf/2611.01066v1#page=5).
It allows different gates to use different partitions of the input bits.

Corollary 15 considers a graph with one input bit per vertex. The output tests
whether the number of edges joining two selected vertices is divisible by five.
For an explicit constant-degree expander this gives a language in P. Suppose the
circuit outputs the XOR of `s` functions. Each has binary matrix rank at most
`2^r` across one of `t` partitions chosen by the circuit. Each side must have at
least a quarter of the `N` inputs. Then

```text
r + log₂(5(s + 1)) = Ω(N / √t)    for t ≤ c N / (log₂ N)^(3/2).
```

For example, each function can be a modular gate on arbitrarily complicated
inputs that are each computed on one side of its partition. In that case the
rank is at most the modulus. The draft also allows limited communication
between sides and proves a small-error variant. The cut restriction is
essential. With unrestricted wiring, a single MOD-5 gate fed by literals
and two-bit parities already computes this graph predicate.

## Composite output gates

Section 12 changes the target to testing whether the selected vertices form
an independent set, with one extra bit to select the output polarity.
Theorem 16 gives the same asymptotic size bound for an output testing zero
or nonzero modulo any fixed integer whose odd part is squarefree. Examples
include MOD-6, MOD-8, MOD-12 and MOD-24. Here each signal has a factorization
of length at most `2^r` over the output residue ring across one listed cut.
In particular, at most `2^r` monochromatic rectangles suffice.

The proof uses the common-label copying result in the Euclidean paper. For
repeated factors of two it uses the integral congruence case of
[Arithmetic tensor geometry, Theorem 8.1](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
This target is in AC⁰. The lower bound concerns how the circuit combines
inputs across the partitions.

## A separate partition for every gate

Theorem 17 applies to both graph targets. Replace the short list of partitions
by a common real subspace of dimension `d` perpendicular to the constant vector.
Each gate chooses a partition whose ±1 sign vector on the active vertices has
at least a fixed positive fraction of its norm in that subspace. For example,
the gate can change any quarter of the signs in a common balanced partition.
This permits exponentially many distinct choices.

For fixed `d` and `r = o(N)`, the circuit still needs exponentially many
signals. For `d ≤ N^(1−δ)` with fixed `δ > 0` and polylogarithmic `r`, the
bound remains superpolynomial. Section 13 also gives a small-error version.
The subspace condition leaves open the case of unrelated partitions.

## Other bounds

For dense quadratic scores, Section 8 gives an exponential lower bound when the
quadratic parts lie near a common low-dimensional space. It also shows how to
extract a space of matrices with large minimum rank from any polynomial-size
representation by quadratic residue tests.

Sections 9 and 10 show how to fix shared bounded-degree polynomials while
preserving a weighted modular target. For example, take the language of strings
`1^q 0 x` where `q >= 2` divides the number of ones in `x`. A tree may query
quadratics over two fixed prime fields up to `n^(1/6)` times per field on a
path, then choose a depth-two modular circuit on the original bits. With the
fixed gate moduli and acceptance rules in Section 10, some leaf needs
`2^Ω(n^(1/8))` gates. The tree itself can have any number of leaves.

The composite output reductions in Sections 6, 7 and 10 and the additional
weight predicate in Section 15 use [Tomar, Theorem 3.40](https://arxiv.org/pdf/2612.00720v5#page=31).

## Reproduce the checks

From this directory, run the following with Python 3.10 or later and a TeX
installation with pdfLaTeX, Latin Modern, AMS fonts, geometry, microtype and hyperref.

```sh
python3 check.py
mkdir -p build
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build bounds.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build bounds.tex
```

Open `build/bounds.pdf`. The [checks](check.py) exercise finite examples.
They do not verify the general arguments. This is AI-assisted research without
Lean verification or human review.
