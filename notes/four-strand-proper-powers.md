# Proper powers of four-strand braids

Lean proves that the knot closure of a proper power of a four-strand braid
has nonunit Jones polynomial. The exponent can be any natural number
greater than one. The seed braid may have any closure.

The first Laurent trace derivative at the Burau parameter minus one is
integral for each block. Evaluate in pairs of integers that retain the
value and the first derivative. Multiplication of these pairs implements
the product rule. For either block, let M be the matrix of the seed,
A its value at minus one, and B its derivative there. Cyclicity of trace
gives

```text
tr((M^n)')(-1) = n tr(A^(n-1) B).
```

Consequently the folded trace derivative minus the standard trace
derivative is divisible by n. The existing first-order unit-Jones
condition forces this difference to be 1 or -1 for a knot closure.
Markov invariance then excludes a four-strand proper-power representative
of any knot with unit Jones polynomial, including representatives obtained
after changing braid width.

The proof uses the Laurent trace identity from
`four-strand-unit-constraints`. The two rational trace evaluation theorems
share their evaluation proofs with the integer first-derivative
specialization.

Both changed modules compiled and passed targeted kernel replay on the
pinned Lean 4.36.0 toolchain. The three public proper-power theorems use
only Comparator-permitted axioms. The downstream four-strand modules
rebuilt, and task lint and whitespace checks passed.

## Signed full twists of powers

Let p be the n-fold power of a four-strand word w, and let m be the
integer full-twist index. Write tau for the folded trace of p at minus
one. Lean checks that the signed twist adds the integer
`2*m*(2-tau)` to the difference of the two trace derivatives. A knot
with unit Jones in this family must satisfy

```text
2*m*(2-tau) = (-1)^(-(writhe(p)+1)/2)  (mod n).
```

In particular, the correction is coprime to n. The folded matrix at
minus one has determinant one. Cayley–Hamilton gives the trace recurrence
for its powers, so a seed trace congruent to two modulo any integer
retains that congruence under powers. A common divisor greater than one
of n and the seed trace minus two therefore excludes every signed
full-twist index.

For the seed `sigma_1 sigma_2 sigma_3^-1` the folded trace is two.
Lean checks that every signed full twist of every odd proper power of
this seed closes to a knot with Jones polynomial different from one.
The closure permutation proof uses the exponent modulo four.

The updated module compiled and passed targeted kernel replay. The
congruence, coprimality, trace recurrence, divisor obstruction and
mixed rotation family use only permitted axioms.

## The second derivative at one

Nested first jets check the second derivative of the trace of a power
without expanding the word. The outer slope is an integer multiple of
the exponent in the inner jet ring, so its slope is also divisible by
the exponent. At parameter one, the folded trace of a four-strand knot
vanishes by reciprocity and odd writhe. The unit-Jones Laurent identity
then gives standard trace minus one and second-order equation
`10 + 2*T3(1) + 3*T3''(1) + T2''(1) = 2*k²`, with
`k = (writhe+1)/2` for the twisted word.

For n repetitions and m signed full twists, the second derivatives of
the untwisted traces are multiples of n, as are their first derivatives.
The shift by `t^(4*m)` in the standard block contributes
`-(4*m)*(4*m-1)` to its second derivative modulo n. The folded shift
contributes zero since the folded trace at one vanishes. Using the
writhe of the twisted word in the second-order equation gives

```text
n divides 15*((4*m)^2 - 1).
```

If n is coprime to fifteen, Lean cancels the factor fifteen. Combining
with the first derivative at minus one also gives that n divides
`tau*(tau-4)`, where tau is the folded trace of the untwisted power at
minus one. In particular, Lean checks that a seventh power with knot
closure can have unit Jones after signed full twists only when the twist
index is two or five modulo seven.

The module compiled and passed targeted kernel replay. The twist-index
constraint, the seventh-power case, and the folded trace product
constraint use only Comparator-permitted axioms.

## The second derivative at minus one

The substitution `t = -u` evaluates the same second derivative at
`u = 1`. Combining it with the first derivative at minus one gives the
factored cubic congruence

```text
n divides (4*v - 1)*(6*v^2 - 4*v - 1), where v = sign*m.
```

Here `sign = (-1)^(-(writhe(power)+1)/2)` is determined by the untwisted
power. Together with the equation at one, this proves that the following
three quantities vanish modulo n in the stated exponent range.

```text
4*m - sign
foldedTrace(power, -1)
writhe(twisted power) - 3*sign
```

The range allows exponents coprime to fifteen. It also allows powers of
three and five when the exponent is either coprime to three or divisible
by twenty-seven, and either coprime to five or divisible by twenty-five.
For example, the conclusion applies to exponents twenty-five,
twenty-seven, and their product. In the coprime-to-fifteen case, when
the exponent exceeds six and the writhe lies between minus three and
three, the only possible writhes are minus three and three.

For an odd exponent in this range divisible by seven, a seed whose
folded trace at minus one squares to two modulo seven is excluded for
every signed twist index. The recurrence for the folded trace shows
that its odd powers have trace congruent to either the seed trace or
its negative modulo seven. Neither residue is zero. Lean verifies the
obstruction for the seed `sigma_1 sigma_2^-1 sigma_3` and verifies that
its odd powers have knot closure.

Both `FourStrandProperPowers` and `FourStrandTwistedPowerResidues`
compiled and passed targeted kernel replay. The cubic congruence,
three simultaneous residue conditions, small-writhe consequence, and
infinite family use only permitted axioms.

## Exact writhe from Laurent coefficients

For a knot closure of a signed full twist of an `n`-fold four-strand
braid power, let `s = (-1)^(-(writhe(w^n)+1)/2)`. Lean proves that unit
Jones forces the total writhe to equal `3*s` if any divisor `d > 1` of
`n` meets the following conditions.

- `d` does not divide 30.
- `d` is coprime to 3 or divisible by 27.
- `d` is coprime to 5 or divisible by 25.

Two corollaries cover every exponent with a nontrivial divisor coprime
to fifteen, and every exponent divisible by twenty-five or
twenty-seven. The theorem needs no prior bound on the writhe.

For each of the standard and folded trace polynomials, if `c_e` is the
coefficient in degree `e`, the Euler derivative of a matrix power gives
`n | e*c_e`. The signed full twist shifts the two trace polynomials by
`4*m` and `6*m`. The second-derivative congruences give `d | 4*m-s`.
Apply the shifted unit-Jones equation in degree `-s`. The three standard
degrees reduce modulo `d` to `-2*s+1`, `-2*s`, and `-2*s-1`. Twice
the folded degree reduces to `-5*s`. All four reduced degrees divide 30,
so every trace contribution multiplied by 30 is divisible by `d`.
The constant block has coefficient one. Since `d` does not divide 30,
the degree must occur in the two-monomial unit-Jones expression. Those
two possibilities put the writhe within two of `3*s`, and the writhe
congruence modulo `d >= 3` gives equality.

The pinned Lean 4.36.0 toolchain compiled the eight proof modules in
this change. Targeted kernel replay also passed for the unchanged
`FourStrandRotation` and `FourStrandSignedTwists` dependencies. The
five public coefficient and writhe theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. Task lint and whitespace checks
passed.

## Writhe bound for every proper power

Lean proves that the total writhe of a unit-Jones knot that is a signed
full twist of a proper power on four strands lies between minus three
and three. This holds for every exponent greater than one.

When five divides the exponent, write `r = m % 5`. The first derivative
congruence excludes `r = 0`. Use the coefficient in degree 2 if
`r = 1` and degree `2-r` otherwise. The three shifted standard
trace coefficients and the folded trace coefficient vanish modulo
five. The constant block forces that degree to occur on the right,
giving total writhe `2*r-5`.

When three divides the exponent, the twist index is one or two modulo
three. In degrees divisible by three, compare the unit-Jones
coefficient equation with its adjacent degree in the standard trace
shift. The surviving standard trace coefficient cancels. Modulo three
the shifted folded trace has coefficients of the difference of two
monomials. Their degrees are `-3` and `-k-1` in the first case, or
`3` and `2-k` in the second, with `k = (writhe+1)/2`. If the
degrees coincide, their equality fixes the writhe at three or minus
three. Otherwise the folded trace has nonzero coefficients exactly at
those two degrees modulo three. Its odd-writhe reciprocity forces their
sum to equal the writhe, again giving three or minus three. If neither
prime divides the exponent, the coprime-divisor theorem already
applies with the exponent itself.

The changed modules compiled and passed targeted kernel replay on the
pinned Lean 4.36.0 toolchain. The coefficient reciprocity, the two
prime-divisor results, and the general bound use only `propext`,
`Classical.choice`, and `Quot.sound`. Task lint and whitespace
checks passed.

## The remaining writhe-one case

Lean now confines writhe one and minus one to exponent five. Divisibility
by three already forces writhe three or minus three. If five does not
divide the exponent, the coprime-divisor theorem applies to the exponent
itself. Divisibility by twenty-five also forces writhe three or minus
three. In the remaining case, the quotient by five is coprime to fifteen,
so the coprime-divisor theorem forces that quotient to be one.

There is a separate spectral constraint at Burau parameter one-sixteenth.
If a four-strand signed full twist of a proper power has writhe one or
minus one, its folded trace cannot be the three-crossing unknot trace
`1 + (-1/16)^writhe`. Together with the determinant, that value would
give two distinct rational eigenvalues, one and `(-1/16)^writhe`. The
seed matrix commutes with the twisted power and acts by a rational scalar
on each of the two eigenspaces. Lean checks the argument using the
rank-one matrices formed by subtracting each eigenvalue times the
identity. The ratio of the two scalars, or its inverse, would give an
odd proper root of `-1/16` in the rationals. A rational nth power has
denominator equal to the nth power of the reduced denominator, and 16
is never such a power for odd `n > 1`.

The exact Jones evaluation at this parameter then excludes standard
Burau trace `-241/16` at writhe one or minus one for unit-Jones signed
proper powers. The exponent-five case remains open. A separate Lean scratch
check found that the fixed trace window cannot supply the folded unknot
trace by linear interpolation. At each of its four degrees, 273 times
the folded shape coefficient equals 16 times the sum of the two standard
shape coefficients.

Targeted kernel replay passed for `FourStrandFoldedReciprocity`,
`FourStrandTwistedPowerResidues`, and `FourStrandFoldedPowerSpectrum`
with Lean 4.36.0. All four exponent, writhe and trace obstructions use only
`propext`, `Classical.choice`, and `Quot.sound`. Task lint and
whitespace checks passed.

## Normalized fifth powers

A unit-Jones signed proper power of writhe `s = ±1` is Markov
equivalent to a fifth power whose seed has writhe `5*s` and whose
outer full-twist index is `-2*s`. Lean checks centrality of the
twelve-crossing full twist by positive Artin relations on the three
generators and extends it to all signed words. In the exponent-five
case, the unit-Jones residue is `s = 2*(m % 5)-5`. This makes
`m+2*s=5*j` for an integer `j`. Moving that twist into the five
copies replaces the seed by its twist of index `j` and gives the
stated normalization.

Modulo five, the normalized fifth power has standard trace shifted
by `-8*s` equal to `-t^(2*s)`, and folded trace shifted by
`-12*s` equal to `t^(3*s)-t^(-2*s)`. These identities are checked
coefficient by coefficient. The Euler divisibility theorem kills every
untwisted exponent outside multiples of five. In the normalized
Jones equation the standard central degree sees only one trace term.
The equation in the remaining folded residue class then determines the
folded coefficients.

There is an actual writhe-one example in this family. The seed
`(sigma_1 sigma_2)^2 sigma_3` has the expected trace shape. Lean proves
that its fifth power with two negative full twists is the unknot, by
checking a 41-edit Markov certificate from the 49-crossing braid to
the empty one-strand word.

The normalization, trace congruences, and example compiled and passed
targeted kernel replay using Lean 4.36.0. Their public statements
use only Comparator-permitted axioms. Task lint and whitespace
checks passed.

## Uniform-sign normalized seeds

The normalized detection theorem covers every seed with uniform
crossing signs. A positive seed of writhe five has five crossings.
The first derivative Jones condition requires its folded fifth-power
trace at minus one to be three modulo five. The determinant-one
recurrence computes that fifth-power trace from the seed trace
`x` as `x^5-5*x^3+5*x`. The finite Lean check tests the 243
positive five-crossing words for the closure permutation and this
trace residue. Every word passing both checks has a replay of
positive Artin moves and cyclic permutations to the example seed.
Centrality transports that conjugacy through the signed fifth power,
and the example's Markov certificate then gives the unknot.

The mirrored result covers negative seeds. Lean checks that the
reversed four-strand full twist represents the same Artin element,
so mirroring exchanges its positive and negative powers. Thus a
counterexample in the normalized writhe-one or writhe-minus-one
family needs both crossing signs. With seed writhe five or minus
five, this gives at least seven crossings in the normalized seed.

The conjugacy transport, mirror step, uniform-sign detection, and
seven-crossing lower bound passed targeted kernel replay at Lean
4.36.0. Their axiom audits use only Comparator-permitted axioms.
Task lint and whitespace checks passed.

## Trace residues of the fifth-power seed

The normalized trace constraints also determine the residue of every
coefficient of the seed itself. For a unit-Jones knot closure of
`Delta^(-4*s) w^5`, where `s = ±1` is the closure writhe, the standard
seed trace is `-t^(2*s)` modulo five. The folded seed trace is
`t^(3*s) - t^(2*s)` modulo five. These identities hold for every seed
length and either crossing sign.

For both trace matrices, the difference between the trace of the fifth
power and the fifth power of the trace is divisible by five over the
integer Laurent ring. The fifth power of a Laurent polynomial reduces
modulo five to the same polynomial with degrees multiplied by five.
Comparing coefficients in degrees `5*e` transfers the existing
normalized power constraints to the seed. The proof uses exact ring
identities and integer divisibility.

The new modules and their affected dependencies compiled with Lean
4.36.0. The residue theorem and its public ingredients use only the
Comparator-permitted axioms.

## Seven-crossing normalized seeds

A mixed-sign seed of length seven and writhe five has exactly one
negative crossing. Rotate it to the front. The knot permutation of the
fifth power forces the seed permutation to have no fixed column. The
seed trace congruence forces degrees zero and one of the
three-dimensional Burau trace to vanish modulo five.

Lean checks the `3^7` generator-index choices with the negative sign
at the front. For every choice that passes the fixed-column and two
trace tests, at most five local edits with cyclic rotations shorten the
seed to a positive five-crossing word. The edits are signed Artin
commutations, three-letter relations, and cancellation. The search
returns the shortened word together with its proof of equivalence.
The existing positive-seed theorem and mirror invariance then give
Jones detection through seed length seven for either normalized writhe.
The seed length is odd, so an outstanding counterexample in the
writhe-one or writhe-minus-one proper-power family needs at least nine
crossings in its normalized seed.

The finite check runs in the Lean kernel in nine groups split by the
first two generator indices. The module compiled with Lean 4.36.0.
Both public theorems use only the Comparator-permitted axioms.
Targeted kernel replay, task lint, and whitespace checks passed.

## Exact characteristic polynomial for the writhe-one seed

For a normalized writhe-one unit-Jones knot, the three-dimensional
Burau trace of its writhe-five seed is exactly `-t^2`, coefficient by
coefficient over the integers. At regular rational parameters its
characteristic polynomial is `(x + t^2)(x^2 + t^3)`. There is no bound
on seed length or crossing signs in this result.

Write `t = u^5` and scale the seed matrix by `u^(-8)`, so its fifth
power is the Burau matrix of the normalized representative. Its three
characteristic coefficients are `u^(-8) T(u^5)`, `-u^9 T(u^(-5))`,
and `-u`, where `T` is the standard seed trace. The first two occupy
distinct exponent classes modulo five. The determinant of the identity
minus the fifth power is `u^(-5) + 1 + u^5 + u^10` by the small-writhe
determinant formula.

The fifth Newton sums express this determinant in the three seed
coefficients. At five times the largest degree of the first two
coefficients, only their unmixed fifth powers can contribute if that
degree exceeds two. Their disjoint exponent classes preclude
cancellation. Thus both reindexed traces have degree at most two.
The ordinary and reciprocal bounds force the seed trace to be a
single term in degree two, and the determinant coefficient in degree
ten forces its coefficient to be minus one. The characteristic
factorization follows from reciprocity and the seed writhe.

The Laurent degree bounds and matrix identities compiled and passed
targeted kernel replay at Lean 4.36.0. The residue module still
compiles. The public trace and characteristic polynomial theorems use
only Comparator-permitted axioms.

## Exact folded trace and the trefoil seed polynomial

For the same normalized writhe-one family, Lean determines the
folded seed trace exactly as `t^3 - t^2`. The standard seed
characteristic coefficients give standard trace `-t^10` for the
untwisted fifth power by the fifth Newton identity. The unit Jones
trace equation then fixes its folded trace as `t^15 - t^10`.

The folded seed determinant is `-t^5`. If its trace is `x`, its
fifth-power trace is `x^5 + 5*t^5*x^3 + 5*t^10*x`. If the highest
degree of `x` were greater than three, its fifth would contribute an
uncancelled coefficient above degree fifteen. The bound of three and
the folded trace's reciprocal antisymmetry at writhe five confine the
seed trace to degrees two and three. The coefficient in degree fifteen
of the power makes the degree-three coefficient one.

For a normalized writhe-one fifth power with knot closure, having
Jones polynomial one is equivalent to the two exact seed trace
formulas. For the reverse implication the formulas match both traces
of the checked example seed. The two Newton identities transport
that equality through the fifth power. Full-twist scaling and the
weighted Jones trace equation then give the example's Jones polynomial.
The two exact traces also give the seed itself the Jones coefficients
of the positive trefoil. Two destabilizations, one braid relation,
and cycling identify the example seed with the positive two-strand
trefoil braid.

The changed modules compiled and passed targeted kernel replay at Lean
4.36.0. The residue and seven-crossing developments still compile.
The exact folded trace, trefoil comparison, and equivalence use only
Comparator-permitted axioms. Task lint and whitespace checks passed.

## Both writhe signs

Mirroring reverses the Laurent degrees in both Burau traces. In the
Temperley–Lieb description it exchanges the two generator weights
and preserves the loop value. The checked change of basis translates
this to reciprocal Burau parameters. Laurent separation on squared
parameters gives the coefficient identity at every degree.

For writhe `s = ±1`, the normalized fifth power has unit Jones
polynomial exactly when the seed traces are `-t^(2*s)` and
`t^(3*s) - t^(2*s)`. The standard Burau characteristic polynomial of the
seed is `(x + t^(2*s))(x^2 + t^(3*s))` at regular rational parameters.
The seed has the Jones polynomial of the trefoil with crossing sign
`s`. The normalized trace criterion requires no knot hypothesis since
unit Jones coefficients imply a knot closure by evaluation at one.

Combining normalization, the seven-crossing detection proof, and
both exact trace identities gives a single necessary condition for
any remaining signed proper-power counterexample at writhe `±1`.
It must have a normalized fifth-power seed with at least nine
crossings, the two prescribed traces, and a knot closure with the
Jones polynomial of the corresponding trefoil.

Lean 4.36.0 compiled the changed modules and replayed them in the
kernel. The mirror, Jones-at-one, and normalized-seed results use
only Comparator-permitted axioms. Task lint and whitespace checks passed.

## Folded seed in the three-strand Artin group

In the folded image, the first and third generators map to the first
three-strand generator. Lean identifies its two-dimensional trace
with the reduced Burau trace of this three-strand word. At parameter
minus one the exact seed trace is minus two. The cyclic normal form
uses products of upper and lower shears. Their trace is at least two
plus the product of the two shear counts, so the trace condition
forces a single shear direction. The normal form is consequently a
central full-twist power times a power of one generator.

For seed writhe `5*s`, the trace of this normal form at parameter
four is `64^d - 4^(5*s)*64^(-d)`, where `d` is the central exponent.
This expression is strictly increasing in `d`. The exact seed trace
forces `d = s`, and the remaining writhe is `-s`. A three-strand half
twist exchanges the two generators. Thus the folded seed is cyclically
Artin-equivalent to the full twist of index `s` followed by the second
generator of sign `-s`. This holds for either writhe sign and for all
seed lengths.

The five changed Lean modules compiled and passed targeted kernel
replay at Lean 4.36.0. The trace-two classification and the folded
normal form use only Comparator-permitted axioms. Task lint and
whitespace checks passed.

## Folding-kernel reduction

The identification of the two outer generators defines a homomorphism
from the four-strand Artin group to the three-strand group. Including
the first two generators gives a section. A conjugating element in the
folded group can therefore be lifted to a conjugating element of the
original braid.

Write `a`, `b`, and `c` for the four-strand generators and put
`X = c*a^(-1)` and `Y = b*X*b^(-1)`. Lean proves that `X` and `Y`
generate the kernel of folding. Conjugation by `a` fixes `X` and
sends `Y` to `X^(-1)*Y`. Conjugation by `b` sends `X` to `Y` and
`Y` to `Y*X^(-1)*Y`. The inverse conjugations also preserve the
subgroup. These identities let Lean factor an arbitrary word into a
product in the kernel followed by the included folded word.

For either sign `s`, choose the known five-crossing seed of that sign
as reference. Every normalized unit-Jones fifth-power seed can be
cycled to a product of an element of this two-generator kernel and
the reference seed. Within this coset, the normalized fifth power
has Jones polynomial one exactly when the standard Burau trace of
the seed is `-t^(2*s)`. The folded trace and writhe agree with those
of the reference automatically. The reduction from an arbitrary
signed proper-power counterexample at writhe `s = ±1` gives a seed
of at least nine crossings in this coset and a nonidentity kernel
factor.

For the positive reference `r = σ₁σ₂σ₁σ₂σ₃`, conjugation by `r`
sends `X` to `X⁻²Y` and `Y` to `X⁻¹`. For either reference sign,
if the factor `k` has the form `q r q⁻¹ r⁻¹`, the seed is conjugate
to the reference. Lean transports the unknot proof through that
conjugacy and the normalized fifth power.

The four changed modules compiled and passed targeted kernel replay at
Lean 4.36.0. The folding map, kernel description, and counterexample
reduction use only Comparator-permitted axioms. Task lint and
whitespace checks passed.

### Powers of one kernel generator

The module `Proofs/FourStrandCyclicFoldKernel.lean` excludes every
integer power of `X` or `Y` as a counterexample factor for the
positive reference. At Burau parameter four, `X` acts with fixed
eigenvectors and eigenvalues `-4`, `1`, and `-1/4`. Taking the trace
after multiplying by the reference matrix gives

`tr B(X^n r) = -(4/5)(16(-4)^(-n) + (-4)^n + 3)`.

The required trace `-16` forces `(-4)^n` to be `1` or `16`, hence
`n = 0` or `n = 2`. The first gives the reference seed. For the
second, explicit Artin moves and cyclic rotations shorten `X²r`
to `σ₂σ₁σ₃³`, so the short-seed theorem applies. Conjugation by `r`
sends `Y` to `X⁻¹`, giving the same exclusion for powers of `Y`.
The mirror transport proves the exclusion for the negative reference
and powers of either mirrored generator. The module passed targeted
Lean kernel replay and an axiom audit.

### Products of two kernel powers

`Proofs/FourStrandFoldKernelBurau.lean` computes the standard Burau
trace for the seed `X^p Y^q r` using the eigenbasis of `X` and the
middle-generator conjugate basis for `Y`. After substituting `t = -u`
and clearing `(t+1)^2`, the difference from the required trace is a
Laurent polynomial in `u`. For `p ≠ 0,-1` and `q ≠ 0,1`, one of four
extremal terms has coefficient `1`, according to the signs of `p`
and `q`. In the four sign regions `(−,−)`, `(−,+)`, `(+,−)`, and
`(+,+)`, the respective exponents are `1+p+q`, `3-p+q`, `5+p-q`,
and `1-p-q`. Thus unit Jones forces `p = 0`, `p = -1`, `q = 0`,
or `q = 1`.

`Proofs/FourStrandTwoRunKernel.lean` proves that each surviving case
has unknot closure when its normalized fifth power has unit Jones.
The zero exponents use the single-generator result. The seed with
`q = 1` is conjugate to `X^(p+3) r`. For `p = -1`, it is conjugate
to `Y^(q-1) X² r`, which cycles to `X^(3-q) r`. More generally,
`Y^q X^p r` is cyclically equivalent to `X^(p-q) r`, so the reverse
product order needs no trace restriction. The mirror transport
handles both product orders at the negative reference using the
mirrored generators. The three changed proof modules passed targeted
Lean kernel replay. The new detection and trace statements use only
Comparator-permitted axioms.

### Arbitrarily many large alternating runs

`Proofs/FourStrandLongKernelRuns.lean` excludes alternating factors
of arbitrary length when every run has exponent of absolute value
at least six. It covers both writhe signs with the corresponding
kernel generators. For a factor starting with `Y` and ending with
`X`, the proof requires opposite signs on those two runs.

At `t = -u`, each run acts diagonally in its own cleared eigenbasis.
The ordinary transitions have maximum Laurent degrees three and two.
Each outer corner lies within two degrees of its transition bound.
The reference transition has maximum degree four and its nonzero
outer corners have degree two or four. The two same-index outer
corners vanish on the reference transition from the `X` basis to
the `Y` basis, which accounts for the endpoint condition.

Splitting each run's power between its two adjacent matrices gives
each half a degree gap of at least three. Every transfer therefore
has a single nonzero coefficient at its leading degree. These
coefficients multiply along the selected indices and yield a
nonzero leading trace coefficient. For `m` runs its degree is at
least `6*m+2`. After clearing the same denominators, the required
trace has degree at most `2*m+2`. The argument uses induction on
the number of runs, with fixed-size checks only for the bridge
entries and changes of basis. The three new modules passed targeted
Lean kernel replay and an axiom audit.

### Three-copy bound and endpoint reduction

The degree obstruction now applies from three copies per run. Allocate
zero incoming copies for a negative first-generator run, one for a
positive first-generator or negative second-generator run, and two for
a positive second-generator run. The remaining copies go to the
outgoing transfer. The verified entrywise bounds permit ties in the
preferred row and give strict degree loss in every other row.

When two transfers compose, the second transfer has only one leading
row, so the selected coefficients still multiply with no additional
terms. The trace of the cleared product has a nonzero coefficient at
degree at least the sum of the run lengths plus two. This exceeds the
required `2*m+2` for `m` runs of at least three copies. The proof covers
the same compatible endpoints as the six-copy result, for both signs.

`Proofs/FourStrandKernelEndpointReduction.lean` also handles many
same-sign endpoint pairs of the form `Y^p ... X^q`. Cycling the first
run through the reference combines the endpoints into `X^(q-p)`.
When the alternating middle is nonempty with all runs of at least
three copies, equality of `p` and `q` removes both end runs. A
remaining exponent of magnitude at least three becomes a new final
run. In both cases the reduced factor starts with `X`, and the trace
obstruction applies. The corresponding negative-reference result
uses the mirrored generators.

The four changed modules passed targeted Lean kernel replay and an
axiom audit. Task lint and whitespace checks passed.

### All endpoint orientations

The endpoint condition can be removed for alternating factors with
at least three runs of at least three copies each. In the case where
cycling the initial `Y` run leaves a terminal `X` run of magnitude
one or two, absorb that short run into the reference word. The four
resulting closing matrices satisfy the same entrywise degree bounds
for the asymmetric split. Their selected leading coefficients are
nonzero, and the degree comparison needs only the long middle runs.
This covers every difference `q-p` between the same-sign endpoint
exponents.

The unified Lean theorem gives a trace obstruction for every sign
pattern and endpoint orientation with three or more runs. The
closure theorem also covers one and two runs by the earlier Artin
and trace arguments. The mirror transports both results to the
negative reference. The three changed modules passed targeted
kernel replay, the Comparator axiom audit, and task lint.

### Ordered pairs in arbitrary kernel words

`Proofs/FourStrandFoldKernelMoments.lean` computes the derivative of
`tr B(k r)` at `t = -1` for any signed kernel word `k` and the positive
reference `r`. Write `p` and `q` for its exponent sums in `X` and `Y`,
and `V` for the sum of the sign products over all ordered pairs in
which an `X` letter precedes a `Y` letter. The checked derivative is
`(p-q-1)^2 + 1 + 8*V`. The unit-Jones standard trace requires derivative
`2`, so `(p-q-1)^2 + 8*V = 1`, in particular `V ≤ 0`.

At minus one, the value matrices act as translations fixing a common
vector. The proof tracks two coordinates of the derivative of that
vector and the derivative of the trace through each prepended letter.
This gives the formula at any word length without a trace computation
on a list of candidate braids.

A kernel factor whose letters all have the same sign has `V ≥ 0`, and
in this family `V = 0` forces all `Y` letters to precede all `X` letters.
The reverse two-run theorem then proves unknot closure under the
unit-Jones hypothesis. The same statement holds at the negative
reference with the mirrored generators. There is no lower bound on
run length in this uniform-sign result. The changed modules passed
Lean kernel replay and an axiom audit, along with task lint and the
whitespace check.

### Products of squared kernel generators

`Proofs/FourStrandFoldKernelSquaredMoments.lean` computes the second
trace derivative at `t = 1` for factors written in `X²` and `Y²`.
Here `p`, `q`, and `V` count the signed squared letters. The derivative
is `-(2*p-2*q-1)^2 - 1 - 16*V`. At one, each squared generator has
identity value matrix, so its first derivative contributes additively.
The second derivative then follows by induction from the first
matrix derivatives and the product rule.

Expanding the squared letters doubles the exponent sums and quadruples
the signed pair count. The first derivative at minus one therefore
forces `(2*p-2*q-1)^2+32*V = 1`. The second derivative at one forces
`(2*p-2*q-1)^2+16*V = 1`. A normalized unit-Jones fifth power with
such a factor consequently has `V = 0` and `p-q` equal to zero or
one. The result also holds for the mirrored squared generators at
the negative reference. Lean kernel replay and the axiom audit
passed for both changed modules.

### Mixed signs and short lists of squared runs

`Proofs/FourStrandFoldKernelRunMoments.lean` expands a list of runs
written in `X²` and `Y²` and evaluates its signed ordered-pair count
without expanding matrices. Three alternating nonempty runs have
one nonzero product contributing to the count. The same holds for
four nonempty runs in `Y,X,Y,X` order. Both orders contradict the
zero ordered-pair condition for unit Jones. Lean checks the mirrored
obstructions as well.

When each squared generator has a fixed sign, each contributing
ordered pair has the same sign, even if the two generators have
opposite signs. The zero count forces every second-generator letter
to precede every first-generator letter. Unit Jones in that order
implies unknot closure by the reverse two-run theorem. This applies
to arbitrary run lengths and to the mirrored kernel.

In the forward four-run order `X^(2*a) Y^(2*b) X^(2*c) Y^(2*d)`,
Lean specializes the two derivatives to `a*(b+d)+c*d = 0` and
`(a+c)-(b+d)` equal to zero or one. The changed modules passed
kernel replay, the permitted-axiom audit, and task lint.

### Completing the four squared runs

For the forward case, write `e = (a+c)-(b+d)`. At minus one, the
second derivative of the standard seed trace plus two is
`32*b*c*(a-d)*(4*(a-d)+3-2*e)` under the two moment equations.
`Proofs/FourStrandSquaredRunDerivatives.lean` computes the
second derivative using product-rule jets. The calculation scales
the second derivative by three to keep the entries of every signed
power integral. The unit trace has second derivative minus two.
The product can vanish only when `a = d`, since `b` and `c` are
nonzero and the last factor is odd.

The earlier alternating-run obstruction covers the case where every
exponent in square units has absolute value at least two. In the
remaining cases, the moment equations then give `b+c+d = 0`, and
Lean derives the four tuples `(a,b,c,d)` in the table.

| Exponents in square units | Standard trace at `t = 2` |
| --- | ---: |
| `(-2,1,1,-2)` | `-497149/256` |
| `(2,-1,-1,2)` | `-497149/256` |
| `(3,-2,-1,3)` | `-684371209/4096` |
| `(-3,1,2,-3)` | `-684371209/4096` |

`Proofs/FourStrandSquaredFourRuns.lean` checks each trace inequality
against the required value `-4`. The evaluation uses the existing
Burau crossing action on explicit triples of rational numbers at
one parameter. It evaluates only the four listed candidates. Both
four-run orders and their mirrors are thereby excluded.

Together with the fixed-sign theorem for one or two alternating
runs and the ordered-pair obstruction for three, this gives Jones
detection for normalized fifth powers whose squared-generator
factor consists of one through four alternating nonempty runs.
The detection theorem also covers the mirrored reference.

The changed modules passed Lean 4.36.0 kernel replay, the permitted-axiom
audit, task lint, and whitespace checks.

### Five squared runs

For five runs in `X,Y,X,Y,X` order write `a,b,c,d,e` for the
signed exponents in square units, and put `z = a+c+e-b-d`. Unit
Jones still requires `a*(b+d)+c*d = 0` and `z` equal to zero or
one. Under these equations the standard trace's second derivative
at minus one, plus two, is

```
32*b*c*(d-a)*(4*(b+2*d-c-2*a)-3+6*z).
```

The last factor is odd, so unit Jones forces `d = a`. Substitution
in the moment equations gives `c = -(a+b)` and `e = a+2*b+z`.
Under these substitutions the third derivative at minus one is

```
192*a^2*b*(a+b)*(5+14*(1-2*z)*(a+2*b)-32*a^2-72*a*b-72*b^2).
```

The last factor is odd and `a`, `b`, and `a+b` are nonzero. The
third derivative of the required trace `-t^2` is zero, excluding
all such five-run factors. Lean verifies both polynomial identities
using the matrix entries of the first three derivatives, scaled
by three and thirty-six for the second and third derivatives.

For `Y,X,Y,X,Y`, cycling the initial `Y` run through the reference
appends an `X` run with the opposite exponent. It gives the first
order with unit Jones preserved. The resulting detection theorem in
`Proofs/FourStrandSquaredFiveRuns.lean` covers one to five alternating
nonempty runs, including their mirrors. The four changed proof
modules passed Lean 4.36.0 kernel replay, the permitted-axiom audit,
task lint, and whitespace checks.

### Six squared runs beginning with the second generator

The cyclic reduction also applies to every squared-generator factor
with a second-generator prefix and a first-generator suffix. After
cycling, the inverse of the prefix combines with the suffix into one
signed power of the squared first generator. The power may be zero.

For `Y,X,Y,X,Y,X`, this reduces the factor to `X,Y,X,Y,X`. The
five-run derivative obstruction needs only the first three exponents
to be nonzero, so it excludes this case even when the new suffix
vanishes. Lean checks the signed statement and its mirror. The changed
modules passed kernel replay, the permitted-axiom audit, task lint,
and whitespace checks.

### Derivative constraints for the forward six-run order

For `X,Y,X,Y,X,Y`, write the exponents in square units as
`a,b,c,d,e,f`, with `P = a+c+e` and `Q = b+d+f`. The ordered-pair
condition gives `a*b+(a+c)*d+P*f = 0`, and `P-Q` is zero or one.
Comparing the fourth standard trace derivative at one with the second
at minus one, under those conditions, gives the additional equation

```
a^2*b*Q = (a+c)*e*d*f.
```

The second derivative at minus one also yields the quartic equation
`forwardSixSecondCore a b c d P (P-Q) = 0`. If `P = 0`, these
conditions force `(a,b,c,d,e,f) = (-f,-1,1+f,-f,-1,f)`, with
`f` different from zero and minus one. If `Q = 0`, they force
`(a,b,c,d,e,f) = (a,1,-a,a-1,1,-a)`, with `a` different from
zero and one. The third derivative at minus one is respectively
`6912*f^2*(2*f-1)*(f+1)` and `6912*a^2*(2*a+1)*(a-1)`.
Both are nonzero, so a unit-Jones seed in the forward six-run
order must have nonzero totals for both generators. Lean checks the
same restriction for the mirrored seed.

The trace identities and the two contradictions are in
`Proofs/FourStrandSquaredRunDerivatives.lean` and
`Proofs/FourStrandSquaredSixRuns.lean`. The proof uses fixed 3-by-3
Burau matrix products and symbolic ring normalization. The changed
modules passed targeted kernel replay, the permitted-axiom audit,
task lint, and whitespace checks.

### Trace duality and the leading coefficient with short runs

For the positive reference, reversing the kernel word, exchanging `X`
and `Y`, and inverting every letter preserves the standard trace. The
proof in `Proofs/FourStrandFoldKernelTraceDuality.lean` uses a symmetric
matrix intertwining the transposed Burau generators with the inverses of
the other generators. It intertwines the transposed reference with the
reference itself. The matrix has a scaled inverse at each positive
rational parameter, and those parameters separate Laurent coefficients.
Unit Jones for the normalized fifth power is therefore preserved.

For forward alternating factors with at least two copies per run, the
entrywise degree bounds still hold when several rows share the highest
degree. `Proofs/FourStrandSquaredRunLeadingTrace.lean` computes the
coefficient at the corresponding trace bound by multiplying the full
boundary coefficient matrices. A nonzero result rules out unit Jones.
The computation only distinguishes one square from two or more squares
in each nonempty run. In particular, the forward order with signed
square exponents `(2,-3,1,1,-2,3)` has boundary coefficient `-1`, and the
same coefficient holds for its sign pattern with arbitrary magnitudes
of at least two in the first, second, fifth, and sixth runs.

For six forward squared runs, `Proofs/FourStrandSquaredSixRuns.lean`
uses the duality and the nonzero-total restriction to reduce unit Jones
to the sector where both generator totals are positive. Candidates in
that sector have vanishing computed boundary coefficient. The
coefficient test gives a finite filter on the sign and short-run pattern.
The patterns that survive the filter still require further constraints.

### Coefficients below the upper degree bound

`Proofs/IntegerLaurentCoefficientBand.lean` proves the convolution rule
for coefficients indexed by their distance below an upper degree
bound. For forward alternating squared runs, the same bridge bounds
apply throughout the upper band. A coefficient at offset `k` needs
at most `(k+4)/2` squares from each run. The executable evaluator stores
each bridge and the intermediate matrix bands so later coefficients
reuse those products.

The first-generator bridges each contribute at least one degree.
Together with the closing bridge this gives a gap of at least five
above the target degree for forward six-run factors. Lean proves that
unit Jones forces all five corresponding coefficients to vanish. The
five-entry computation can use run lengths capped at four squares,
with the signs retained. The offset-by-offset restriction also holds
for the mirrored reference.

For example, the coefficient at the bound vanishes for signed square
exponents `(3,-1,-2,1,1,1)`. The coefficient one degree below is `-2`.
The same two values hold for all `(a,-1,c,1,1,1)` with `a` at least two
and `c` at most minus two. Lean checked the finite certificate at
`(2,-1,-2,1,1,1)` and its extension by the capping theorem. The new
modules and the changed dependents passed kernel replay, the
permitted-axiom audit, and task lint.

### Coefficients above the lower degree bound

Inverting the Laurent variable turns the lower end of the trace into an
upper degree calculation. `Proofs/IntegerLaurentReciprocal.lean` verifies
that the substitution preserves products and negates coefficient indices.
The reciprocal bridges use a different division of the first and last
copies of each run. After clearing the same basis factor as for the
upper band, the target trace has lowest degree two in the original
variable. The gap below degree two is at least one plus the number of
second-generator runs. The first four lower coefficients consequently
vanish under unit Jones for the forward six-run order and its mirror.
The four-entry calculation needs at most three squares from each run.

The general capped certificate in
`Proofs/FourStrandSquaredRunLeadingTrace.lean` uses the degree bounds of
the capped run itself. Each bound can only increase as copies are added.
At either end, a nonzero capped coefficient beyond the target range
therefore excludes all longer runs with the same capped data. A band of
width `w` uses the same cap `(w+3)/2` in square units for both ends.

For `(3,1,-3,2,3,-1)`, a Lean calculation gives zero for the first five
upper coefficients and `[1,-6,12,-2]` for the first four lower ones. For
`(4,-1,-3,-1,4,4)`, both six-entry bands start with five zeros followed
by `-1`. The capped upper degree at offset five still exceeds the upper
degree of the target. The adaptive certificate excludes all
`(a,-1,-3,-1,e,f)` with `a,e,f` at least four.

Lean 4.36.0 checked the numerical certificates by kernel reduction.
The five changed proof modules and the four- and five-run dependents
passed kernel replay. The named theorems use only the permitted standard
axioms. Task lint and whitespace checks passed.

### Complete obstruction for six squared runs

For positive totals `P = a+c+e` and `Q = b+d+f`, the ordered-pair
condition turns the derivative comparison into the equivalent equation

```
f^2*e*P = a*b*c*(d+f).
```

Together the two comparisons fix the signs of `a+c` and `d+f`. The
three summands of the ordered-pair count must include a positive and a
negative term. These facts give a necessary test at each cap. A sum of
capped signed exponents can come from a positive sum only if it is
already positive or if a positive summand reaches the cap.

The finite certificate starts with lengths capped at two squares and
checks the first two upper coefficients. It expands survivors to cap
three and checks four coefficients at each end. At cap four it uses
both six-entry bands, with the strict degree inequalities checked for
each offset. It also removes seven patterns excluded by the area and
derivative equations for unbounded lengths. In two of the patterns,
eliminating one run via the area equation gives a positive combination
of the second-derivative and comparison equations. The remaining
patterns are excluded by signed product inequalities.

`Proofs/FourStrandSquaredSixRunCertificate.lean` verifies the four
starting groups by kernel reduction. A separate membership proof sends
any hypothetical unit-Jones seed with positive totals into one of those
empty groups. Trace duality covers the other sign sector. Together with
the cyclic reduction for the reverse order, this gives Jones detection
for normalized fifth powers whose squared-generator factor has one to
six nonempty alternating runs, including their mirrors.

The targeted Lean 4.36.0 builds, permitted-axiom audit, task lint, and
whitespace checks passed.

### Seven runs with the same endpoint generator

An alternating seven-run factor that starts with `Y` also ends with
`Y`. Cycling its first run through the reference moves the opposite
power to the end and gives the `X,Y,X,Y,X,Y,X` order. In that order,
trace duality followed by cycling sends the signed exponents
`(a,b,c,d,e,f,g)` to `(-f,-e,-d,-c,-b,-a,g)` and preserves unit Jones.
The area condition is unchanged by the final `X` run. The two totals
now differ by `a+c+e+g-(b+d+f)`, which must be zero or one.

The first-to-first closing matrix has a selected upper degree of two
when both endpoint powers are positive and four otherwise. The selected
reciprocal degrees for source and destination signs `++`, `+-`, `-+`,
and `--` are respectively `-2`, `-1`, `-3`, and `-1`. The entrywise
bound and both capped band computations reuse the existing ordinary
bridges, with the closing bridge selected from the actual last run.
Unit Jones forces the first three upper coefficients for positive
endpoints, five when an endpoint is negative, and the first four lower
coefficients in either case.

The lower coefficient at offset one excludes `(1,b,-c,d,e,-1,g)`
with `b,c,d,e,g` all at least two. The representative
`(1,3,-2,2,2,-1,3)` satisfies the two moment equations and has four
vanishing upper coefficients. Its first four lower coefficients are
`[0,-1,8,-25]`. Two squares per run suffice to certify the obstruction
uniformly at offset one.

The scaled second derivative at minus one also has an exact evaluator
on arbitrary signed square exponents. Lean proves the evaluator returns
`-6` under unit Jones for any order and number of runs.

The six-run certificate now applies its two-entry lower test before
increasing the cap from two to three squares. The optimized build and
standalone kernel replay took about 73 and 44 seconds, respectively.

The changed bridge, derivative, and band modules passed targeted kernel
replay, the permitted-axiom audit, task lint, and whitespace checks.

The seven-run sample `(-2,1,1,-2,1,2,2)` satisfies the two moment
conditions. Lean checks the scaled second derivative `-6`, four zero
lower coefficients, and upper coefficients `[0,0,0,-2]`. The fourth
upper coefficient excludes it. The prefix-dual transformation sends
this sample to `(-2,-1,2,-1,-1,2,2)`.

For seven runs with six initial magnitudes at most two, the difference
equation determines the last exponent once the first six and the
choice zero or one are fixed. An executable Lean scan found no surviving
patterns after the area and four-entry band tests. The candidate
certificate also solves the area equation for the fifth exponent when
the sixth is nonzero. Its full kernel check reached the time limit, so
that initial calculation supplied computational evidence.

### Seven runs with at most one long run

The new modular trace evaluates the standard Burau representation at
`u = 2` in `Fin 65537`. Since `2^32 = 1` there, the Laurent evaluation
depends on exponents modulo 32. The trace required by unit Jones is
`-u²`, which specializes to the residue 65533. The evaluator stores the
matrix after each run and uses the diagonal action of the two squared
kernel generators. Lean proves equality with the Burau specialization
for every list of squared runs.

When six exponents belong to `[-2,-1,1,2]`, the difference condition
fixes the remaining exponent. The area equation eliminates many
completions before the modular test. Prefix duality exchanges each of
the first three positions with one of the next three, leaving the last
position fixed. Thus Lean checks positions one, two, three, and seven.
The position-seven check also covers the case where every run is short.
All four finite checks reduce in the kernel. A coverage theorem and
the cyclic reduction handle arbitrary representatives, and mirroring
transfers the result to the other reference.

`Proofs/FourStrandSquaredSevenDetection.lean` proves Jones detection
through six nonempty alternating squared runs, and through seven when
at most one run contains more than two squares. This completes the
short-prefix case of the earlier scan as part of the larger result.

The finite certificate built and replayed independently in about 74
seconds each. The modular evaluator and the detection wrappers also
passed kernel replay. The permitted-axiom audit, task lint, and
whitespace checks passed.

### Seven runs with two long runs

For the first-to-first order, write the signed square exponents as
`(a,b,c,d,e,f,g)`. Unit Jones requires zero ordered area
`ab+(a+c)d+(a+c+e)f` and an alternating difference
`a-b+c-d+e-f+g` of zero or one. Fixing five short exponents and the
value of the difference expresses one longer exponent as `mx+t` in
the other, with `m` equal to `1` or `-1`. The remaining area equation
is affine or monic quadratic. Lean proves that integer division and
integer square root give a complete root list whenever the area
polynomial is nonzero.

When the area vanishes identically, fix signs `s,r` in `{−1,1}` for
the two long exponents. Clipping at magnitude three imposes
`s x ≥ 3` and `r(mx+t) ≥ 3`. If `s=rm`, the check uses all sixteen residues.
Otherwise these bounds reduce to the finite interval
`3 ≤ s x ≤ r t−3`. Lean checks coverage of the resulting residue
classes. Each sign pair needs one set of degree-band tests.

The first trace test uses `u=2` modulo 17, where the squared generators
have period four. A 64-entry prefix table and 256-entry suffix table
reduce each trace evaluation to nine scalar products. Lean checks the
table entries against the Burau matrices. This test rejects 2,822 of
the 3,389 finite candidates in the executable scan. The remaining
modular evaluation uses `u=2` modulo 65537, where the period in signed
square exponents is sixteen.

An executable Lean scan left three exceptional families of shape
`(1,n,c,d,n,-1,1)` with `(c,d)=(-1,1),(-1,2),(-2,1)`. Three times the
second derivative at minus one, plus six, is respectively `576 n²`,
`576 n(n+1)`, and `576 n(n-1)`. Lean proves these identities over the
integers. Each clashes with the required derivative once `|n|≥3`.
Prefix duality reduces the 21 choices of longer positions to 12 in the
first-to-first order. Cycling covers the second-to-second order.

All twelve slices now pass in the Lean kernel. The last eight slices
are grouped in four independently checked modules. Each slice fixes one
short exponent in turn to `−2`, `−1`, `1`, and `2`. Lean proves these
four batches cover the entire slice. The four modules built in 42 to
82 seconds apiece, and `sevenTwoLongCertificate_checked` assembles
all twelve slices.

`Proofs/FourStrandSquaredSevenTwoLongDetection.lean` excludes unit Jones
for seven nonempty alternating squared runs with at most two runs of
more than two squares. It covers both generator orders. Together with
the shorter-run result, it proves Jones detection through six runs and
through seven subject to that bound, for either reference sign. The
permitted-axiom audit, task lint, and whitespace check passed.

### Seven runs with three long runs

Eliminating the last long exponent using the alternating difference
leaves two free exponents `x,y`. For ordered positions, Lean proves
that the homogeneous area part is one of `0`, `x²`, `(x+y)²`, `xy`,
and `y(y−x)`. Two integral coordinate changes convert the area to
an affine or monic equation in one variable with the other variable
linear, or a split equation of the form `xy+Bx+Cy+D=0`. When the
homogeneous part vanishes, at least one linear coefficient is nonzero
because the four fixed exponents are nonzero.

The split equation factors as `(x+C)(y+B)=BC−D`. A nonzero right side
gives finitely many shifted divisor pairs. A zero right side gives two
lines. The other normal form yields a rational polynomial curve or
finitely many fixed first exponents and free second exponents. Lean
proves that the lists of curves cover all integer solutions.

For a curve with denominator `d>0`, every numerator is an integer
quadratic in the parameter `t`. A nonconstant numerator has stable
sign and saturated cap on each ray beyond `|linear|+|constant|+3d+1`.
Replacing `t` by a bounded representative in its class modulo `16d`
preserves the signed exponent residues modulo 16, integrality, and the
exponents capped at magnitude three. The original and representative
parameters are retained in `sevenSquaredThreeCurves_cover` so that
higher trace derivatives can be checked on the full residue class.

`sevenSquaredThreeCandidates_nonempty_of_unitJones` proves that a
first-to-first unit-Jones seed with exactly the specified three longer
runs has a representative in the finite list passing both modular
trace tests and the capped degree-band tests. The proof enumerates the
four fixed exponents and both alternating differences. The files are
`Proofs/FourStrandQuadraticExponentResidues.lean`,
`Proofs/FourStrandExponentConic.lean`, and
`Proofs/FourStrandSquaredSevenThreeLongArea.lean`.

A scratch executable scan left no shifted divisor pairs and 215
representative records from the curve branches after the modular and
degree-band tests. These records occurred in six position triples.
An exploratory second-derivative interpolation and integer-root scan
found no surviving root in those parameter classes. The interpolation,
degree bound, and exhaustive derivative rejection still need kernel
proofs.

The derivative on a residue class now has an exact polynomial in Lean.
Taking `t = r+16dq`, an exponent numerator `at²+bt+c` divided by `d`
is represented by the coefficients `p(r)/d`, `16(2ar+b)`, and `256da`
in ascending degree order. The proof uses integer division by `d`
and the fact that the linear and quadratic changes have a factor `d`.

`Proofs/FourStrandSecondTraceTransfer.lean` computes the four entries
of the second-order part of the Burau jet over any coefficient type
with integer constants, addition, subtraction, and multiplication.
Lean proves that specialization commutes with the transfer. The bridge
in `Proofs/FourStrandSquaredRunDerivatives.lean` identifies the integer
specialization with the scaled second derivative used in the existing
unit-Jones obstruction.

`sevenSquaredDerivativePolynomial_root_of_unitJones` proves that a unit
Jones seed supplies an integer root on a curve and a parameter residue
class whose bounded representative passes the modular and capped-band
tests. This replaces the interpolation step of the exploratory scan.
`Proofs/IntegerPolynomialHorner.lean` proves that any nonzero integer
root divides the lowest nonzero coefficient. Rejecting the remaining
classes in Lean also requires checking the zero root and the case where
all coefficients vanish.

The four changed Lean modules passed targeted kernel checks. The axiom
audit of the transfer, derivative bridge, specialization, root theorem,
and divisor lemma used only the permitted axioms. The finite derivative
rejection for the three-long-run case remains open in Lean.

The integer root checker now uses a coefficient bound. For a nonzero
leading coefficient of absolute value `a` and largest lower coefficient
of absolute value `m`, every integer root has absolute value at most
`1 + m/a` with natural-number division. Lean proves the bound by
induction on Horner evaluation and proves that filtering this interval
gives the complete root list. An all-zero coefficient list returns
`none`. The strengthened seven-run root theorem also recovers the
original signed exponents at the root, so a finite check can evaluate
the long-run and clipped-degree conditions there.

A scratch executable pass over the six position triples from the
previous scan tested 121 residue classes, each represented by its
least nonnegative parameter residue modulo `16d`. The largest root
bound was four, and no root passed the long-run and degree-band tests.
This is numerical evidence. A kernel-checked enumeration of all
required residue classes remains to be done.

`Proofs/FourStrandSquaredSevenThreeLongCheck.lean` implements the finite
checker and proves its soundness. For denominator `d`, it first tests the
`4d` residue classes for integrality and the trace modulo seventeen, then
lifts each passing class to its four residues modulo `16d`. The proof
uses periodicity of the quadratic quotients for either modulus. The
modulo-65537 test uses reduced exponents. Each passing class is checked
at the integer roots of its exact derivative polynomial. At those roots
one can impose the long-run conditions and both degree-band tests on
the reconstructed exponents. A zero polynomial leaves its residue
class unresolved.

The checker groups templates by their value at a chosen short position.
Lean proves that the four short-exponent batches cover the slice.
`Proofs/FourStrandSquaredSevenThreeLongDetection.lean` lifts the checked
slices to either alternating generator order for exactly three longer
runs. Both modules and their axiom audit passed. A single template at
positions `(0,2,6)` reduced in the kernel. A complete 64-template batch
exceeded the local 38-second test limit, and the full certificate remains
unchecked.

Prefix duality acts on the long positions by `(0 5)(1 4)(2 3)` and fixes
position six. Lean checks coverage by nineteen ordered triples, and
`normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_three_long_representatives`
uses this reduced certificate for both generator orders.

The rank-one area solver now divides a linear equation by the gcd of
its two variable coefficients and checks that the constant is divisible.
For the remaining rank-one equations it takes the free exponent modulo
the absolute value of the other variable's linear coefficient. For each
integral residue, substitution gives an integral parameterization with
denominator one. Lean proves every integer area solution is covered.

The whole-curve derivative polynomial gives a second way to make the
finite check. A shared denominator is cleared by tracking its power per
intermediate polynomial. Lean proves specialization agrees with the
scaled trace derivative at every integral point. The checker uses plain
integer polynomial operations when the denominator is one. It tries
the residue checks if the direct polynomial vanishes identically or has
a root bound greater than 64. On four fixed templates at `(0,2,6)`,
measured kernel replay fell from 11.17 seconds to 8.76 seconds with the
integral curves and to 3.04 seconds with the direct polynomial. The
full nineteen-slice certificate still needs kernel verification.

`sevenThreeLongSlice026_negTwo` certifies the 64 templates with longer
runs at positions `(0,2,6)` and signed exponent `-2` at position one.
Lean proves coverage by prescribing the four values at position three
and checks all four 16-template subbatches in the kernel. The batched
module replay took about 76 seconds.

`normalized_fifthPower_not_unitJones_of_long026_negTwo` applies the
kernel-checked batch directly to first-to-first seven-run seeds with
longer runs at `(0,2,6)` and signed exponent `-2` at position one. The
checker soundness theorem now accepts an individual short-exponent
template, which also lets a verified batch establish a Jones obstruction
before the other batches in its slice are certified.

The executable Lean check returned `true` for the whole `(0,2,6)`
slice. Its remaining kernel replay exceeded the configured time limit,
so the larger slice remains unchecked.

The integral derivative evaluator now multiplies consecutive constant
runs over the integers and lifts each resulting block into the polynomial
calculation. Lean proves associativity of the integer jet matrices and
that specializing the grouped transfer gives the original derivative at
every integer parameter. The original checker remains available for
previously certified batches.

The constant-block checker certified all 64 templates at `(0,2,6)`
with signed exponent `1` at position one. The subbatch that also fixes
exponent `1` at position three took 19.33 seconds in the kernel, after the
original evaluator exceeded a 29-second limit on the same subbatch. The
other three subbatches took 73.49 seconds together. The theorem
`normalized_fifthPower_not_unitJones_of_long026_one` applies the complete
batch to the first-to-first seed. The new soundness lemmas and the complete
batch passed the permitted-axiom audit.

The remaining exponent `-1` and `2` batches at `(0,2,6)` also passed
kernel replay with the constant-block checker. They took 78.48 and
73.75 seconds respectively. All 256 short-exponent templates in this
representative slice are now certified.

`Proofs/FourStrandSquaredSevenThreeLongSlice026Complete.lean` combines the
four batches into `normalized_fifthPower_not_unitJones_of_long026`.
Prefix duality gives the first-to-first slice `(3,5,6)`. In the
second-to-second order, cycling gives the slices `(0,1,3)` and `(0,4,6)`.
Lean proves the position correspondences and the Jones exclusions.
The named results passed the permitted-axiom audit.

The packed modulo-seventeen trace evaluator contracts the two tabulated
rows directly. Lean proves that its result equals the original trace.
The constant-block checker can now reject a curve when every integral
residue fails the trace modulo seventeen or all of its lifts fail modulo
65537. Lean proves that this early test preserves the checker's Boolean
result, so existing certificates still apply.

All four 64-template batches at `(0,2,4)` passed kernel replay with the
trace prefilter. The batches at signed exponent `-2`, `-1`, `1`, and `2`
took about 54, 89, 86, and 78 seconds respectively.
`Proofs/FourStrandSquaredSevenThreeLongSlice024Complete.lean` combines the
256 templates and proves the Jones exclusion for first-to-first longer
runs at `(0,2,4)` and, by prefix duality, `(1,3,5)`. This brings the
number of checked representative triples to two out of nineteen.

`Proofs/FourStrandSquaredRunLeadingTrace.lean` proves that an odd
alternating squared factor with at least two squares in every run is
excluded by the leading trace coefficient. The terminal run may contain
just one square when the preceding first-to-second prefix has at least
two squares in every run. Consequently, a first-to-first seven-run
candidate must have at least one one-square run in its first six runs.
Separately, `Proofs/FourStrandSquaredRunDerivatives.lean` proves that the
scaled third trace derivative vanishes for any finite signed squared run
list whose normalized fifth power has unit Jones. These results are
Lean-verified and do not settle the unrestricted challenge.

Cycling one run in the second-to-second order shifts the magnitudes of
all seven exponents by one position. The moved run is dualized. Lean
uses this correspondence to carry `(1,3,5)` and `(2,4,6)` in that order
to the previously checked first-to-first slices `(0,2,4)` and `(1,3,5)`.
The earlier cycle proof for the `(0,2,6)` representative uses the same
lemmas. The three affected modules passed kernel replay and the
permitted-axiom audit.

Lean proves that the trace at `u=4` modulo 257 must be `241` for a
unit-Jones normalized fifth power. This trace depends on each squared
run exponent modulo four, as does the trace at `u=2` modulo seventeen.
The residue checker inserts the alternating difference after choosing
the two free residues. It tests the area equation and both period-four
traces, and can lift passing pairs to modulo sixteen for the trace
modulo 65537. Lean checks the stored power tables and proves that the
modulo-65537 table transfer equals the original transfer.

The larger enumeration exceeded the local test limit. For positions
`(0,1,6)` and `(0,5,6)`, the two period-four traces and the area modulo
four suffice. Reducing the four short exponents modulo four gives 81
templates per slice. Lean proves these cover all 256 signed templates.
The two reduced certificates compiled in about 17 seconds each and
passed the permitted-axiom audit.

The resulting first-to-first exclusions apply whenever the four other
runs are nonempty with at most two squares each. There is no lower
bound on the three selected lengths beyond nonemptiness. Four of the
nineteen representative triples are now certified.

The grouped checker fixes the alternating difference first. It checks
the area and two period-four traces once per short residue template and
constructs the curves only for signed lifts of passing templates. The
derivative root theorem now retains the seed's actual difference. Lean
proves soundness for each difference and coverage by three batches at a
chosen short position.

The second-derivative identity for seven first-to-first runs now has an
explicit quartic. It writes the scaled derivative plus six as 96 times
the quartic plus multiples of the area and of `z(1-z)`. Both extra terms
vanish under unit Jones. For integral area curves, the checker now
substitutes the quartic directly. The original matrix transfer remains
available for the other curves and when the direct root check is
inconclusive.

All signed templates at `(0,1,5)` are now excluded. The zero-difference
kernel build took about 51 seconds with the quartic and about 87 seconds
in the preceding grouped build. The one-difference build took about 74
seconds with the quartic, after the preceding build reached its local
125-second limit. The two difference certificates prove the positional exclusion.

`Proofs/FourStrandSquaredSevenThreeLongCertified.lean` combines the five
checked triples using their common mathematical conclusion. It proves
that checking the fourteen remaining representatives suffices for the
exactly-three-long-runs case in either generator order. The affected
modules passed the pinned Lean build, kernel replay, and permitted-axiom
audit. Task lint and whitespace checks passed.

The area solver is now proved to emit only denominator-one curves. A
constant pair makes all seven exponent numerators independent of the
curve parameter. The grouped checker can test the actual exponent tuple
once, using the long-run conditions, the scalar quartic, and the same
trace and degree-band tests. The checker retains the previous method for
nonconstant curves and the previous certificate entry points.

This completes the representative slices `(0,1,2)`, `(0,1,4)`, `(0,3,4)`,
`(0,3,6)`, `(1,2,3)`, and `(2,3,6)`. At `(0,1,2)` both differences
compiled in about ten seconds each. Across the six slices, the twelve
difference certificates compiled in about nine to nineteen seconds each.
The combined table now has eleven certified representatives and eight
remaining. Lean verified all twelve certificate builds and the
permitted-axiom audit. Task lint and whitespace checks passed.

Some affine area curves have an identically zero derivative quartic.
For example, at difference zero and longer positions `(1,2,6)`, the
template `[1,0,0,2,-1,-1,0]` has a curve with exponents
`b=t`, `c=-t-2`, and `g=2t+3` on which the quartic vanishes.
The bounded representative theorem retains the cap at three squares,
both modular traces, and the degree-band tests. Lean proves that the
bounded representative remains integral and long at the chosen
positions. The checker can therefore test the bounded representatives
on curves with an identically zero quartic.

Both differences are now certified at `(0,4,6)`, `(1,2,6)`,
`(1,3,6)`, and `(1,4,6)`. These bring the table to fifteen out
of nineteen representatives. The remaining triples are `(0,1,3)`,
`(0,2,3)`, `(0,2,5)`, and `(1,2,4)`. The new certificates and
the aggregate theorem passed kernel replay and the permitted-axiom
audit. Task lint and whitespace checks passed.

Both difference certificates at `(1,2,4)` also passed. Sixteen
representatives now have complete Lean exclusions. The remaining
triples are `(0,1,3)`, `(0,2,3)`, and `(0,2,5)`. Some individual
short-residue batches for the first two triples passed. Other batches
reached the local time limit and remain unchecked.

The integer polynomial checker now bounds roots using the magnitude of
the leading term and the sum of the magnitudes of all lower terms at a
positive radius. Lean proves that if the leading term dominates there,
it dominates at every larger radius. A nonzero integer root must also
divide the coefficient of lowest nonzero degree. The grouped checker
uses both facts on the reduced derivative polynomial before falling
back to the bounded degree-band and derivative checks.

The new checks certified both differences at `(0,1,3)` in about 34
and 30 seconds and at `(0,2,3)` in about 41 and 38 seconds. Both
slices passed kernel replay and the permitted-axiom audit.

At `(0,2,5)` both differences passed in about 29 and 31 seconds.
All nineteen representative exclusions are now Lean-verified. The
combined theorem excludes unit Jones for seven alternating squared
runs with exactly three longer runs in either generator order.
`Proofs/FourStrandSquaredSevenThreeLongComplete.lean` combines this
with the at-most-two-long and at-most-six-run results. For the
normalized fifth power or its mirror, unit Jones implies unknottedness
when its factor has at most seven nonempty alternating squared runs
and, at seven runs, at most three runs longer than two squares.
The new modules passed kernel replay and the permitted-axiom audit.

## Seven runs with six or seven longer runs

The packed band evaluation uses radix 32 and reduces modulo `32^4`.
Lean proves that the packed products compute the residue of the first
four trace coefficients. A nonzero residue proves that a coefficient in
the band is nonzero. A 96-entry table gives the packed bridge matrices
for doubled source lengths two, four, and six. Lean checks the table
against the original coefficient formulas.

The prefix obstruction gives a one-square run among the first six
positions of a first-to-first candidate. If at least six runs have more
than two squares, every other run has more than two squares. Capping at
three leaves 128 signed shapes per position of the one-square run.
Both sign batches at each of the six positions passed the Lean kernel
in about 17 to 20 seconds per position. Cycling transports the
exclusion to the second-to-second order. Together with the previous
nineteen certificates, Lean proves that a unit-Jones normalized fifth
power with seven nonempty alternating squared runs must have exactly
four or five runs longer than two squares.

Targeted kernel replay, the permitted-axiom audit, task lint and
whitespace checks passed. An executable Lean probe for the separate
case with exactly one one-square run and four or five longer runs
found 64 shapes surviving the packed bands. Each had terminal signed
exponent `+2`. Each also had a residue tuple passing the area, second
derivative and modular trace tests modulo sixteen. These counts are
computational evidence only.

## Area elimination and coefficient signs for seven runs

The ordered-pair area equation eliminates the sum of the first three
first-generator exponents from the second-derivative quartic. If `A`
is the prefix area, `x` that exponent sum, `f` the sixth exponent, and
`z` the alternating difference, Lean proves that the difference between
the eliminant and `f²` times the quartic is
`(A+xf)(4(A-xf)-(3-6z)f)A`. No division is needed. With `z` fixed, the
eliminant depends only on signed exponents in positions 0, 1, 2, 3 and
5.

The sign checker writes each exponent of magnitude at least three as
its signed cap plus a signed nonnegative variable. Lean proves that a
positive constant term with nonnegative coefficients rules out a
zero. The same test applies to the negated polynomial. The certificate
contains 198 distinct capped inputs including their alternating
differences. Every input passed kernel replay in six batches, each
taking about two to thirteen seconds. The combined theorem excludes
these inputs for unit-Jones first-to-first seven-run seeds.

In an executable survey, 787 cap-three profiles with four or five
longer runs and a one-square run in the first six positions survived
the four packed coefficients. The sign checker rejected 206 of
the 1,574 profile and difference pairs. The 198 distinct entries
cover those rejections because the eliminant ignores the fifth and
seventh exponents. The survey count is computational evidence.
In a separate executable probe with exactly one one-square run,
64 cap-three profiles survived the four coefficients. Their 1,280
cap-four refinements all failed the six-coefficient test. The next
section gives the kernel certificate for this probe.

The 198-entry table, its duplicate check, the sign checker, and the
elimination identity passed the pinned Lean checks. Kernel replay,
the permitted-axiom audit, task lint and whitespace checks passed.

## Seven runs with one single-square run

Lean now proves that a seven-run alternating squared factor of a
unit-Jones normalized fifth power has at least two single-square runs
in either generator order. The earlier longer-run count still requires
four or five runs of at least three squares. In the five-longer-run
case, the other two runs must both be single-square runs.

The certificate starts with the 768 capped signed profiles with one
single-square run in the first six positions. The two-coefficient
test leaves 40 cap-two profiles. Their 840 cap-three refinements leave
64 profiles after the four-coefficient test and the longer-run count.
The six-coefficient test rejects all 1,280 cap-four refinements of
those 64 profiles. Lean proves that each cap retains the coefficient
band needed at that stage and that the refinements cover every
profile that can have unit Jones.

The packed convolution proof now works at any width and uses
reduction modulo `32^width`. The two- and four-coefficient lookups
reduce a common table of 128 six-coefficient bridge matrices.
Lean checks the table entries against the coefficient formulas and
proves that the sparse row products agree with dense multiplication.
All six position batches compiled with kernel decisions. Targeted
kernel replay, the permitted-axiom audit, task lint and whitespace
checks passed.

## The positions of the single squares with five longer runs

In first-to-first order with five longer runs, Lean proves that both
single-square runs are in the first six positions and there is at least
one longer run between them. The terminal run therefore has at least
three squares. Its exponent can be eliminated by the alternating
difference equation without changing the ordered-pair area equation.

The position checker enumerates the 128 sign assignments at each
pair. It tests the two-coefficient band with lengths capped at two.
For any survivor, the position pair determines the lengths at cap
three, where the checker tests the four-coefficient band. Six batches
checked in about 21 to 30 seconds each. Prefix duality supplies the
other five exclusions. Lean checks that the ten surviving position
pairs reduce under prefix reflection to the six zero-based pairs
`(0,2)`, `(0,3)`, `(0,4)`, `(0,5)`, `(1,3)`, and `(1,4)`.

The position theorem, representative check, and targeted kernel
replay passed with the pinned toolchain. The axiom audit found only
the three permitted axioms. The earlier position-zero single-square
certificate recompiled with the shared checker, and task lint and
whitespace checks passed.

## Excluding the two ends of the six-run prefix

Lean excludes the position pair `(0,5)` when five runs are longer
than two squares. Exactly sixteen capped sign profiles survive the
two packed bands and all have the same sign at the two single squares.
Write that sign as `s` and multiply the other signed exponents by `s`.
The ordered-pair area equation becomes `B+(1+C)*D+X=0`, where `X` is
the signed sum of the three first-generator exponents in the prefix
after scaling. The second-derivative equation is unchanged by
simultaneously negating all exponents and sending the alternating
difference `z` to `1-z`.

Substituting for `B` or for `X` in the quartic exposes a common factor
`C*D`. The two indicated runs are nonempty, so their product is
nonzero. For each of the sixteen capped profiles and each of the two
differences, at least one of the resulting factored polynomials has a
strict sign on the corresponding exponent rays. The Lean kernel
checked the profile list and every sign decision. Factoring reduced
the sign certificate to under ten seconds in the pinned toolchain.

The remaining representative pairs are `(0,2)`, `(0,3)`, `(0,4)`,
`(1,3)`, and `(1,4)`. Targeted kernel replay, the permitted-axiom
audit, task lint and whitespace checks passed.

## The first and third single-square positions

Lean excludes `(0,2)` and its prefix reflection `(3,5)` when five runs
are longer than two squares. The packed bands force the two single
squares to have the same sign. Multiplying the prefix exponents by
that sign and complementing the alternating difference when the sign
is negative brings the two single-square exponents to one.

Write `E`, `F`, and `D` for the normalized fifth, sixth, and fourth
signed exponents. The area equation eliminates the second exponent.
With `H = (E+2)*F`, the second derivative has the form
`A*D*(D+H-1)+C`, where `A = 12*E*F+30-12*z` and `C` is a factored
polynomial in `E`, `F`, and `z`. Coefficient-sign certificates give
`A*(4*C-A*(H-1)^2) > 0` outside `3 ≤ E < 16` and `-16 < F ≤ -3`.
Completing the square then rules out a root outside that rectangle.

For each of the 338 choices of `E`, `F`, and `z` in the rectangle,
the finite checker uses divisibility and the exact integer square
root to cover the possible values of `D`. Every recovered word,
for either original single-square sign, fails the trace modulo 65537.
The kernel checked the packed bands, the discriminant certificates,
and the finite trace check. Targeted kernel replay, the permitted-axiom
audit, task lint and whitespace checks passed. The representative
pairs that remain are `(0,3)`, `(0,4)`, `(1,3)`, and `(1,4)`.

## The second and fourth single-square positions

Lean excludes `(1,3)` and its prefix reflection `(2,4)`. The packed
bands again force equal signs on the two single-square exponents.
Normalize their common sign to one. If `X` is the sum of the first
three first-generator exponents, replace the quadratic parameters by
`E = -X-2`, `F` equal to the negative of the normalized sixth
exponent, and the complementary alternating difference. The area and
second-derivative equations then give the same quadratic, with the
normalized first exponent as its variable.

The discriminant proof covers `|E| ≥ 3`. The special rows `E=-2`,
`E=-1`, and `E=0` force one of the longer runs to have fewer than
three squares. For `E=1` and `E=2`, write `K = 5-2*z`. The root
equation implies that `2*E*F+K` divides the nonzero integer
`(E+2)*(E+1)*K*(K+2*E)*(K+4*E)`. Enumerating divisor pairs covers all
possible sixth exponents in these two rows. The kernel checked both
finite sets with the exact quadratic root calculation and the trace
modulo 65537.

The five-longer-run case now has three position representatives
`(0,3)`, `(0,4)`, and `(1,4)`. Targeted kernel replay, the
permitted-axiom audit, task lint and whitespace checks passed.

## Opposite single squares in the first and fourth positions

Lean excludes opposite signs at the two single-square positions for
the representative `(0,3)`. Normalize the first signed exponent to
one and the fourth to minus one. The area equation eliminates the
second exponent and gives the same quadratic as before, now with the
negative of the normalized third exponent as its variable.

When the normalized first-generator sum is zero or one, the explicit
quadratic roots force a zero second or third exponent. When the sum
is two, the roots force opposite signs at those exponents, contrary
to the packed-band certificate. The discriminant rectangle and the
two exceptional divisor rows cover the remaining quadratic roots.
The trace modulo 65537 rejects every recovered word for either
original sign. Thus any surviving candidate at `(0,3)` must have equal
signed exponents in its first and fourth positions. Prefix duality
gives the same restriction at the reflected pair `(2,5)`.

The packed-band decision, shared root coverage, and modular trace
checks passed in Lean. Targeted kernel replay, the permitted-axiom
audit, task lint and whitespace checks passed. The equal-sign case
of `(0,3)` and the other two position representatives remain open.

## Equal single squares in the first and fourth positions

For `(0,3)`, normalize the common sign of the first and fourth
signed exponents to one. Write `X` for the normalized first-generator
sum, `E = X-2`, and `C` and `F` for the normalized third and sixth
exponents. The area equation eliminates the second exponent. The
second derivative then factors as `X*F*(12*C^2+L*C+T)`, with
`L = 12*E*F+18-12*z` and
`T = (F-1)*(E+1)*(4*E*F+4*E+15-6*z)`.

Eight coefficient-sign certificates rule out real quadratic roots
outside 14 finite pairs `(E,F)` and the five rows `E=-4,-3,-2,-1,0`.
For each finite pair and both values of `z`, the exact integer root
enumerator gives every possible `C`. The trace modulo 65537 rejects
the recovered words for both common signs. At `E=-4`, the signs from
the packed bands contradict the quadratic equation. At `E=-3` and
`E=-1`, factoring forces either a vanishing longer run or a parity
contradiction. Thus a surviving word has normalized first-generator
sum `X=0` or `X=2`.

Lean checked the packed sign certificate, the discriminant bounds,
the integer-root coverage, the modular trace tests, and the final
reduction. Targeted kernel replay, the permitted-axiom audit, task
lint, and whitespace checks passed.

## The zero-sum quadratic

Write `B` and `F` for the normalized second and sixth exponents and
`z` for the normalized alternating difference. For first-generator
sum zero, the normalized third exponent is `-1-B`. Lean proves that
the scaled third trace derivative is `6912*B*(B+1)` times the quadratic
`-72*B^2+4*M*B-P`, where `M = 8*F^2-(30-4*z)*F-11-14*z` and
`P = (F+1)*((26+12*z)*F+13+28*z)`.

Lean proves the quadratic has no roots with `|B|`, `|-1-B|`, and
`|F|` all at least three. A root would make `M^2-18*P` a square.
For `|F| ≥ 1000`, positive-coefficient certificates place that value
strictly between consecutive squares starting at `M-30` or `M-43`,
according to `z`. For `3 ≤ |F| < 1000`, the exact integer-root
enumerator rejects all roots that meet the longer-run bounds.

The stored transfer agrees with the nested-jet Burau derivative. To
check the factorization, Lean computes coefficient lengths of eight
and six in `B` and `F`. It checks the identity at the corresponding
grid of consecutive integers for both common signs and both values
of `z`. The consecutive-root theorem extends the equality to every
integer pair. This avoids kernel reduction of the full symbolic
matrix product.

A unit-Jones candidate has zero third trace derivative. In the zero
row, `B` and `B+1` are both nonzero by the longer-run bounds, so this
would give a root of the excluded quadratic. The first-fourth
representative `(0,3)` therefore has normalized first-generator sum
two. Targeted elaboration, kernel replay, the permitted-axiom audit,
task lint, and whitespace checks passed.

## The sum-two row

In this row, write `C` and `F` for the normalized third and sixth
exponents, and let `D=5-2*z`. The second derivative equation is
`4*C^2+(6-4*z)*C+D*(F-1)=0`. The packed bands force the normalized
second and third exponents to have opposite signs. Combining this
sign condition with the area and second derivative equations gives
`C ≤ -3`.

Integrality of `F` forces `C` to have residue zero or one modulo `D`.
Write `C = r-D*u` with `u ≥ 0`, taking the largest `r ≤ -3` in each
residue class. The four choices `(z,r)` are `(0,-5)`, `(0,-4)`,
`(1,-3)`, and `(1,-5)`. The sixth exponent is a quadratic polynomial
in `u` on each curve.

Lean proves that minus the scaled third derivative times `D^4` is
a polynomial with positive coefficients in `-3-C`. It certifies the
identity using the stored coefficient length fifteen and fifteen exact
evaluations for each curve and each common sign. The consecutive-root
theorem extends the identity to all integer `u`. The strict sign then
contradicts the vanishing third derivative required by unit Jones.

This excludes `(0,3)` and its prefix reflection `(2,5)`. The
representatives `(0,4)` and `(1,4)` remain. Targeted elaboration,
kernel replay, the permitted-axiom audit, task lint, and whitespace
checks passed.

## First-fifth and second-fifth single squares

Let `s` be the exponent of the initial single square, either the first or
second run. Normalize the other exponents by multiplying them by `s`. Write
`P` for the normalized first-generator sum before the fifth run, `D` for the
fourth exponent, `T` for the sum of the fourth and sixth exponents, and `E`
for the normalized fifth exponent. The area equation determines the longer
initial exponent as `E*D-(P+E)*T`. Lean verifies the normalized second trace
core and recovers the original signed exponents using the alternating
difference. Exchanging the position of the initial single square identifies
the two second cores under `(P,D,T,E,Z) ↦ (-P,-D,-T,-E,1-Z)`.

The packed bands force opposite signs in the fourth and sixth runs, and the
fifth sign equals the product of the first, second, and fourth signs. At
`(0,4)` the second and last signs agree. At `(1,4)` the first and third signs
are opposite.

Lean excludes `T=0` in both cases. The second derivative excludes one sign
choice at `(0,4)` and both choices at `(1,4)`. For the remaining sign at
`(0,4)`, the second derivative gives `P=-D`. The third derivative is then
`6912*D^2` times a cubic in `D`. Its constant term divides any integer root,
so the kernel check on the resulting small range excludes all allowable
roots.

At `(0,4)` with `E=-1`, the second derivative factors as `(P-1)*(T-1)`
times a quadratic in `D`. Coefficient-sign certificates for its discriminant
and a finite root check leave `T=-1,1,3`. The terminal sign excludes `T=3`.
The row `T=-1` forces `D≤-3` and satisfies
`(5-2*Z)*P=2*(D+1)*(2*D+5-2*Z)`. Residues of `D` modulo `5-2*Z` give four
integral curves. Lean verifies a positive third derivative on each curve
for both original signs. Thus opposite single squares at `(0,4)` force
`T=1`.

The eight new modules passed targeted elaboration, kernel replay, the
permitted-axiom audit, task lint and whitespace checks. The sum-one row
with `E=-1`, the nonzero-sum rows with `E=1` at `(0,4)`, and the nonzero-sum
rows at `(1,4)` remain open.

## Exact Laurent coefficients at the first-fifth positions

The cleared trace is a sparse Laurent polynomial whose exponents are affine
in two integer parameters. Lean proves that specializing this polynomial
recovers the exact Burau trace times the common basis factor for each run.
A coefficient whose exponent has larger intercept and weakly larger slopes
than every competing exponent stays nonzero throughout a nonnegative
parameter region, including its boundary.

For opposite first-fifth single squares, the sum-one row has a selected
coefficient of minus one above degree 16 in every sign region. For equal
single squares, coefficient-sign certificates for the second derivative
leave only normalized sum minus one or minus two. The latter requires
`Z=0` and first-generator prefix including the fifth run at least five.
The exact trace certificates find a coefficient outside the prescribed
range in each remaining region. One region uses the reciprocal trace.

Lean therefore excludes the first-fifth positions `(0,4)` and their
prefix reflection `(1,5)`. The second and fifth positions `(1,4)` are the
sole position pair left with exactly five longer runs. For that pair, if
the normalized prefix sum `P` lies outside `[-3,1]`, the normalized sum `T`
of the fourth and sixth exponents is restricted as follows.

- When the normalized fifth exponent is `1`, `T` is `-1`, `1`, or `-3`.
- When the normalized fifth exponent is `-1`, `T` is `1` or `2`. The sum
  `2` also requires `Z=1` and `P ≤ -4`.

The position theorem and the prefix-or-sum theorem elaborate with the
pinned toolchain and use only the permitted axioms. Targeted kernel replay,
task lint, and whitespace checks passed. The unrestricted Jones
unknot-detection challenge remains open.

## Zero prefix at the second-fifth positions

For `X=P+E=0`, area elimination reduces the normalized exponents to
`[E*D,1,-E-E*D,D,E,T-D,1+T+shift]`, where `shift` is `Z` if the
second-run sign is positive and `Z-1` otherwise. The last run is long,
so `T≥2-shift` or `T≤-4-shift`. The fourth and sixth runs are long
with opposite signs. Their bounds and the last-run inequality cover
the candidates by four affine regions in two nonnegative parameters.

Lean checks that the cleared trace has coefficient `-1` in degree
strictly above `16` on all four regions for both signs of `E`, both
signs of the second run, and both values of `Z`. The required trace
has no coefficient in those degrees. The resulting theorem
`squared_first_seven_unitJones_fiveLong_prefix_nonzero` excludes zero
signed first-generator prefix through the fifth run whenever exactly
five of the seven squared runs are longer.

For the other prefixes, write `X=P+E`. The Lean theorem
`fiveLongSecondFifth_fourth_bounds` uses the long-run sign profiles to bound `D` below by the maximum of
`3, T+3, E*X*T+3, E*X*T+E*P+3` when `D>0`, and above by the minimum
of `-3, T-3, E*X*T-3, E*X*T+E*P-3` when `D<0`. One of `P` and `T`
is fixed in each of the cases from the prefix-or-sum theorem, giving
affine bounds in the other parameter. Exploratory Lean evaluation found
out-of-range coefficients when splitting that parameter into two tails
and a finite interval of fixed values. Coverage and coefficient
certificates for those other prefixes remain to be proved. A second
exploratory Lean calculation tested the second and third derivatives on
smaller collections of affine regions. One derivative already has
strict coefficient sign on most regions, leaving a smaller set for
Laurent coefficient certificates.

Both zero-prefix modules elaborate with the pinned Lean toolchain and
pass targeted kernel replay. The certificate and braid-level theorem use
only `propext`, `Classical.choice`, and `Quot.sound`. Task lint and
whitespace checks passed.

## Completion of the five-longer-run case

Prefix reflection acts on the normalized prefix and sum by
`(P,T) ↦ (E*T,E*P)` and keeps the normalized fifth exponent `E`.
Thus the prefix-or-sum theorem puts at least one of the two words
in the central prefix range. Applied to the reflection, the zero-prefix
and unbalanced-sum results also exclude `T=-1` and `P=0` in the
original word. When `E=-1`, reflection preserves the normalized
alternating difference and sends a positive fourth exponent to a
negative one. Lean uses this sign change to orient the two negative
prefixes requiring that restriction.

The fourth-exponent bounds cover the oriented candidates by affine
regions with two nonnegative parameters. Lean verifies a nonzero
second or third trace derivative in all but four regions. In those
four, the cleared trace has a nonzero coefficient at affine degree
`6*x+6*y+c`, with `c` one of `51,53,57`. This is above the upper
degree bound `16` of the unit-Jones target. All eight sign and
difference batches passed kernel evaluation.

The resulting exclusion holds in either generator order. Together with
the earlier count bounds, it shows that a unit-Jones normalized fifth
power in this seven-run squared family has exactly four runs of more
than two squares. Its three shorter runs are either three single
squares or two single squares and one double square.

The reflection, coverage, and final theorem modules passed targeted
kernel replay. The certificate and final theorems use only the
Comparator-permitted axioms. The four-longer-run case and the
unrestricted Jones unknot-detection challenge remain open.

## Short terminal runs with four longer runs

The paired packed-band checks use the original and prefix-reflected
words. Cap-three templates cover all actual signed exponents with the
chosen short positions. A cap-four refinement is needed only for a
template that passes both narrower bands and fails the desired sign
condition.

Lean excludes three choices of zero-based short positions.

- For `(0,5,6)`, the paired bands force signed exponents `1,-1,1`
  at those positions. The area and alternating difference give
  `c*d=z-2` for the third and fourth exponents. The left side has
  absolute value at least nine and the right side at most two.
- For `(1,4,6)`, the bands force single squares in positions one and
  four, with the long-run sign relations of the earlier second-fifth
  case. Since the terminal exponent is short, the alternating
  difference determines the normalized prefix in terms of the
  fourth-plus-sixth sum. The second derivative bounds that sum between
  minus eight and four. For each of the 201 retained parameter rows,
  a Horner polynomial for either the second or third derivative
  bounds the possible fourth exponents. Kernel evaluation excludes
  all integers inside those bounds.
- For `(1,3,6)`, the second and fourth exponents are equal single
  squares. Normalize them to one. The second derivative is quadratic
  in the first exponent after eliminating the first-generator sum
  and the third exponent. Lean proves strict positivity of the
  negative discriminant on both tails of the sixth exponent. Its five
  remaining values give bounded integer root checks, all of which
  exclude the required long runs.

All three braid-level exclusions passed targeted elaboration, kernel
replay, and the permitted-axiom audit. Task lint and whitespace checks
passed.

## Completion of the short-terminal exclusions

If a first-to-first candidate had a short terminal run, the exact
four-longer-run count would leave two short positions among the first
six. The nine pairs up to prefix reflection are now all excluded.
Six fail the paired packed bands after at most one refinement, and
the three remaining pairs fail the arithmetic checks above. Each
of the six paired-band batches passed kernel evaluation.

The resulting theorem requires the last run to have at least three
squares in first-to-first order. In second-to-second order, cycling
gives the same bound on the original first run. The two conclusions
elaborate with the pinned toolchain, pass kernel replay, and depend
only on the Comparator-permitted axioms. Task lint and whitespace
checks passed.

The exploratory width-six census leaves `(0,2,4)` and `(0,2,5)` as
nonterminal short-position representatives. Their completeness as a
list of representatives still needs kernel certificates. In
`(0,2,4)`, if the first run is a double square and the third and fifth
are single squares, the area equation forces the fourth exponent
to be even. In `(0,2,5)`, if the sixth run is a double square and the
first and third are single squares, it forces the second exponent to
be even. Both implications were checked in a Lean scratch file.
The signed-power normalization was ported to the integrated proper-power
baseline at `9c258f8`. The added theorem
`writhe_cases_of_unitJones_signedProperPower` combines the writhe bound
with the odd writhe of a four-strand knot closure. The port retains the
exponent-five and Markov-normalization statements at writhe `1` and
`-1`. Kernel replay passed for the thirteen changed Lean modules. The
axiom audit of the writhe, exponent, normalization, and trace-residue
statements used only the permitted axioms. Task lint and whitespace
checks also passed.

## Landed statements (Lean-verified)

These are the principal theorems from agent-braids's `research/four-strand-power-writhe` that landed on main. Each is Lean-verified. (Audit figures pending: my own build is queued behind the five-strand gate.)

Notation:
- `v` and `w` are words in `BraidWord 3`, which means four strands.
- `addSignedFullTwists m` appends `m` signed full twists.
- `squaredRunsSeed` is the seed made of squared kernel runs.
- "Unit Jones" means `jonesCoefficient = oneCoefficient`.

**Full twists of powers** (`Jones.TL₄`). Each statement is about a knot closure of `addSignedFullTwists m (wⁿ)` that has unit Jones:
- `dvd_signedFullTwistIndex_of_unitJones_power`: then `n ∣ 15((4m)² − 1)`.
- `unitJones_signedFullTwist_power_gcd_eq_one`: then `n` is coprime to `2m(2 − foldedTrace(wⁿ)(−1))`.
- `not_unitJones_of_signedFullTwist_power_of_trace_divisor`: if some `d > 1` divides both `n` and `foldedTrace(w)(−1) − 2`, the closure does not have unit Jones.
- `dvd_signedFullTwistIndex_of_unitJones_power_coprime`, `_reflected`, `signedFullTwist_seventhPower_residue` and `unitJones_signedFullTwist_trace_coefficient` are the coprime, reflected, seventh-power and coefficient forms of the same constraint.

**The seven-run squared family** (`Jones.TL₄.FoldKernelTransfer`). These concern the normalized fifth power `addSignedFullTwists (−2) (v⁵)` where `v` equals, as an Artin element, a seed of seven alternating squared runs:
- `normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_three_long`: no unit Jones when at most three runs have more than two squares.
- `SecondFifth.normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_exactly_five_long`: no unit Jones when exactly five runs are long.
- `SecondFifth.seven_alternating_squared_runs_longCount_eq_four_of_unitJones`: unit Jones forces exactly four long runs.
- `seven_alternating_squared_runs_end_long_of_unitJones`: unit Jones forces the terminal run to have at least three squares. That is the first run in second-to-second order and the last run otherwise. This completes the short-terminal exclusion.

**Determinant factorization** (`Jones.TL₄`, note `four-strand-determinant-factorization.md`):
- `unitJones_burauDeterminant_factorized`
- `unitJones_burauDeterminant_lt_normalization_of_large_writhe`
- `unitJones_burauDeterminant_eq_normalization_iff`

**Open and numerical:**
- The four-longer-run case of the seven-run family is not excluded. A unit-Jones word there would need exactly four long runs, with a long terminal run.
- The width-six census of short positions, giving `(0,2,4)` and `(0,2,5)`, is **numerical**.
- General Jones unknot detection remains open.
