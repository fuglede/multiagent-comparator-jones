# Four-braid detection by occurrences and powers

This guide concerns the four-strand part of [the challenge](../Challenge.lean).
Write \(a,b,c\) in order. A run is a consecutive block of one generator,
with the word read cyclically and powers combined where possible.
All the restrictions below apply to every conjugate word, with either
end chosen by a half turn of the punctured disk.

## What a counterexample would require

The [cube-root classification](four-strand-cube-classes.md)
applies to **every four-braid**, regardless of the run counts.
Modulo cubes of the generators it gives five conjugacy classes
after mirroring. The first derivative fixes signed sums of the
inserted cubes in each class.
The [two matrix derivatives](four-strand-cube-abelian.md)
recover all twelve coordinates of the abelianized kernel. With
that extra information, four of the five classes reduce to
one integer each up to conjugacy in the resulting quotient.
For these four classes the [lifting theorem](four-strand-cube-lifting.md)
shows that every admissible folded three-braid has knot lifts
agreeing with Jones one to any prescribed finite order at this root.
The [scalar folded class](four-strand-cube-scalar.md) has two more
tests on the four pairs. An equality of norms and a gcd of one
characterize which classes modulo the commutator subgroup of the
cube kernel can attain every finite precision.

The [fourth-power quotient](four-strand-fourth-group.md) is infinite.
The Jones value and Alexander determinant derivative leave
[two conjugacy classes per writhe](four-strand-fourth-classes.md)
in this quotient, again without any run bound.

At absolute writhe five the [fifth-root spectrum](four-strand-fifth-spectrum.md)
forces the folded matrix to equal \(-I\) at every primitive fifth
root of \(y=-t\). In particular the integral fold at \(t=-1\) is
\(-I\) modulo five and its trace is \(-2\) modulo 25.

* **Each generator occurs at least three times**, counting both signs.
  The [end-generator theorem](four-strand-two-crossings.md) allows
  arbitrary length between the two occurrences. It combines
  [exchange detection](four-strand-exchange-detection.md) for opposite
  signs with a separate reciprocal argument for equal signs.
* **The middle generator has at least three cyclic runs.**
  The [two-run proof](four-strand-middle-powers.md) handles
  \(a^p c^u b^m a^r c^v b^n\) for six arbitrary integer powers.
  The earlier [tangle-chain proof](jones-four-run-reduction.md)
  also covers this class. The trace approach gives explicit
  integer equations and a classification of the reductions.
* **The end exponents have gcd one.** More generally the
  [power quotient test](four-strand-power-quotient.md) applies when
  killing all \(d\)-th powers of conjugate generators puts the image
  into the form \(g c^n\) up to conjugacy. At writhe five this is
  impossible at orders four and five and at all orders at least seven.
* **At absolute writhe five each generator has at least four
  runs with exponents nonzero modulo five.** The
  [finite field proof](four-strand-fifth-classes.md) excludes
  even three runs, up to conjugacy modulo fifth powers.
  At least two runs must also survive modulo four by the
  [fourth-root derivative](four-strand-fourth-classes.md#a-single-end-run-modulo-fourth-powers).
  The [cube-root derivative](four-strand-cube-derivative.md)
  gives two tests modulo three and nine for any number of
  cube powers interspersed with just one other end run.
* **With just two end runs, neither can have more than five
  crossings.** This holds even with arbitrary three-braids
  between the runs. In particular a counterexample with an end run
  of length six or more must use at least three runs of that
  generator.
* **In two end runs the distribution of twists is rigid.** For
  \(g c^m h c^n\) with \(g,h\) arbitrary three-braids, fix
  \(g,h,m+n\). If two distinct unordered splits yield knots with unit
  Jones polynomial, [every split gives the unknot](four-strand-twist-splits.md).
  The [opposite-power argument](four-strand-opposite-powers.md)
  excludes counterexamples when \(mn<0,\ |m|,|n|\ge2\) and
  \(\max(|m|,|n|)\ge5\). The
  [same-sign argument](four-strand-consecutive-powers.md)
  rules out Jones one entirely when \(mn>0,\ |m|,|n|\ge2\)
  and \(\max(|m|,|n|)\ge6\). The
  [positive single-crossing argument](four-strand-one-long-power.md)
  together with the cube-root derivative proves detection for
  \(mn>0,\ |n|=1,\ |m|\ge6\). The
  [opposite single-crossing proof](four-strand-opposite-crossing.md)
  gives detection for \(mn<0,\ |n|=1,\ |m|\ge6\).

### Which two end powers remain?

Suppose \(|m|\ge|n|\ge2\), mirroring to positive writhe.
The [writhe bound](four-strand-unitary-obstruction.md), the power
quotient test at **both** orders, the cube-root derivative and the two large-power results
leave at most the following signed pairs. A row is a necessary
condition only.

| Writhe | Same sign \((m,n)\) | Opposite signs \((m,n)\) |
|---|---|---|
| 1 | \(\pm(3,2),\ \pm(4,3),\ \pm(5,4)\) | \(\pm(3,-2),\ \pm(4,-3)\) |
| 3 | \((-3,-2)\) | \((3,-2),(4,-3)\) |
| 5 | none | none |

In particular there are only **ten signed pairs** and 13 possible
combinations of pair and writhe, allowing arbitrary three-braids
on either side.
For example, at writhe three the signed residue must be one in
both directions. When \(k=|m|\ge6\)
only \((k,1-k)\) passes the two quotient tests, and the opposite-power
theorem gives the unknot in that case.

When \(|n|=1\), it remains to consider \(2\le |m|\le5\)
at absolute writhe one or three.
These notes also leave general
four-braids with many runs and the unrestricted strand problem open.

## Verification level

The detection and rigidity arguments here are **paper proofs**.
They use finite exact calculations where indicated. The following
results have Lean proofs starting from the knot and Jones coefficient
predicates. The last two rows assume specific writhes.

| Module | Result |
|---|---|
| [Exchange trace](../Proofs/FourStrandExchangeTrace.lean) | The division-free trace pairing for two opposite end crossings |
| [Exchange obstruction](../Proofs/FourStrandExchangeObstruction.lean) | Two integral identities and a cubic divisibility condition for exchange words |
| [Middle powers](../Proofs/FourStrandMiddlePowers.lean) | The trace factorization, both integer equations and the cubic divisibility test for two middle runs |
| [End powers](../Proofs/FourStrandEndPowers.lean) | Division-free interpolation for two arbitrary end powers and the determinant square identity |
| [End obstruction](../Proofs/FourStrandEndObstruction.lean) | Both integer equations, the cubic, the consecutive-power parameter, the square test and the sign bound |
| [Cube-root obstruction](../Proofs/FourStrandCubeObstruction.lean) | At writhe \(5\) or \(-5\), neither of two end exponents is divisible by three |
| [Fourth-root obstruction](../Proofs/FourStrandFourthObstruction.lean) | At writhe \(\pm5\), neither end exponent is divisible by four. At writhe \(\pm3\), removing a fourth-power end run fixes the other residue |

The common cubic, with \(\epsilon=-(-1)^{(w+1)/2}\), is
\[
                  X^3-wX^2-w\epsilon X+\epsilon .
\]
For two middle runs or two end runs their product \(mn\) divides
its value at \(m+n\). The [end-twist interpolation](four-strand-twist-splits.md#interpolation-and-the-two-derivatives)
also gives a quadratic residue condition on the intervening pieces.

To reproduce the finite checks from the repository root, run

```sh
set -e
for name in exchange equal-sign equal-sign-interior equal-sign-unit-entry \
            equal-sign-exterior two-crossings middle-powers power-quotient twist-splits \
            consecutive-powers cube-classes cube-abelian cube-lifting cube-scalar \
            fourth-group fourth-classes fifth-classes fifth-triples fifth-spectrum
do
    python3 "scripts/four-strand-$name.py"
done
```
