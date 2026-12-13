# Four-braid detection by occurrences and powers

This guide concerns the four-strand part of [the challenge](../Challenge.lean).
Write \(a,b,c\) in order. A run is a consecutive block of one generator,
with the word read cyclically and powers combined where possible.
All the restrictions below apply to every conjugate word, with either
end chosen by a half turn of the punctured disk.

## What a counterexample would require

**A four-braid with knot closure and Jones polynomial one has
absolute writhe one or three. Its Alexander and HOMFLY-PT polynomials
are both one.** The [writhe bound](four-strand-unitary-obstruction.md)
excludes absolute writhe at least seven. The
[fifth-root spectrum](four-strand-fifth-spectrum.md) forces a scalar
fold at writhe five. The [geometric reduction](four-strand-fifth-axis.md)
excludes that scalar case by conjugating the standard matrix and
checking 20 orbits. This is a paper proof with exact certificates
and [Lean checks of the scalar inequalities](four-strand-fifth-axis.md#verification-boundary).

At each fixed writhe and integral folded trace the
[unknot classification](four-strand-unknot-classes.md) gives a
finite list of braid conjugacy classes. A unit-Jones knot outside
the list would be a counterexample. At writhe three each listed
class admits a positive destabilization, and one minus the trace
must be the primitive norm \(x^2-xy+y^2\).

The [cube-root classification](four-strand-cube-classes.md)
applies to **every four-braid**, regardless of the run counts.
Modulo cubes of the generators it leaves four conjugacy classes
after mirroring and imposing the writhe bound above. The first
derivative fixes signed sums of the inserted cubes in each class.
The [two matrix derivatives](four-strand-cube-abelian.md)
recover all twelve coordinates of the abelianized kernel. With
that extra information, three of the four classes reduce to
one integer each up to conjugacy in the resulting quotient.
For these three classes the [lifting theorem](four-strand-cube-lifting.md)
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

* **In the three parabolic folded cases, at least five alternating
  blocks are needed.** The [disk stabilizer normal form](four-strand-parabolic-blocks.md)
  covers every braid in those cases. A block can contain arbitrarily
  many signed powers. The [Lean coefficient argument](../Proofs/FourStrandParabolicBlocks.lean)
  rules out simultaneous cancellation at both ends for three blocks.
  The [integer line formulation](four-strand-parabolic-line.md) gives
  an exact vanishing equation in the same three cases. Any reduced
  solution with a four-cycle and at least two indexed powers would
  be a counterexample. Two and three powers are excluded, as are
  arbitrary lengths on the indicated three consecutive indices. The
  [spacing obstruction](four-strand-parabolic-spacing.md) forces two
  distinct groups of cancellations in each direction if all jumps
  are at least three. In particular jumps of size at least four
  throughout are impossible.
* **The commutator with any half twist conjugate to the Garside
  half twist is nontrivial and cannot be a power of a primitive
  in the free kernel of folding.** The
  [commutator test](four-strand-commutator.md) recognizes the double
  coset in the [centralizer theorem](four-strand-centralizer.md).
  This gives detection for an arbitrary outer power times any braid
  commuting with the half twist.
* **Redistributing opposite twists at the ends has at most two
  Jones-one parameters unless all parameters work.** The
  [transfer theorem](four-strand-outer-transfers.md) classifies the
  latter matrices. Two successes already give a
  [reversal symmetry](four-strand-transfer-reversal.md).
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
  into the form \(g c^n\) up to conjugacy.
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

The earlier [three-run check](four-strand-fifth-classes.md) and
the writhe-five Lean results below give independent restrictions
on the case now excluded by the geometric proof. In particular,
the [Taylor lifting theorem](four-strand-cube-lifting.md) shows that
arbitrarily many derivatives at the cube root can miss a genuine
obstruction at the fifth root.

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
            fourth-group fourth-classes fifth-classes fifth-triples fifth-spectrum fifth-axis \
            centralizer centralizer-positive
do
    python3 "scripts/four-strand-$name.py"
done
python3 -S scripts/four-strand-commutator.py --self-test
python3 -S scripts/four-strand-outer-transfers.py --self-test
```
