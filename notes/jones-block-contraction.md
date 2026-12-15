# Computing the Jones polynomial by removing Seifert blocks

The [binary formula](jones-seifert-flow.md#the-formula) allows
the full Jones polynomial to be computed by removing one leaf
at a time from a graph of pairings. A leaf of cycle rank two
has at most five possible subspaces, regardless of how many
blocks were previously absorbed there. In the
[genus-fourteen example](jones-theta-gap.md#complete-coefficient-table)
this leaves only \(5^4=625\) simultaneous choices from an
initial \(5^{14}\).

## Local tables

For a knot diagram of Seifert genus \(g\), decompose the
binary cycle space as \(H=\bigoplus_i H_i\) over the cyclic
blocks of the Seifert graph. Each crossing label is supported
on just one block or is zero. Each \(H_i\) is isotropic for
the untwisted form \(\Omega\), by the
[planar disk argument](jones-genus-two-blocks.md#the-attachment-and-the-projection).
Join blocks \(i,j\) if their pairing is nonzero.

This graph can be read from a signed Gauss word of a classical
knot. Use a basis of actual labels and compute \(\Omega\)
in the dual coordinates by the
[crossing-word construction](jones-checkerboard-lift.md#construction-from-the-crossing-word).
Join basis indices occurring together in a label support.
The resulting components are precisely the blocks. Indeed
the component spans split the labels as a direct sum, hence
split the cycle space on disjoint edge sets. A simple cycle
cannot straddle such a split since it is minimal on its
support. Conversely the block decomposition splits the labels
and so also the basis. Keep all nonzero labels when finding
the components, even those with signed total zero.

Put \(X=-t,\ D=2-X-X^{-1}\). For each block start a table
\(F_i\) with weight one at the full space \(H_i\). For each
distinct label \(\lambda\) of signed total \(m\) in the block
replace an entry \((U,a)\) by the two entries
\[
             (U,aX^m), \qquad
             (U\cap\ker\lambda,a(1-X^m)).
\]
Always add weights at equal subspaces. Thus the binary formula
becomes
\[
 D^g V_K(t)=\sum_{(U_i)}D^{h(\bigoplus U_i)}\prod_i F_i(U_i),
 \qquad h(A)=\dim A-\tfrac12\operatorname{rank}(\Omega|_A).
                                                               \tag{1}
\]
Zero labels have no effect.

## Removing a leaf

Let \(U\) be the current space at a leaf, \(W\) the one at
its neighbor and \(Z\) the direct sum of all others. Then
\[
 \boxed{\quad h(U\oplus W\oplus Z)=\dim U+
          h((W\cap U^{\perp_\Omega})\oplus Z).\quad}             \tag{2}
\]
Indeed \(U\) is isotropic and orthogonal to \(Z\). If its
pairing with \(W\) has rank \(p\), choose \(p\) directions
in each space pairing perfectly. The remaining directions
of \(U\) can be taken in the radical and those of \(W\)
in \(W\cap U^{\perp_\Omega}\). Adding combinations of the
paired directions of \(U\) makes the remaining directions
of \(W\) and \(Z\) orthogonal to the chosen ones of \(W\)
without changing their mutual pairings. The paired directions
form a nonsingular summand of rank \(2p\). This proves (2)
since the dimension on the remaining side drops by \(p\).

Delete the leaf. For every pair of entries \((U,a),(W,b)\)
send \(abD^{\dim U}\) to \(W\cap U^{\perp_\Omega}\) in a
fresh table at the neighbor. For an isolated block extract
the scalar \(\sum_U F_i(U)D^{\dim U}\). Equation (2) proves
that these operations preserve (1) with the original \(g\).
On the remaining graph of minimum degree at least two,
evaluate (1) directly. Finally divide by \(D^g\).

For maximum block dimension \(d\), let \(M\) count all
subspaces of \(\mathbb F_2^d\). There are at most \(M\)
entries per table and \(M^2\) entry pairs per removal.
If \(k\) blocks remain, the last sum has at most \(M^k\)
terms. For bounded \(d,k\) the number of Laurent polynomial
operations is polynomial in the diagram size. The cost of
these operations depends also on the exponents and coefficient
sizes. A large single block or a large remaining graph can
still be expensive.

## Checks

The [implementation](../scripts/jones-block-contraction.py)
uses reduced binary bases as table keys. It accepts a braid
width and generators or a signed Gauss word. Both occurrences
of a crossing carry its writhe sign.

~~~sh
python3 -S scripts/jones-block-contraction.py --self-test
python3 -S scripts/jones-block-contraction.py 3 1 -2 1 -2
python3 -S scripts/jones-block-contraction.py --gauss $(python3 -S scripts/jones-theta-gap.py --gauss 6)
~~~

The tests compare seven closures with direct Temperley–Lieb
calculations, then compare odd twist substitutions and two
theta chains with the unreduced binary sum. The dimension
arithmetic in (2) is [checked in Lean](../Proofs/JonesThetaGap.lean).
The subspace decomposition and the algorithm are paper arguments.
