# All three-braid completions of a zero-through tangle

Take any tangle \(T\) on three upper and three lower points, without
closed components. Assume its three-through coefficient \(a\) vanishes
identically. Allow an **arbitrary three-braid** \(G\) between its two
faces and close cyclically. The tangle need not be rational.

**Theorem (paper algorithm).** There is an effective description of
every \(G\) giving a knot with Jones polynomial one. Unless the
integral matrix below is primitive the list is empty. Otherwise
there are fixed three-braids \(U,V\) such that the complete list is
\[
           V \sigma_2^i \sigma_1^j U Z^h,\qquad
           Z=(\sigma_1\sigma_2)^3,\quad h\in\mathbb Z .             \tag{1}
\]
For each fixed pair of parities \(u,v\) write
\((i,j)=(u+2I,v+2J)\). The possible pairs \((I,J)\) are either

* at most four points,
* one or two coordinate lines,
* one line of slope \(1\) or \(-1\), or
* the entire plane.

One four-term Laurent equation per parity determines which pairs work. Products
in (1) use matrix order, with the rightmost crossing acting first.

**Counterexample criterion.** If the two-dimensional block \(B\)
of \(T\) has nonzero determinant as a Laurent polynomial, finding
**one pair** would disprove unknot detection. For that pair at most
one \(h\) gives the unknot, and all \(h\) give Jones one.
The [repetition bound](jones-zero-through-powers.md) also handles
all positive powers of \(T\) with an arbitrary closing braid.

As an application we exclude every completion in a family made
from [Bigelow's five-strand example](../Proofs/FiveStrandBigelowInsertion.lean),
including **arbitrary powers of both factors inside his commutator**.
The examples show why vanishing of the through coefficient by itself
does not suffice. The algorithm and exact certificate are
[implemented here](../scripts/jones-zero-through-closures.py).
No counterexample is claimed.

## Reduction to one entry at minus one

Use the [diagram blocks](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings)
with \(q=A_{\rm bracket}^{-2},\ t=q^2,\ y=-t\). Work without crossing
or writhe phases. Put \(D=\operatorname{diag}(1,q^{-1})\) and
\[
                        M=q^{-r}D^{-1}BD ,
\]
where \(r=0,1\) removes the common parity of the powers of \(q\).
Thus \(M\) is over \(\mathbb Z[y^{\pm1}]\). The parity follows
from the same state count as in the doubled-tangle proof, or
close after adding an auxiliary three-braid making a knot and
then remove its matrix. Such a braid exists since \(a=0\) forces
exactly one string across the cut, by the permutation action at
\(t=1\). In this basis the braid generators are
\[
   L=\begin{pmatrix} y&1\\0&1\end{pmatrix},\qquad
   R=\begin{pmatrix}1&0\\-y&y\end{pmatrix},\qquad Z=-y^3 I .
\]
Since \(a=0\), the Jones polynomial is a signed monomial times
\(\operatorname{tr}(MG)\). For a knot, being a signed monomial
is equivalent to being one for the normalized Jones polynomial,
since its value and first derivative at \(t=1\) are 1 and 0.

By the [minus-one determinant identity](jones-periodic-three-determinant.md)
we have \(\det M(1)=0\), where the argument is **\(y=1\)**.
Consequently the entries must have gcd one to give a signed
monomial trace. Use integral elementary operations of determinant
one on both sides to bring \(M(1)\) to \(E_{11}\), the matrix
with a single 1 in the upper left. Both operators lift to braids
since \(L(1),R(1)\) generate \(\mathrm{SL}_2(\mathbb Z)\).
Write the lifted product as \(N=UMV\).

The remaining braid matrix at \(y=1\) must have upper left entry
\(1\) or \(-1\). Multiplying by the central \(Z\) allows 1,
and a determinant-one integral matrix with that entry is
uniquely \(R(1)^i L(1)^j\). Since the projective map of
\(B_3/\langle Z\rangle\) to \(\mathrm{PSL}_2(\mathbb Z)\) is
an isomorphism, cycling the trace gives exactly (1).

## All pairs and all central powers

At \(y=-1\) the one-through matching of the normalized tangle
\(N\) has its two caps in positions 12 on the output and 23 on
the input. Indeed its matrix modulo two is \(E_{11}\) by
specialization from \(y=1\). In the permutation action the four
one-through matchings, up to common scalars, reduce to four
different matrix units modulo two. For a direct check use
\(B=X\left(\begin{smallmatrix}\delta&1\\1&\delta\end{smallmatrix}\right)\)
with \(\delta=-q-q^{-1}\), \(q=1\), and \(X\) a matching matrix
unit. Thus all \(i,j\) give knots. Each added crossing in those
two powers is between oppositely oriented ends of one string.
Its positive crossing and writhe correction is \(-q^{-2}=y^{-1}\),
with the inverse for a negative crossing. The central twist can
be inserted on either three-strand face. The orientations are
mixed, and it preserves the normalized polynomial by the
[triple twist formula](jones-triple-twist.md#two-channels-and-two-evaluations).

Reversing the orientation of a cap string can also change the
writhe **inside** the tangle. Use
\[
     p_{uv}(y)=\operatorname{tr}(N R^u L^v),\qquad
     e_{uv}=-p_{uv}'(-1)/p_{uv}(-1)-u-v,\qquad u,v\in\{0,1\}.
\]
Here \(p_{uv}(-1)=\pm1\). The correction is a signed power
of \(y\) by integrality of knot degrees. Its exponent follows
from the zero derivative of the normalized polynomial at \(y=-1\).
Increasing either power by two preserves all the orientations
inside the tangle, so within this parity the only further
correction is that of the extra crossings above. The condition
with \(e=e_{i\bmod 2,j\bmod 2}\) is
\[
               \operatorname{tr}(N R^i L^j)=y^{e+i+j}.            \tag{2}
\]
The sign must be positive by evaluating at \(y=1\).

Write \(X=y^i,\ Y=y^j\). Multiply (2) by \((y-1)^2\) and use
\[
 (y-1)R^i=\begin{pmatrix} y-1&0\\y(1-X)&(y-1)X\end{pmatrix},
 \qquad
 (y-1)L^j=\begin{pmatrix}(y-1)Y&Y-1\\0&y-1\end{pmatrix}.
\]
This gives an equation with slopes \(1,X,Y,XY\) per parity.
The [affine lattice algorithm](jones-twist-loci.md#solving-the-equation)
finds all solutions. For the stated bound on their shapes,
if any pair is a solution translate it to the origin by
multiplying \(X,Y\) by fixed powers of \(y\). The equation
becomes
\[
                 A(X-1)+B'(Y-1)+C(X-1)(Y-1)=0 .
\]
Use the [two-variable bound](jones-twist-loci.md#a-sharper-result-for-two-mixed-triples)
with the indeterminate \(t^{-3}\) there replaced by \(y^2\)
after fixing the parities. When the four offsets agree, the
same classification applies on the whole plane using \(y\).
The proof uses only a formal expansion in the logarithm of
that indeterminate. In the degenerate cases, factoring out
\(X-1\) or \(Y-1\) gives the coordinate lines or the full plane.

## When a solution would certify nontrivial knots

If two distinct central powers gave unknots, take the axis \(C\)
in the exterior of the first unknot. It has absolute winding one
by the single through string. It admits a nonmeridional solid
torus surgery by the second unknot, so is a core by the same
[Gabai argument as for bridge twists](jones-triple-twist.md#one-twist-on-an-unknot-bridge-sphere).
Thus the link is Hopf, and the knot in the axis exterior is a
core as well. In particular its two-fold cyclic lift is trivial.

But with the normalized two-dimensional block \(B_0\) at the
first unknot, the lifted polynomial is
\[
       \operatorname{tr}(B_0^2)=1-2\det B_0
\]
by the [annular trace](jones-periodic-three.md), since the
three-through contribution vanishes and \(\operatorname{tr}B_0=1\).
The determinant is nonzero whenever \(\det B\ne0\), as all braid
factors are invertible. This contradicts triviality of the lift.

## A powered five-strand test

Use the half twist \(F\) and peripheral braid \(H\) from
[the five-strand commutator](../Proofs/FiveStrandBigelowInsertion.lean).
Explicitly in execution order use
\[
  F=\psi_1^{-1}(4)\psi_1,\qquad
  H=\psi_2^{-1}(4,3,2,1,1,2,3,4)\psi_2 ,
\]
where the two lists are
\[
\begin{aligned}
 \psi_1&=(-3,2,1,1,2,4,4,4,3,2),\\
 \psi_2&=(-4,3,2,-1,-1,2,1,1,2,2,1,4,4,4,4,4).
\end{aligned}
\]
Insert a cup in slots \(s,s+1\) at the input, execute
\(F^k H^l F^{-k} H^{-l}\), and contract slots \(r,r+1\)
at the output, with \(|s-r|>1\). This gives a three-string
tangle. The commutator is pure, so the two pairs are disjoint.

**Result.** For every nonzero \(k,l\), **no three-braid completion
has Jones polynomial one**. For \(kl=0\) the commutator disappears
and every Jones-one completion is an unknot. In fact the two
standard caps are then separated by a single through string.
Equivalently, after the reduction above the two variable powers
can be undone at the caps, as can the central twist. The initial
closure is rational, and determinant one gives the unknot by
the classification of rational knots.

Here is the finite certificate. On the five-strand block with
three free ends the two operators commute. This follows by the
[checked Burau identity](../Proofs/FiveStrandBigelowInsertion.lean)
and the script also multiplies the columns directly in the
execution convention. Hence \(a=0\) for the entire family since
the second contraction on disjoint positions joins two free
ends. On the five-strand block with one free end the spectra are
\(\{1,y\}\) for \(F\) and \(\{y^2,y^4\}\) for \(H\). Indeed the
peripheral braid is the full twist on five divided by the full
twist on four, so use the [full twist scalars](jones-powers-blocks.md#generic-blocks-and-full-twist)
\(q^{16}\) on five and \(q^{12},q^8\) on four. Both operators
satisfy their quadratic relations. For the half twist this is
the bracket skein relation, and for the peripheral braid it
follows by restricting to the two four-strand summands.

For fixed cap positions the matrices \(U,V\) and exponent \(e\)
in (2) may be taken from the empty word for all \(k,l\).
The empty word has equal offsets on the four parities, checked
in the script. The first-derivative comparison below therefore
gives equal offsets for the entire commutator family.

1. The parity removed in forming \(M\) is fixed, since the total
   crossing exponent of the commutator is zero and its permutation
   is fixed. At \(y=1\) each of \(F,H\) is identity plus a
   square-zero matrix by the quadratic relations. Thus entries
   of \(M(1)\) have degree at most two in each of \(k,l\).
   The axes and the four samples \(k,l=\pm1\) suffice. The
   script checks equality with the empty matrix there.
2. At \(y=-1\), \(H\) becomes identity and \(F\) becomes an
   involution by the permutation action. In the first derivative
   of the commutator the terms differentiating \(F^{\pm k}\)
   cancel. What remains is linear in \(l\), vanishes for even
   \(k\), and for odd \(k\) is \(l\) times the derivative at
   \(k=l=1\). The script checks equality of the clipped matrix
   and its first derivative with the empty case at the samples.
   The change of variable and conjugation by \(D\) are regular
   at \(q=1\), so this checks the needed derivative after
   normalization as well.

Let \(P=y^k,\ Q=y^{2l}\). After clearing (2) let its difference
of sides be \(D_{k,l}(X,Y)\). As a function of \(P,Q\) it has
Laurent powers \(-1,0,1\) in each variable by the two spectra,
with the common scalar of the peripheral power canceling. The
empty case has \(D_{0,0}=0\) identically in \(X,Y\), as checked
for each pair of positions. Consequently
\[
          D_{k,l}=(1-P^{-1})(1-Q^{-1})\,C(P,Q,X,Y)                \tag{3}
\]
where \(C\) has degree at most one separately in all four
variables. Dividing by the two factors **before** specializing
the root of unity is essential. For nonzero \(k,l\) they are
nonzero as Laurent polynomials.

Interpolate using \(k,l\in\{-1,1\}\). The code forms \(C\)
multiplied by
\[
         \prod_{a=1,2}(y^a-y^{-a})(1-y^a)(1-y^{-a})
\]
to clear the two interpolation denominators and the sample
divisors in (3). Write the result as \(A+B Y\). Set
\(y=11\bmod M_7\) with \(M_7=(11^7-1)/10=1948717\).
For \(P,Q,X\) independently ranging over the seven powers of
11 take the product of \(A^7+B^7\). If the Laurent identity
held, some factor would be zero since \(Y^7=1\). This needs
no primality assumption.

| Cup \(s\) | Cap \(r\) | Product modulo \(M_7\) |
|---:|---:|---:|
| 1 | 3 | 100663 |
| 1 | 4 | 1214578 |
| 2 | 4 | 1214578 |
| 3 | 1 | 1127632 |
| 4 | 1 | 186276 |
| 4 | 2 | 186276 |

This proves the exclusion for all integral powers. The script
also verifies the interpolation as a Laurent identity at
\((k,l,i,j)=(2,-2,-3,2)\) for each row and checks that every
single commutator example \(k=l=1\) has nonzero generic
two-dimensional determinant.

## Running the checks

~~~sh
python3 -S scripts/jones-zero-through-closures.py --self-test
python3 -S scripts/jones-zero-through-closures.py --certificate
python3 -S scripts/jones-zero-through-closures.py --bigelow --cup 1 --cap 4
python3 -S scripts/jones-zero-through-closures.py --cup 4 --cap 1 1 -2 1
~~~

For a specified five-braid the script reports a nonzero through
coefficient or gives the complete lattice list in (1). A lattice
uses its origin plus arbitrary integral combinations of its basis.
The exponent \(h\) is always free. The function **solve** also
accepts the two blocks of an arbitrary three-string tangle, in
the original matching basis with phases removed. Its inputs
are assumed to come from a tangle. In particular a matrix at
\(y=1\) of rank two when \(a=0\) would violate the determinant
identity.

The new closure argument is a paper proof and the finite
certificate uses exact integer arithmetic in Python. The earlier
Lean calculation of the single Burau commutator does not assert
the powered completion result.
