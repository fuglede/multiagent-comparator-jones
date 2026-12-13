# When twists of one sign preserve a bracket ray

Let \(x\) be the matching vector of a rational \(m\)-string
tangle, with the crossing phase removed. For each of finitely
many disks in the punctured boundary sphere insert a nonzero
power of the positive full twist on its points. Equivalently
move the points by a braid \(g_j\), twist on the first \(s_j\)
ends, then undo the move. Choose any order, with **all powers
of one sign**. The disks can intersect.

**Theorem (paper proof).** Suppose that in the *original* pairing
each disk contains whole pairs and at most one additional end.
The product fixes the generic bracket ray of \(x\) if and only
if each individual twist does. More precisely each \(g_j x\)
must be supported on the minimum possible number of through
strands at its cut, zero for even \(s_j\) and one for odd \(s_j\).
This condition is also sufficient.

**Six-end variant.** For \(m=3\) and twists on triples, if
the exponents are all even, the same statement holds **without
any pairing hypothesis**. Thus a bracket collision from such
a product already requires that each original tangle viewed
in the corresponding cut has zero straight-through coefficient.
If the product changes the tangle, at least one of those
single twists changes it and gives a counterexample by the
[one-coefficient theorem](jones-zero-through.md).

These are restrictions on projective stabilizers. The conclusions
are about the bracket ray unless a geometric change is explicitly
specified.

## Projections at one

Use \(q=A^{-2}\), \(\delta=-q-q^{-1}\). The matching form
with entries \(\delta^{c-1}\), where \(c\) counts circles
after reflected gluing, is Hermitian on the unit circle.
Braids act unitarily by reflected cancellation. Multiply the
form by \((-1)^{m-1}\) to make it positive definite near \(q=1\).

Here are details of definiteness. At \(\delta=-2\) take the
tensor of antisymmetric pairs \(e_0\otimes e_1-e_1\otimes e_0\)
for each matching, ordered odd end to even end on each arc.
Every arc joins opposite parities. The inner product of two
such tensors is \(2^c\), by the two alternating assignments
on each cycle, whose signs agree. Multiply each tensor by
the sign of the matching bijection from odd to even ends.
The product of two such signs is \((-1)^{m-c}\) by the cycles
of the relative permutation. Hence half the new Gram matrix
is the desired signed form. The tensors are independent since
their lexicographically first binary strings are the distinct
opening and closing words of the noncrossing matchings.

In the block of \(s\) points with \(l\) pairs the full twist
has eigenvalue \(q^{h_l}\) for \(h_l=2l(s-l+1)\), by the
[block formula](jones-powers-blocks.md#generic-blocks-and-full-twist).
All blocks here refer to the action of the diagram algebra on
the selected ends. The largest exponent \(h_*\) occurs at the
fewest through strands. Normalize a twist of power \(k\) by
\(q^{-kh_*}\). After conjugating back its operator is
\[
           L=I+\sum_{l<\lfloor s/2\rfloor}
                    (q^{-k(h_*-h_l)}-1) P_l,                     \tag{1}
\]
where the \(P_l\) are the transported block projections. They
are orthogonal projections on a unit-circle arc about 1 and
are regular at 1. Indeed apply spectral interpolation to
\((F-I)/(q-1)\) for the full twist \(F\), which is regular
since at 1 the braid action factors through permutations.
The interpolated eigenvalues at 1 are the distinct \(h_l\).

For each selected disk, \(P_l(1)x(1)=0\) for the projections
displayed in (1). To see this, at \(q=1\) crossing changes
are immaterial, so a matching state moved by a braid depends
up to sign just on its pairing. With whole pairs and at most
one other end we can make it an elementary minimally propagating
matching by permutations within the two faces. This matching
is entirely in the last block, even generically, since the
first \(s\) positions consist of the maximum number of cups
with at most one free end. Undo the permutations at 1.

## The first surviving order

Let \(L_j\) denote (1) for the \(j\)-th twist and let \(L\)
be the product. If \(Lx=cx\), then \(c\) is a signed Laurent
monomial in \(q\), since a rational vector has coordinates
generating the unit ideal and the operators are invertible
over the Laurent ring. At 1, \(Lx-x\) vanishes through first
order by the preceding observation. Hence \(c(1)=1,\ c'(1)=0\)
and \(c=1\).

Put \(q=e^{iu}\) with \(u\) real. Suppose some \(P_{jl}x\)
in (1) is nonzero and let \(r\) be the smallest order of these
vectors at \(u=0\). Write
\[
                   P_{jl}x=u^r v_{jl}+O(u^{r+1}).
\]
In the pairing \(\langle x,(L-I)x\rangle\) a term involving
at least two projections contributes \(O(u^{2r+2})\). Indeed
both outermost projections hit \(x\) by self-adjointness, and
each factor contributes another order from its scalar. A single
projection contributes its squared norm. Thus the coefficient
at order \(2r+1\) is
\[
               -i\sum_{j,l} k_j(h_{j,*}-h_{jl})\|v_{jl}\|^2 .
\]
This is nonzero by definiteness and the common sign. It contradicts
\(Lx=x\), proving the theorem. This argument allows arbitrarily
high order of first contact with the eigenspaces.

## Six ends at the determinant specialization

Use \(q=i e^{iu}\) now and the original unsigned gluing form.
Write each power as \(2k_j\), and \(\pi\) for the coefficient
of the identity diagram on three strands. The normalized factors
are
\[
       I+(q^{-12k_j}-1)P_j,\qquad
       P_j=g_j^{-1} P g_j ,
\]
where \(P\) projects to the one-dimensional through block.
As in the [signed squares calculation](jones-periodic-triple-twists.md#at-minus-one),
\(P_j\) is regular near \(i\), self-adjoint, and
\[
             \langle x,P_j x\rangle
                =(\delta^2-2)|\pi(g_j x)|^2 .
\]
Although the form is indefinite, the coefficient on the right
is \(-2\) at the basepoint for every disk. Also
\(\langle x,x\rangle=\delta^2\) by rationality.

If some \(\pi(g_jx)\) is nonzero, take the least order \(r\)
at \(u=0\) and write \(\pi(g_jx)=u^r b_j+O(u^{r+1})\).
The vanishing orders for \(P_jx\) are the same as for their
respective scalars, by transport of the through vector. Exactly
the same expansion gives
\[
        \langle x,(L-I)x\rangle =
           24i\,u^{2r+1}\sum_j k_j |b_j|^2+O(u^{2r+2}).           \tag{2}
\]
If \(Lx=cx\), then \(c(i)=1\) and the pairing equals
\((c-1)\delta^2=O(u^3)\). Thus \(r=0\) is impossible. For
\(r\ge1\) we have \(Lx-x=O(u^2)\), so again the monomial \(c\)
is identically one. This contradicts (2) at any finite \(r\).
The converse follows immediately when every projected vector
vanishes.

## Examples at every order

Start with \(x=m_{12}\). Write \(Z=(\sigma_1\sigma_2)^6\)
and use the normalized action \(I+(q^{-12}-1)P\). Put
\(s=\sigma_3\sigma_2\), \(g_1=s^{-1}Zs\) and
\[
                        g_{r+1}= Z^{-1}g_r^{-1} Z g_r .
\]
Then \(\pi(g_rx)\) has exact order \(r\) at \(i\) with leading
coefficient of modulus \(12^r\) in the parameter \(u\) of (2).
For the base case \(\pi(s^{-1}Ps x)\) has modulus one at \(i\),
by multiplying the two crossings. For the step, \(P x=0\),
and \(g_r(i)=I\). Applying \(g_r^{-1}\) after \(Zg_r\) gives
\[
        x+(q^{-12}-1)g_r^{-1}P g_r x .
\]
The outer \(Z^{-1}\) scales the through component by \(q^{12}\).
Hence its first surviving coefficient gains a factor of
modulus 12, proving the claim.

The [six-end script](../scripts/jones-periodic-three.py) checks
(2) for the conjugators \(g_r\) and their mirrors together with
weights 1 and 2, at \(r=1,2,3\). It computes the Euler derivatives
at \(q=i\) as pairs of integers. In particular at \(r=3\) the
first six derivatives of the pairing change are zero and the
seventh is nonzero. Run

~~~sh
python3 -S scripts/jones-periodic-three.py --self-test
~~~
