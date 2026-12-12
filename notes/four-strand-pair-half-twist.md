# A pair-preserving braid times a conjugate of the half twist

The [one-disk extension](four-strand-one-pair.md) also handles factors
preserving a single two-puncture disk and gives an unconditional
disjoint-arc theorem.

Write \(a=\sigma_1,\ b=\sigma_2,\ c=\sigma_3\) in \(B_4\),
and let \(\Delta=bacbac\) be the Garside half twist.
It reverses the punctures, interchanges \(a,c\) by conjugation and
commutes with \(b\). Its square is the central full twist.

**Theorem (paper proof, conditional on four-strand Burau faithfulness).**
Unit Jones detects the unknot for every knot represented, up to conjugacy,
by
\[
                 a^r c^s \Delta^j\,g\Delta g^{-1},               \tag{1}
\]
where \(r,s,j\) are arbitrary integers and \(g\) is **any four-braid**.
The first factor ranges over the stabilizer of the two round disks
enclosing \(1,2\) and \(3,4\), allowing interchange. Indeed the
tubular braid is a power of the pair swap \(H=bacb=\Delta(ac)^{-1}\),
and the two interior braids are powers of \(a,c\).
See [González-Meneses and Wiest, §5.1](https://www.numdam.org/article/ASENS_2004_4_37_5_729_0.pdf).
There is no assumption that the *product* preserves the disks.

More precisely, mirror to positive writhe. A unit-Jones knot in (1)
must be conjugate to one of the following.

* \(H a^{-1}\) or \(H a^{-3}\).
* \(a^m c^{1-m} b a^{-1} c b^{-1}\) for some integer \(m\).

The algebraic conclusions about the matrices in the proof are
unconditional. We indicate each passage to the braid group which
uses the [Bharathram–Birman–Brendle preprint, v2](https://arxiv.org/abs/2607.05283v2).

## What the fold leaves

Mirroring preserves the class since \(\Delta^{-1}=\Delta^{-2}\Delta\).
Folding \(c\) onto \(a\) sends \(\Delta\) to \(Z=(ab)^3\).
Thus the fold is \(Z^{j+1} a^{r+s}\), with \(r+s\) odd. The
[folded table](four-strand-unitary-obstruction.md#the-other-folded-images)
and the Jones trace equation give just three possibilities. Here
\(T\) is the standard Burau trace and \(u=t+t^{-1}\).

| \(w\) | \(j\) | \(r+s\) | \(T\) |
|---|---|---|---|
| 3 | 0 | −3 | \(-t^2\) |
| 1 | 0 | −5 | \(-t^2\) |
| 1 | −1 | 1 | \(1-u\) |

Use the [Hermitian form](four-strand-burau-lattice.md) \(h=G/(1+t)\)
over \(\mathbb Q(t)\), conjugate linear in the first variable,
and set \(|z|^2=z^*z\) for the involution \(t^*=t^{-1}\). The basis
\[
         e_1,\quad e_3,\quad v=(1,1+t,t)^t
\]
is orthogonal, of norms squared \(1,1,u\). Write \(A\) for the
matrix of \(a^r c^s\). In this basis it is diagonal with entries
\(R=(-t)^r,\ S=(-t)^s,\ 1\). Direct multiplication gives
\[
       J=t^{-2}B_\Delta,\quad
       J e_1=-t e_3,\quad J e_3=-t^{-1} e_1,\quad Jv=-v .
\]
Thus \(J=\xi h(\xi,-)-I\) for \(\xi=e_1-t e_3\). In particular
the entire dependence on \(g\) enters through
\[
 x=B_g\xi=p e_1+q e_3+zv,\qquad
 |p|^2+|q|^2+u|z|^2=2,\qquad
 B_{g\Delta g^{-1}}=t^2(x h(x,-)-I).                            \tag{2}
\]
The column \(x\) is integral Laurent, although the coordinates in
this basis can have denominators. Also
\[
                      x(-1)=(1,0,1)^t,                         \tag{3}
\]
since every generator fixes this column at \(-1\).

## Negative parabolic exponents

Take \(j=0\). By (2) the trace equation \(T=-t^2\) becomes
\[
     (R-1)(|p|^2-1)+(S-1)(|q|^2-1)=0.                          \tag{4}
\]
If \(r,s\) are both nonzero, the two equations given by (4) and
its involution are independent. Their determinant is
\((R-1)(S-1)(R^{-1}-S^{-1})\), nonzero since \(r+s\) is odd.
Thus \(|p|^2=|q|^2=1\). If one exponent vanishes, we still obtain
the corresponding equality for the **other** exponent.

For \(r\ne0\) the matrix \(B\) of (1) therefore satisfies
\[
                   h(e_1,B e_1)=t^2 R (|p|^2-1)=0 .
\]
For \(s\ne0\) the analogous equation holds with \(e_3\), which
can be moved to the first line by conjugating by \(\Delta\).
This is exactly the [one-arc criterion](four-strand-burau-lattice.md#only-two-lines-to-recognize).
It gives commutation of the square with the corresponding generator
in the Burau representation. Under faithfulness it gives reducibility
of the braid and hence conjugacy to the first two models as appropriate.
Their closures destabilize to the unknot.

## The positive parabolic exponent

Now \(j=-1\), \(RS=-t\). We have \(B=AJ(x h(x,-)-I)\).
On the plane spanned by \(e_1,e_3\), \(AJ\) has trace zero and
square \(-t I\). On the last line it acts by \(-1\). Thus
\[
 T=1-u|z|^2+C,\qquad
 C=h(p e_1+q e_3, AJ(p e_1+q e_3)).
\]
Since \(AJ\) is unitary for \(h\) and has inverse \(-t^{-1}AJ\)
on this plane, \(C=-t C^*\). But \(T=1-u\) implies \(C=C^*\).
Therefore \(C=0,\ |z|^2=1\).

The second standard coordinate \(x_2=(1+t)z\) is integral Laurent.
Its norm squared is \((1+t)(1+t^{-1})\), so \(x_2(-1)=0\).
Cancelling the monic \(1+t\) makes \(z\) integral Laurent, hence
a signed monomial. Removing \(zv\) from \(x\) now shows \(p,q\)
are integral Laurent too. We have
\[
                      |p|^2+|q|^2=2-t-t^{-1}.
\]
At one both entries vanish. Since the sum of the squares of **all**
their coefficients is two by the constant term, exactly one entry
is nonzero, a signed monomial times \(1-t\).

Conjugating (1) by \(\Delta\) if necessary interchanges the two
outer lines and preserves the form of (1). Thus suppose \(p=0\).
Multiplying \(x\) by \(z^{-1}\) does not change the operator in (2).
The normalized column is \(v+\eta(1-t)e_3\) for a signed monomial
\(\eta\). Equation (3) and the first coordinate give \(z(-1)=1\),
then the third coordinate gives \(-1+2\eta(-1)=1\). Hence
\(\eta=(-t)^k\) for an integer \(k\).

Conjugate the braid by \(c^{-k}\). Its first factor becomes
\(a^{r+k}c^{s-k}\Delta^{-1}\) and the normalized column becomes
\[
              v+(1-t)e_3=(1,1+t,1)^t=B_{bc^{-1}}\xi .
\]
Thus its second factor has exactly the Burau matrix of
\((bc^{-1})\Delta(bc^{-1})^{-1}\). **Here** faithfulness identifies
the braids. Moving \(\Delta^{-1}\) through \(bc^{-1}\) gives the
claimed word \(a^m c^{1-m} b a^{-1} c b^{-1}\), with \(m=r+k\).

## A rational cut for the last family

Up to cycling the last outer power, the word is \(L R'\) with
\[
 L=a^m b a^{-1} b^{-1}=a^{m-1}b^{-1}a,\qquad
 R'=b c b^{-1} c^{1-m}=c^{-1} b c^{2-m},
\]
using the two braid relations. The first block acts on strands
\(1,2,3\) and the second on \(2,3,4\). Close strand one around
the left of the first block and strand four around the right of
the second. The other two strands connect the resulting tangles.
This is the ordinary braid closure, drawn on an annulus and cut on
the two common strands above and below \(L\).

Both tangles are rational. For \(L\), the two outer twist boxes
\(a^{m-1},a\) have two adjacent connecting arcs, one down position
one past \(b^{-1}\), the other the exterior return in position one.
These arcs bound an empty strip on the left. Gluing the boxes along
this strip adds a single crossing at adjacent ends of the first
twist box. The remaining \(b^{-1}\) joins the other two adjacent
ends in position two by its two left ports, adding one more boundary
crossing. These are rational tangle operations. For \(R'\) the
empty strip is on the right, with \(c^{-1}\) the single crossing
and \(c^{2-m}\) the arbitrary twist box. This also covers zero
twist boxes by retaining their two parallel strands.

The closure is therefore a rational filling of a rational tangle.
Its determinant is one by the Jones hypothesis. Moving boundary
twists across the cut leaves a denominator closure of an integral
tangle, which untwists to a circle, as in the
[rational base case](jones-arborescent-curvature.md#induction-on-additions).

The proof uses the one-arc result only for the two negative exponents.
The positive case follows from integral Laurent norms and the rational
cut. The factorization (1) is an extra braid hypothesis. Folding alone
does not supply the conjugator \(g\).
