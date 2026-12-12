# The abelianization of the cube kernel and a one-integer reduction

Use the [cube-root classification](four-strand-cube-classes.md).
Write \(N=\langle\!\langle a^3\rangle\!\rangle\) in \(B_4\),
\(\Gamma=B_4/N\), and \(\Phi_3(y)=y^2+y+1\).
We use the standard three-dimensional and folded two-dimensional
Burau matrices, both in \(y=-t\).

**Theorem (paper proof with a finite group certificate).**

1. The joint kernel of the two matrices over
   \(\mathbb Z[y^{\pm1}]/(\Phi_3^2)\) is exactly \([N,N]\).
   The abelianization of \(N\) is free of rank twelve. Formula (1)
   recovers its twelve coordinates from the two matrix derivatives.
2. Up to conjugation in \(B_4/[N,N]\), the Jones trace and its
   first derivative at a cube root leave a **single integer** in
   four of the five classes in the earlier table. The folded trace
   derivative determines this integer uniquely. In the fifth class
   the complete parameters are four pairs of integers with two
   sum conditions, up to simultaneous even permutation.

For instance write \(Z=(ab)^3,\ u=Z b c b^{-1} Z^{-1}\).
Every four-braid counterexample at writhe \(-5\) must be conjugate
modulo \([N,N]\) to
\[
             a^{3k} b^{-3-3k} c^{-6} u^{-3} Z c,\qquad k\in\mathbb Z.
\]
There are no restrictions here on how often a generator occurs.
Arbitrary factors from \([N,N]\) are still possible, and passing
the two trace conditions does not imply unit Jones.

## The twelve independent coordinates

Let \(\mathcal R\) be the twelve conjugates of the image of \(a\)
in \(\Gamma\). A conjugate \(v=g a g^{-1}\) of \(a\) in \(B_4\)
gives an element \([v^3]\) of \(N_{\rm ab}\).
This element depends only on the image \(r\in\mathcal R\) of \(v\).
Indeed \(a,c,Z\) commute with \(a\), and their images generate a
group of order \(54=648/12\) by the
[certificate](../scripts/four-strand-cube-abelian.py).
Thus every element of the centralizer of the image of \(a\)
lifts to a braid commuting with \(a\).
If \(g a g^{-1}\) and \(h a h^{-1}\) have equal images, we can
write \(h^{-1}g=n k\) with \(n\in N,\ ka=ak\).
The two conjugates then differ by conjugation by \(h n h^{-1}\in N\).

Denote these twelve generators by \(e_r\). They generate because
the conjugates of \(a^3\) and their inverses generate \(N\).
Conjugation on their labels is just the action of \(\Gamma\)
on \(\mathcal R\). For \(j=2,3\) let \(R_j(r)\) be the corresponding
matrix at \(y=\omega=\exp(2\pi i/3)\), and let
\[
               P_j(r)=\frac{R_j(r)-I}{\omega-1}.
\]
These are rank-one projections. For a braid in \(N\), take
\(D_j\) to be the logarithmic derivative \(y\,d/dy\) of its
matrix at the root. This is additive on \(N\) as all its elements
evaluate to the identity. The derivative of a cube with label \(r\)
is \(3P_j(r)\) by the generator relation. In particular if a
product of cubes has signed counts \(n_r\), then
\[
                          D_j=3\sum_r n_r P_j(r).
\]

Group the twelve reflections into four triples according to
\(R_2(r)\), writing \(r\sim s\) for membership in the same triple.
The certificate checks the following trace products by integer
arithmetic in the basis \(1,\omega\).

| Relation | \(3\operatorname{tr}(P_3(r)P_3(s))\) | \(3\operatorname{tr}(P_2(r)P_2(s))\) |
|---|---:|---:|
| \(r=s\) | 3 | 3 |
| \(r\sim s,\ r\ne s\) | 0 | 3 |
| \(r\not\sim s\) | 1 | 1 |

Let \(M=\sum n_r=\operatorname{tr}(D_2)/3\) and
\(F_r=\sum_{s\sim r}n_s\). Taking the indicated traces gives
\[
 \boxed{
     F_r=\frac{\operatorname{tr}(P_2(r)D_2)-M}{2},\qquad
     n_r=\frac{\operatorname{tr}(P_3(r)D_3)-M+F_r}{3}.
 }                                                                      \tag{1}
\]
Thus all twelve coordinates are independent, and the joint
derivative kernel on \(N\) is exactly \([N,N]\). The two matrices
at the root distinguish \(\Gamma\) by the earlier classification.
For an integral Laurent polynomial, vanishing of both value and
derivative at \(\omega\) is equivalent to divisibility by
\(\Phi_3^2\), by clearing monomials and using the monic minimal
polynomial twice. This proves part 1.

In particular the generic reduced Burau kernel on four strands
is contained in \([N,N]\), since it already lies in the
[kernel of folding](four-strand-half-twist-fold.md#converse-at-the-group-level).

## Passing to conjugacy classes

Fix the image of the representative \(b_0\) in \(\Gamma\).
Lifts in \(B_4/[N,N]\) have the form \(n b_0\) with
\(n\in\mathbb Z^{\mathcal R}\). Here we use additive notation
on the kernel. Conjugation by an element of that kernel adds
\((1-b_0)x\) for some \(x\in\mathbb Z^{\mathcal R}\).
Consequently conjugacy by the kernel is equivalent to equality
of the coordinate sums around each cycle of \(b_0\) on
\(\mathcal R\). Indeed the differences of successive basis vectors
generate the zero-sum sublattice on each cycle.

The label pair from (2) of the cube-root classification is
constant on each cycle by cyclicity of trace. So is
\[
        L(r)=\frac{3}{\omega-1}
         \left(\operatorname{tr}(R_2(r)R_2(b_0))
                       -\operatorname{tr}(R_2(b_0))\right),
\]
the change of the folded trace derivative under insertion of
a single cube. Here \(R_2(b_0)\) denotes the image of the braid
in the folded block.

### Four one-parameter rows

In the following rows there are exactly four cycles, carrying
three different label pairs. We give one lift \(v_1,v_2\) of a
reflection in each of the two cycles carrying the repeated pair.
Uppercase \(A,B,C\) denote inverse generators.

| Writhe | \(b_0\) | Repeated pair | \(v_1,v_2\) | Cycle lengths | \(L(v_1)-L(v_2)\) |
|---|---|---|---|---|---|
| 1 | \(a B c\) | \((0,-1)\) | \(b,\ b c B\) | 2, 3 | \(2-2\omega\) |
| 1 | \(a b C\) | \((0,1)\) | \(a,\ a b A\) | 3, 3 | \(2-2\omega\) |
| 3 | \(a b c\) | \((-1,0)\) | \(a,\ b c B\) | 4, 2 | \(-2-4\omega\) |
| \(-5\) | \(Z c\) | \((-2,-1)\) | \(a,\ b\) | 1, 6 | \(2-2\omega\) |

The two singleton label pairs have their cycle sums prescribed,
as does the sum of the two remaining cycle sums.
For the first three rows the representative of the resulting
class is therefore
\[
                         v_1^{3k}v_2^{-3k} b_0.
\]
For the last row, the cycle sums are \(k,-1-k\) on the first
and second repeated cycles, and \(-2,-1\) on the cycles of
\(c,u\) from the introduction. This gives the displayed formula
there. Conversely each expression satisfies the required writhe,
value and derivative conditions, by the earlier table.

The parameter \(k\) is unique even under **full conjugation**.
Increasing it by one changes the folded trace derivative by the
last column, which is nonzero. This derivative is a conjugacy
invariant on \(B_4/[N,N]\) by part 1. Thus the four rows give
complete conjugacy parameters under the stated trace conditions.

### The row with scalar folded matrix

In the class of \(a B c b^2\) use another base lift
\[
                          b_* = Z ((abc)^4)^{-1}
\]
of writhe \(-6\). The determinant at the root only sees writhe
modulo three. The certificate checks that \(b_*\) has image in
the same class of size nine. Its centralizer in \(\Gamma\) has
order 72 and is generated by the images of \(a,b,(abc)^4\).
These three braids commute with \(b_*\) already in \(B_4\),
since \((abc)^4\) is the central four-strand full twist.

In each folded triple there is one fixed reflection and a
two-cycle. Let \(f_i\) be the coordinate on the fixed reflection
and \(h_i\) the sum on the two-cycle in triple \(i\).
The fixed and moving pairs for \(b_*\) are \((1,2)\) and
\((-1,0)\) respectively. The derivative of the full trace
on \(b_*\) minus the target derivative for writhe three is \(9\).
Thus the writhe and derivative equations are exactly
\[
                       \sum_i f_i=0,\qquad \sum_i h_i=3 .
\]
They are sufficient for agreement to first order by the same
product rule as before.

To pass from kernel conjugation to full conjugation, the remaining
action comes from the centralizer in the finite quotient.
Its generators lift commuting with \(b_*\), so they just permute
cycles, with no change of origin. The full twist acts trivially.
The permutations on the four triples from \(a,b\) are even by
order three, and generate a group of order twelve by the certificate.
Thus we take the four pairs \((f_i,h_i)\) modulo simultaneous
even permutation. This finishes part 2.

Run both checks from the repository root with

```sh
python3 scripts/four-strand-cube-classes.py
python3 scripts/four-strand-cube-abelian.py
```
