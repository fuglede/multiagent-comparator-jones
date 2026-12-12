# Arbitrary finite Taylor data with a prescribed folded braid

Let \(p:B_4\to B_3\) send \(c\) to \(a\), fixing \(a,b\).
Use \(y=-t,\ \omega=\exp(2\pi i/3)\) and put
\[
       P=y^2+y+1,\qquad Q=y^2-y+1.
\]
Write \(U_g\) for the two-dimensional Burau trace of \(g\) in
the variable \(y\). With this convention \(P=0\) corresponds to
**primitive sixth roots** in the Jones variable \(t\).

**Theorem (paper proof with a small matrix certificate).**
Fix a three-braid \(g\) with writhe \(w=1,3\) or \(-5\).
For \(w=3\) suppose \(U_g(\omega)\ne-2\). The following are equivalent.

1. Some four-braid knot with fold \(g\) satisfies \(V(-\omega)=1\).
2. The pair \(w,U_g(\omega)\) occurs in the first two columns below.
3. For **every** \(m\ge1\) and every integral Laurent polynomial \(H\)
   there is a four-braid \(\beta\) folding to \(g\), closing to a knot,
   with
   \[
        V_{\widehat\beta}(-y)\equiv 1+Q P H \pmod{P^m}.                   \tag{1}
   \]

| \(w\) | \(U_g(\omega)\) | Representative \(b_0\) |
|---|---|---|
| 1 | \(-1-\omega\) | \(a B c\) |
| 1 | \(1+\omega\) | \(a b C\) |
| 3 | 0 | \(a b c\) |
| \(-5\) | \(-1-\omega\) | \(Z c\) |

Here \(Z=(ab)^3\), and uppercase letters denote inverses.
The targets in (1) exhaust the allowable integral residues once
the value is one, since \(Q\mid V(-y)-1\) and \(P,Q\) are
relatively prime over the rationals. The factor \(Q\) matters
over the integers, as \(Q(\omega)=-2\omega\).

In particular, at writhe \(-5\) **even fixing the entire fold**,
no number of additional derivatives at this root can strengthen
the value test for existence of a lift. Taking \(m=r+1,\ H=P^{r-1}\)
gives knots whose Jones difference has *exactly* order \(r\) there,
for every \(r\ge1\). These are nontrivial since their Jones polynomial
differs from one. The braids depend on the requested precision.
There is no assertion of a single braid realizing an infinite series.
For the exceptional folded value \(-2\), the
[norm and primitivity tests](four-strand-cube-scalar.md)
decide finite lifting in the quotient by the commutator subgroup
of the cube kernel.

## Starting the lift

Use the [cube quotient](four-strand-cube-classes.md),
\(N=\langle\!\langle a^3\rangle\!\rangle\), \(\Gamma=B_4/N\).
That classification proves \(1\Rightarrow2\), and \(3\Rightarrow1\)
is immediate. For \(2\Rightarrow3\), the order-24 subgroup generated
by \(a,b\) is distinguished by its folded matrices. Indeed there are
at most 24 words modulo generator cubes on three strands by the
order bound there, and 24 distinct folded matrices by the
[certificate](../scripts/four-strand-cube-lifting.py).
The same certificate checks that each trace in the table
specifies a single conjugacy class of these matrices.
Conjugate \(g\) in \(B_3\) so its matrix at \(\omega\) agrees
with that of \(p(b_0)\), undoing this at the end by conjugation
on the first three strands.

Now \(g p(b_0)^{-1}\), embedded on those strands, belongs to \(N\).
Multiply \(b_0\) on the left by this word. We have the exact fold,
the image of \(b_0\) in \(\Gamma\), and hence the right Jones trace
at the root. The permutation can be fixed last.

## How large a correction is necessary?

Use the [trace formula](four-strand-trace-formula.md) with
\(s=-y-y^{-1}\), standard trace \(T\), and
\[
   \mathcal F=s^2+s-1+(s+1)T+U_g,\qquad
   \mathcal T_w=(1-y)(-y)^{-(w+1)/2}.
\]
For knot closures \(\mathcal F=\mathcal T_w V(-y)\). For **any**
intermediate word of this odd writhe,
\[
                (1-y)Q\mid\mathcal F-\mathcal T_w.
\]
Indeed at \(y=1\) one has \(T=1+U_g\) by the
[block form](four-strand-folded-signature.md#a-quadratic-form-at-minus-one).
At \(Q=0\) the folded generators have common fixed vector
\((1,1-y)^t\), giving \(U_g=1+y^w\) by the determinant.
Here \(s=-1,\ 1-y=y^{-1},\ -y=y^4\), so
\(\mathcal F=y^w=\mathcal T_w\) since \(w\) is odd.
This also proves the asserted divisibility of \(V(-y)-1\).

Write \(J=1+QP H\). Suppose we have reached
\(P^q\mid \mathcal F-\mathcal T_w J\) for some \(q\ge1\).
The factors \(1-y,Q,P\) are pairwise coprime in
\(\mathbb Q[y]\) and monic up to sign. Thus
\[
 \left.\frac{\mathcal F-\mathcal T_w J}{P^q}\right|_{\omega}
             \in 2(1-\omega)\mathbb Z[\omega].
\]
Since \(s+1=2\) at the root, we need changes in
\(T\) at order \(P^q\) spanning just
\((1-\omega)\mathbb Z[\omega]\). We next give two words
that do this at every order, preserving the fold exactly.


## A recurrence with unit multiplier

Use \([u,v]=uvu^{-1}v^{-1}\) on words and \([X,Y]=XY-YX\)
on matrices. For \(r=a,c\) set
\[
  W_1(r)=r^3,\quad W_2(r)=[r^3,b^3],\qquad
  W_{2j+1}(r)=[r^3,W_{2j}(r)],\quad
  W_{2j+2}(r)=[r^3,[b^3,W_{2j}(r)]]\quad(j\ge1).
\]
Put \(D_q=W_q(a)W_q(c)^{-1}\). This folds to the identity.
It belongs to \(\gamma_q N\), with \(\gamma_1 N=N\) and
\(\gamma_{q+1} N=[N,\gamma_q N]\).

Use \(R\) for the standard matrix evaluated at \(\omega\).
Write \(X=R(r)-I,\ Y=R(b)-I\). By the generator relation the
matrix of \(r^3\) is exactly \(I+P(\rho(r)-I)\), with \(\rho\)
the variable matrix. For matrices starting at \(I+P^i E\) and
\(I+P^j F\) with \(i,j\ge1\), the commutator starts at
\(I+P^{i+j}[E,F]\) by subtracting the two products before
multiplying by the inverses. Leading coefficients are taken
modulo \(P\), equivalently at \(\omega\).

The key identity is
\[
               [X,[Y,[X,Y]]]=\omega [X,Y].
\]
Indeed \(X^2=(\omega-1)X,\ Y^2=(\omega-1)Y\) and
\(YXY=-\omega Y\) by adjacent generator multiplication.
Expansion gives multiplier \(-2\omega-(\omega-1)^2=\omega\),
a unit. Therefore the coefficient of order \(q\) in
\(\rho(W_q(r))-I\), all lower coefficients being zero, is
\[
 L_1(r)=X,\quad L_{2j}(r)=\omega^{j-1}[X,Y],\quad
 L_{2j+1}(r)=\omega^{j-1}[X,[X,Y]]\quad(j\ge1).
\]
Let \(E_q=L_q(a)-L_q(c)\). Prepending \(d D_q d^{-1}\)
changes the standard trace at order \(q\) by
\[
             \operatorname{tr}(R(d) E_q R(d)^{-1}R(b_0)).              \tag{2}
\]
Powers and products add these changes with arbitrary integer
coefficients.

Here are pairs of columns from (2) in the basis \(1,\omega\).
For \(q=1\) use the two conjugators in the second column
(\(1\) means the empty word). For \(q=2,3\) use \(A,b\)
in all four rows.

| \(b_0\) | First conjugators | \(q=1\) | \(q=2\) | \(q=3\) |
|---|---|---|---|---|
| \(a B c\) | \(b,cb\) | \((-1,-2),(-2,-1)\) | \((2,1),(1,-1)\) | \((-3,0),(-2,-1)\) |
| \(a b C\) | \(1,b\) | \((-1,-2),(-2,-1)\) | \((2,1),(1,-1)\) | \((1,2),(2,1)\) |
| \(a b c\) | \(b,cb\) | \((-2,-1),(-1,1)\) | \((1,-1),(-1,-2)\) | \((0,3),(-1,1)\) |
| \(Z c\) | \(1,B\) | \((1,-1),(2,1)\) | \((1,2),(1,-1)\) | \((-1,1),(0,3)\) |

Every column has coordinate sum zero modulo three, and every
pair has determinant \(\pm3\). These are bases of
\((1-\omega)\mathbb Z[\omega]\), of index three.
Multiplication by any power of \(\omega\) preserves the ideal.
The recurrence therefore proves the claim for every \(q\).
Applying (2) successively for \(q=1,\ldots,m-1\) gives the
desired trace congruence.

This argument also gives a **relative version**. Given any
starting braid in one of these classes already matching the desired
trace modulo \(P^q\), one can reach any higher finite precision
using only elements of \(\gamma_q N\cap\ker p\). In particular
one can keep the [abelianized cube data](four-strand-cube-abelian.md)
fixed when \(q\ge2\).

## Choosing the permutation last

Under \(B_4\to S_4\), \(N\) maps onto \(S_4\) because
the generator cubes give the adjacent transpositions.
The image of \(N\cap\ker p\) is the Klein four group \(K\).
It lies there by the action of \(S_4\) on the three pairings
of four points, which realizes the permutation of the fold.
It contains all double transpositions by conjugating \(a^3 c^{-3}\).
Since \([S_4,K]=K\) (the product of two distinct double
transpositions is the third and the two are conjugate), induction gives
the same image for every \(\gamma_m N\cap\ker p\).
Every element of \(\gamma_m N\) acts by the identity modulo
\(P^m\) by the commutator calculation.

The fold has odd writhe, so its permutation is a transposition
in \(S_3\). Each such coset of \(K\) in \(S_4\) contains a
four-cycle, since the four-cycles map to transpositions and
the three transpositions are conjugate. We can now realize
a four-cycle without changing any required data.
Cancel \(\mathcal T_w\), coprime to \(P\), to obtain (1).

Run the checks with

```sh
python3 scripts/four-strand-cube-classes.py
python3 scripts/four-strand-cube-lifting.py
```
