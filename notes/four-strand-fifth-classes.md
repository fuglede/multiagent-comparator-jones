# Writhe five requires at least four runs of each generator modulo fifth powers

We give two finite image arguments. The first handles two end runs
over a small field, and the [second](#three-runs-by-conjugates-in-the-kernel-of-folding)
excludes three runs of any generator.

**Theorem (paper proof with an exact finite field certificate).**
Let a four-braid close to a knot with unit Jones polynomial.
If its absolute writhe is five, its image in
\[
           \Gamma_5=B_4/\langle\!\langle a^5\rangle\!\rangle
\]
is never conjugate to
\[
                          g c^m h c^n,\qquad g,h\in\langle a,b\rangle.   \tag{1}
\]
Here \(a,b,c\) are the successive generators and \(m,n\) are
arbitrary integers. This works also after reversing the generator
indices. There is **no length bound** on the pieces, no assumption
on their signs, and no use of the permutation of the shorter word
in the quotient.

In particular **every** representative must have at least three
runs of each end generator whose exponents are nonzero modulo five.
This removes the remaining \((2,1)\) case from the
[fourth-root result](four-strand-fourth-classes.md).
A stronger restriction is available in any single diagram. For
example, after deleting fifth powers, any intervening three-braid
piece whose two specialized matrices coincide with those of a
power of \(a\) can be moved through the adjoining \(c\)'s to
combine them. Even after such combinations at least three runs
are required.

## Why one specialization suffices

Mirror to writhe five. The hypothesis (1) is unchanged in form
by inverting the signs of all letters, since this preserves the
normal closure of fifth powers. In the field \(\mathbb F_{2801}\)
put
\[
                  y=7,\quad t=-y,\quad s=-y-y^{-1}.
\]
The prime is \(1+7+7^2+7^3+7^4\), so \(y\) has order five.
Use the [two Burau blocks](four-strand-trace-formula.md) in dimensions
three and two, folding \(c\) to \(a\) in the latter.
In both blocks the positive generator at position \(j\) replaces
coordinate \(v_j\) by \(y(v_j-v_{j-1})+v_{j+1}\) with missing
coordinates zero. Its matrix \(X\) satisfies \((X-I)(X-y I)=0\).
Thus \(X^5=I\) and inverse letters are fourth powers. Both matrices
factor through \(\Gamma_5\), as does writhe modulo five.

The Laurent trace identity from Jones one, specialized in this
field, requires
\[
         s^2+s-1+(s+1)\operatorname{tr} B_3+
                  \operatorname{tr} B_2=(1-y)(-y)^{-3}=294 .            \tag{2}
\]
For example [Exchange.unit_trace](../Proofs/FourStrandExchangeTrace.lean)
gives the identity over a commutative ring with multiplicative
monomial weights. Use the actual writhe of the original braid on
the right. Only the left side needs to factor through the quotient.

## The finite reduction

Store the two matrices together with the exponent residue in
\(\mathbb Z/5\). Denote the generator triples by \(A,B,C\).
The [certificate](../scripts/four-strand-fifth-classes.py) computes
the subgroup \(H=\langle A,B\rangle\) by closure from the identity.
Right multiplication by \(A,B\) suffices as both inverses are
positive powers. There are exactly **600** elements. Finiteness of
the full four-strand image is unnecessary for the argument.

Both traces are cyclic and \(A\) commutes with \(C\).
Replacing \(g\) by \(A^j g A^k\) in the triples can be compensated
by replacing \(h\) by \(A^{-k} h A^{-j}\). This preserves the
total residue and both traces. Hence only one representative for
\(g\) in each double coset \(\langle A\rangle g\langle A\rangle\)
is needed. The script checks disjointness and coverage. There are
ten classes of size five and 22 of size 25.

For each of those 32 representatives take \(X=g C^m\) for the five
residues of \(m\). On the right take \(Y=h C^n\) with \(h\in H\)
and \(n\) any residue such that the two exponent residues sum to
zero. For each of the 600 choices of \(h\) there is one such \(n\).
The calculation is the pairing
\[
         s^2+s-1+
         (s+1)\sum_{j,k}(X_3)_{jk}(Y_3)_{kj}
                   +\sum_{j,k}(X_2)_{jk}(Y_2)_{kj}.
\]
These 96,000 scalar products give 1,730 distinct field values.
**294 is absent.** This contradicts (2) and proves the theorem.
The certificate uses only the generator matrices, including for
the last generator. It does not depend on the two-run interpolation
or any conjecture on Burau faithfulness.

Run the certificate with

```sh
python3 scripts/four-strand-fifth-classes.py
```

## Three runs by conjugates in the kernel of folding

**Stronger theorem.** At absolute writhe five the image cannot
even be conjugate in \(\Gamma_5\) to
\[
                        g c^m h c^n k c^l                              \tag{3}
\]
with \(g,h,k\) arbitrary three-braids. Equivalently, set
\(x=c a^{-1}\). Up to conjugation, writing the image as a
product of powers of three-braid conjugates of \(x\) followed by
an element of the three-strand subgroup requires **at least four**
such powers.

To see the equivalence, replace each \(c^m\) by \(x^m a^m\)
and move all three-braid factors to the right, conjugating the
powers as they pass. Conversely expand each conjugate power, collect
the three-braid words between end powers and cycle the last piece
to the start. In particular any representative needs at least four
runs of each end generator with exponent nonzero modulo five.
The middle generator has the same lower bound. After removing
fifth powers, between successive middle runs all \(a,c\) letters
commute, so each gap needs at most one \(c\) run. With no middle
letters at all, combine the entire word in the commuting subgroup.

Here is a second certificate which proves the stronger result
directly. Keep the same generators and trace convention, but use
\[
                  y=110,\qquad P=\Phi_5(110)=147753211
\]
over \(\mathbb F_P\). Again the script checks primality,
the order of \(y\) and the matrix fifth powers. In the standard
three-dimensional block put \(H=\langle A,B\rangle,\ X=C A^{-1}\).
We obtain the following small sets by closure under the two generators.

* \(H\) has order 600. Writhe modulo five is determined by the
  determinant, and the script tracks this residue and inverses
  with every element. The subgroup \(H_0\) of residue zero has
  order 120.
* The orbit \(\mathcal X\) of \(X\) under \(H\)-conjugation has
  120 elements. Every one of these comes from a word folding to
  the identity.
* Conjugation by \(A\) splits \(H_0\) into ten singletons and
  22 orbits of size five.

Now the standard matrix in (3) has the form
\(U^m V^n W^l G\) for \(U,V,W\in\mathcal X,\ G\in H_0\)
and its folded matrix is just the upper left two-by-two block
of \(G\). We can take all three exponents nonzero modulo five.
Any nonzero residue splits into two nonzero residues, so shortenings
can be padded using identical neighboring conjugates. The empty
product is also \(X X X^3\). Cycling the first factor to the end
and moving \(G\) past it replaces \(U\) by \(GUG^{-1}\), still in
\(\mathcal X\). Thus only 24 cyclic triples of residues are needed.
Conjugate by \(H\) to make \(U=X\). Finally \(A\) centralizes
\(X\), so use just the 32 orbit representatives for \(G\),
allowing \(V,W\) to vary freely.

For each triple, the [exact check](../scripts/four-strand-fifth-triples.py)
pairs the entries of the matrices \(X^m V^n\) against the transposed
entries of \(W^l G\). The forbidden dot product in each column is
\[
                 \frac{(1-y)(-y)^{-3}-(s^2+s-1)-G_{11}-G_{22}}{s+1}.
\]
The denominator is invertible. No column attains its target.
The optional NumPy path uses signed 64-bit integers for the
matrix products, with every dot product at most \(9(P-1)^2<2^{63}\).
The standard-library path uses arbitrary-precision integers.
Both compute the same finite pairings.

Run either implementation with

```sh
python3 scripts/four-strand-fifth-triples.py
python3 -S scripts/four-strand-fifth-triples.py
```
