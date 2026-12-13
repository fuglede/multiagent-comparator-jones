# Arbitrary triple twists before a signed Coxeter word

Let \(a,b,c\) denote the successive generators of \(B_4\),
and \(A=(ab)^3,\ B=(bc)^3\). List braids in execution order.
Use any signed Coxeter word \(X\), meaning each of \(a,b,c\)
appears once, in any order and with either sign.

**Theorem (paper proof with a finite exact boundary certificate).**
If the closure of \(W X\) has Jones polynomial one, where \(W\)
is **any word** in \(A,B\) and their inverses, then the knot is
trivial. There are no restrictions on powers, including single
full twists. All these closures are knots since \(A,B\) are
pure and \(X\) permutes the four strands cyclically.

The proof gives reductions by braid identities and conjugation.
Any nonempty word surviving the reductions has the wrong extreme
degree for at least one of the two ends of the Jones trace
equation. This uses a different argument from the
[powered-letter length bound](four-strand-triple-shears.md),
where the shear separation needs a step of at least two.

## Braid reductions

Write \(K\) for the signed exponent sum of \(W\) in the two
letters \(A,B\). By [the four-strand writhe theorem](four-strand-fifth-axis.md),
\(w(X)+6K\in\{1,3,-1,-3\}\). We may mirror, reverse the word,
and exchange \(a,c\). Indeed mirror followed by taking inverses
reverses a word up to mirror and orientation changes of the
closure, and cyclic conjugation restores the order of the two
pieces. Conjugation by the half twist swaps \(a,c\). The same
operations preserve the set of allowable insertions, as
\((ba)^3=A,\ (cb)^3=B\).

Thus up to commuting \(a,c\) use the six representatives
\[
    abc,\quad a^{-1}bc,\quad ab^{-1}c,\quad acb,\quad
                       bac^{-1},\quad acb^{-1}.
\]
In fact put \(b\) in the middle or at one end. Up to the
symmetries the outside signs agree and we vary the relative
sign of \(b\), or they differ and we need just one choice.
For \(a^{-1}bc\) replace the closing piece by
\[
                         X'=a^{-1}bc B^{-1}
\]
and prepend \(B\) to \(W\). This preserves the closed braid
by cyclic conjugation, and changes \(K=0\) to \(K=1\).

Freely reduce \(W\), combining powers. The following two rules
can shorten it further.

1. For \(X=abc\) or \(X'\), one has \(X A=B X\).
   When \(W\) starts with \(A^h\) and ends with \(B^k\),
   cycle the first power past \(X\) and combine the two powers
   to \(B^{h+k}\).
2. For \(X=bac^{-1}\), write \(\tau\) for exchanging \(a,c\).
   Then
   \[
         B X A^{-1}=b^2\tau(X)b^{-2},\qquad
         A^{-1}X B=b^{-2}\tau(X)b^2 .
   \]
   Thus if the first and last powers are \(A^{-1},B\) or
   \(B,A^{-1}\), rotate the first across the closure and
   apply the identity. The powers of \(b\) disappear by
   conjugation since \(b\) commutes with both triple twists.
   Apply \(\tau\) to return to the same closing piece, swapping
   the two letters in the shortened word.

The [certificate](../scripts/four-strand-triple-coxeter.py)
checks the displayed identities by Artin's faithful action on
the free group, using the fifth, fixed meridian equal to the
inverse product of the other four. The first four meridians
are free generators.

Both rules preserve \(K\) and strictly reduce the number of
powers. If none remain then the closing piece is an original
signed Coxeter word, hence unknotted by successive cyclic
destabilization. The modified piece requires \(K=1\), so
cannot occur alone. With just one power, the writhe test leaves
only a power \(-1\) preceding \(abc\) or \(acb\), or a power
\(1\) preceding \(X'\). For \(abc\), (1) below fails for
both negative powers, as checked by the certificate. For
\(acb\), the same failure follows by a direct check below.
For \(X'\), both positive choices give a conjugate of
\(a^{-1}bc\) by the first rule and cycling.

## The closing matrix

Use \(q=A_{\rm bracket}^{-2},\ t=q^2,\ D=1+t+t^{-1}\),
\(\delta=-q-q^{-1}\) and the [one-pair block](four-strand-triple-shears.md#the-two-shears)
on \(e_1,e_2,e_3\) with tridiagonal form \(G\). Continue to
use \(X\) for the closing piece after the possible modification,
and also for its three-dimensional matrix. Let \(T\) be
the necessary full three-dimensional trace
\[
 T=\frac{(1+t)t^{-(w(X)+6K+1)/2}-(s^2+s-1)-t^{3K}U_X}{D},
       \qquad s=t+t^{-1},                                        \tag{1}
\]
where \(U_X\) is the two-dimensional folded trace of \(X\).
Indeed the folded triple twists act by \(t^3\).

Both \(A,B\) preserve the plane \(E=e_2^\perp\) and act by
\(q^6\) on \(e_2\). Removing that line's contribution to (1)
and scaling the \(E\)-matrices for a power \(k\) by \(q^{-3k}\)
gives the target
\[
       P=q^{-3K}T-q^{3K}e_2^t G X e_2/\delta .                    \tag{2}
\]
Use the two bases of \(E\) with columns
\[
   \xi_i,\quad (D\xi_{1-i}-\xi_i)/\sqrt{D^2-1},\qquad
   \xi_0=(1,-\delta,D)^t,\quad \xi_1=(D,-\delta,1)^t ,
\]
where indices \(0,1\) denote \(A,B\). Each basis is orthogonal
with common squared length \(\delta D(D-1)\) for the bilinear
form. The scaled power in its own basis is
\(\operatorname{diag}(q^{-3k},q^{3k})\). Between successive
bases the transition is
\[
     \frac1D\begin{pmatrix}1&\sqrt{D^2-1}\\
                             \sqrt{D^2-1}&-1\end{pmatrix}.
\]
Call the two growth degrees of a nonzero entry its degrees
in \(q\) at infinity and in \(q^{-1}\) at zero. At both ends
the transition weight is \(-2\) for equal states and zero for
different states.

Let \(i,j\) be the labels of the first and last powers.
The closing matrix \(C\) is the compression of \(X\) from the
\(j\)-basis to the \(i\)-basis. Put
\(v_{i0}=\xi_i,\ v_{i1}=D\xi_{1-i}-\xi_i\). Then
\[
     C_{uv}=\frac{v_{iu}^t G X v_{jv}}
       {\delta D(D-1)(\sqrt{D^2-1})^{u+v}} .                     \tag{3}
\]
Only its four pairs of degrees are needed. Subtract
\(5+2u+2v\) from the numerator degrees. All four entries are
nonzero in the cases left after rule 1.

## Why a fixed boundary check suffices

Let \(r\ge2\) be the number of powers. In expanding the trace,
choose states 0 or 1 at each power. The larger diagonal degree
is \(3|k|\), attained at state 0 for negative \(k\) and state 1
for positive \(k\) at infinity, with the opposite preference at
zero. A change at an interior vertex from its preferred state
loses \(6|k|\) and gains at most two at each of its two
incident edges. Thus **every maximizing path is preferred at
all interior vertices**, even with the two end states fixed.
This is the same local inequality as for the
[two-circle open paths](jones-two-triple-twists.md#unique-extreme-paths).

Write \(x,y\) for the first and last preferred states at infinity,
\(e=0,1\) for the end of the variable being tested, and \(u,v\)
for the two endpoint flips away from their preferences there.
Put \(d_e(i',j')\) for the corresponding degree of (3).
Use addition modulo two on state indices, denoted \(\oplus\).

For \(r\ge3\), setting \(M=\sum|k|\), and \(s\) the number
of sign changes between successive powers, the four possible
maximal degrees are
\[
  3M-2(r-1-s)
     +d_e(x\oplus e\oplus u,y\oplus e\oplus v)-l u-h v.           \tag{4}
\]
Here \(l=6|k_1|-2\) if the first two powers have the same sign,
and \(6|k_1|+2\) otherwise. Use the same rule for \(h\) at the
other end. These costs are the same at zero and infinity.
Since the spread of the four degrees at a given end is less
than 14 by (3), a cost of 14 or larger precludes that flip.
It suffices to test the costs \(4,8,10,14\), using 14 for
the last range.

Both signs occur since \(|K|\le1\), so \(s\ge1+[x=y]\).
Also \(r\ge3+[i\ne j]\), with \(r\) odd precisely for equal
labels, and \(M\ge r\) with \(M\equiv K\bmod2\). Thus the
initial term in (4) is at least
\[
     3+[i\ne j]+4+2[x=y]+3[\, [i=j]\ne |K|\,].                    \tag{5}
\]
The only omitted boundary patterns, besides rule 1, are
\(X=bac^{-1}, i\ne j,(x,y)=(i,j),l=h=4\), where rule 2 applies.
For every tested pattern one end has a **unique** maximal
choice of \(u,v\), with degree strictly larger than the
corresponding degree of (2) even using (5). The actual
increase over (5) is common to all four entries and cannot
alter uniqueness. Consequently the trace cannot equal (2).

For \(r=2\) the labels and signs are both opposite. Let
\(a_1,a_2\) be the magnitudes, determined by their minimum
\(h\) and the signed total \(K\). Use
\[
  3(a_1+a_2)+d_e(x\oplus e\oplus u,y\oplus e\oplus v)
               -6(a_1u+a_2v)-2[u\ne v]
\]
in place of (4). Check \(h=1\) unless rule 2 applies.
At \(h=2\) require the **unflipped** path to give the strict
maximum at the witnessing end. This condition continues to
hold as \(h\) increases, since all flip penalties increase and
the unflipped degree grows. These checks cover all possibilities.

## Reproducing the certificate

Run

~~~sh
python3 -S scripts/four-strand-triple-coxeter.py
~~~

For each row the table shows the two degrees of (2), and
the minimum excess at a witnessing end for two and for at
least three powers. The script constructs (3) directly from
the one-pair matrices and checks the four entries in (4)
after applying the lower bound (5). It also checks the braid
identities and the two one-power exclusions for each of
\(abc,acb\). In the \(acb\) case both actual traces are
\(1-q^2-q^{-4}\), against target \(-q^{-2}\) in (1).

| Closing word | \(K\) | Target degrees | Two | Three or more |
|---|---:|---:|---:|---:|
| \(abc\) | 0 | \(2,-4\) | 6 | 8 |
| \(abc\) | −1 | \(1,1\) | 10 | 6 |
| \(X'\) | 1 | \(-1,5\) | 6 | 4 |
| \(ab^{-1}c\) | 0 | \(2,-2\) | 6 | 8 |
| \(acb\) | 0 | \(2,-4\) | 6 | 8 |
| \(acb\) | −1 | \(1,1\) | 10 | 6 |
| \(bac^{-1}\) | 0 | \(2,2\) | 6 | 2 |
| \(acb^{-1}\) | 0 | \(2,-4\) | 6 | 8 |

Thus after all braid reductions a Jones-one knot has only
one of the trivial closures already identified. The table
is a finite calculation in the proof, with no bound on
the braid length.
