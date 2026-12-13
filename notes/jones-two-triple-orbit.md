# Deciding all zeros and the projective stabilizer for two circles

Let \(A,B\) be two arbitrary triple circles on the six-ended
sphere. Give a rational tangle \(X\) by any boundary word on a
crossingless matching. Use the same letters for the full twists.
Write products as operators, input on the right. We consider
**all words** in the two twists with arbitrary integer powers.
As in the [two-circle theorem](jones-two-triple-twists.md), a
zero at \(i\) means \(\pi_i(X)=0\), the vanishing of the straight
coefficient in that cut.

**Theorem (paper proof).** Suppose the two generic through lines
are distinct. Exactly one of these alternatives holds.

1. \(X\) has both zeros. Every word preserves the bracket ray
   and has both zeros on its output.
2. No word produces a zero at either cut. The projective bracket
   stabilizer of \(X\) in these words is trivial.
3. There is a unique cut \(i\) and a unique shortest word \(U\)
   such that the complete list producing a zero is \(i^j U\)
   for \(j\in\mathbb Z\), all at \(i\). The projective bracket
   stabilizer is precisely \(U^{-1}\langle i\rangle U\).

There is a direct descent to decide which case holds and recover
\(U\). It takes a number of steps bounded in terms of **input
degrees**. It needs no initial cap, and no search over words.

In particular projective collisions in the orbit are decided
geometrically by at most two [face rank tests](jones-periodic-face-rank.md).
In case 3 test \(UX\) at \(i\). If its rank is two its cap
disk makes the generator preserve \(X\) geometrically. If the
rank is three the [one-coefficient construction](jones-zero-through.md)
gives counterexamples to unknot detection, including on an
ordinary three-bridge sphere. In case 1 apply this to the two
original cuts. Equality of bracket rays for any two outputs
amounts to their relative word belonging to the stabilizer.

When the lines coincide, both projections agree. Both zeros hold
for every word or no zero ever occurs, according to the original
coefficient. The stabilizer is all words in the former case and
all words of total exponent zero in the latter. We make **no**
claim that exponent-zero words in this coincident case must
preserve the geometric tangle.

## Why a projective stabilizer produces a zero

Use the [normalization and notation](jones-two-triple-twists.md#a-two-dimensional-calculation)
\(P_i=p_i\pi_i\), \(L_i(k)=1+(t^{-3k}-1)P_i\),
\(t=q^2,\ S=t+t^{-1},\ D=1+S\). Write \(W\) for the normalized
product and \(K_A,K_B\) for the exponent sums. Suppose \(WX=fX\).

First \(f=1\). Each \(L_i(k)\) and its inverse are Laurent
in \(q\), since \(DP_i\) is Laurent and \(D\) divides
\(t^{-3k}-1\). The coordinates of a rational tangle generate
the unit ideal by invertibility of each crossing over the
Laurent ring, hence \(f\) is a signed monomial. It has value
one at \(q=1\). Differentiating there shows
\[
           f'(1)X(1)=-6(K_A P_A(1)+K_B P_B(1))X(1).              \tag{1}
\]
The vector \(X(1)\) is outside the span of the two lines at one.
Indeed it has squared norm four by cancellation, and
\(u=\pi_A(X)(1), v=\pi_B(X)(1)\) are in \(\{0,\pm1\}\) by
the permutation calculation. For coincident lines at one its
projection has squared norm at most two. Otherwise the overlap
\(h(1)=\pm1/3\), and the squared norm of its projection is
\[
              \frac{2(u^2+v^2-2h(1)uv)}{1-h(1)^2}
                  \in\{0,9/4,3,6\}.
\]
Neither case permits membership. Thus \(f'(1)=0\), as claimed.
This also proves the stabilizer statement for coincident generic
lines directly by applying their common projector.

For distinct generic lines take the nondegenerate plane
\(E=\langle p_A,p_B\rangle\) with \(H=h\bar h\ne1\),
\(h=\pi_A(p_B)\). If \(X\) is not killed by both projections
it has a nonzero component on \(E\). Then \(W|_E\) must have
eigenvalue one. We show that
\[
              \det(1-W|_E)=0\quad\Longrightarrow\quad K_A K_B=0.  \tag{2}
\]
This holds even when the two lines coalesce at \(q=1\).

In fact expand \(1+\det W|_E-\operatorname{tr} W|_E\) by choosing
subsets of the factors \(z_j=t^{-3k_j}-1\).
The constant vanishes. For a nonempty choice the coefficient
is one minus the trace of the corresponding cyclic product of
rank-one projections. It is zero on a single label, and
\(1-H^b\) for two labels with \(2b\) cyclic changes. This
follows by contracting adjacent covectors against vectors.
After division by \(1-H\) every coefficient is regular at one.
Each pair of different labels has quotient coefficient one,
and larger choices vanish to at least third order after the
\(z_j\)'s are included. Thus
\[
         \frac{\det(1-W|_E)}{1-H}
           =9 K_A K_B(t-1)^2+O((t-1)^3),
\]
proving (2).

If \(K_A=0\), the trace on \(E\) must be \(1+t^{-3K_B}\).
Its leading weight after determinant normalization is
\(3|K_B|\). This is impossible for a cyclic reduction containing
both labels by [inequality (4)](jones-two-triple-twists.md#unique-extreme-paths).
The same applies with the labels exchanged. Consequently every
nonidentity stabilizing word is conjugate to a power of one
letter. A conjugate \(U^{-1}i^j U\), \(j\ne0\), fixes \(X\)
precisely when \(UX\) has a zero at \(i\).

Once there is one zero, the [open entry argument](jones-two-triple-twists.md#open-entries-and-mixed-orientations)
shows that further words can only give a zero at that same cut
and only on powers of that letter. Both zeros cannot arise from
an input with just one or neither since the common kernel is
fixed pointwise by every word and its inverse. This proves the
trichotomy, including uniqueness by removing any final power
of \(i\).

## Recovering the only possible word

For distinct lines put \(N=Dh\), \(c^2=H,\ s^2=1-H\),
\(d=\deg_t H,\ e=\deg_t(1-H)\), \(m=\max(0,d,e)\).
In the two eigenbases the coordinates of the \(E\)-component
are, with \(u=\pi_A(X),\ v=\pi_B(X)\) now functions of \(q\),
\[
 \begin{split}
   A &: \left(u,\ \frac{h}{c}\frac{Dv-\bar N u}{Ds}\right),\\
   B &: \left(\frac{h}{c}v,\ \frac{Du-Nv}{Ds}\right).
 \end{split}                                                     \tag{3}
\]
Indeed the second line vector in the plane construction is
scaled by \(c/h\), so its coordinate functional is scaled by
\(h/c\). The change in either direction is the matrix
\(\left(\begin{smallmatrix}c&s\\s&-c\end{smallmatrix}\right)\).
The growth degrees of \(c,s\) in \(q\) at infinity are \(d,e\),
and the same in \(1/q\) at zero. Recall \(|d-e|\le2\).

For each basis use the difference of the two coordinate degrees,
first minus second, at each end. Denote these gaps by
\(g_i^+,g_i^-\). Handle a zero coordinate separately. For
height take the largest degree among all four coordinates
at infinity plus the largest at zero, ignoring zero entries.
The height is unaffected by common monomials, and nonnegative
since one of \(u,v\) is a nonzero Laurent polynomial and
\(h/c\) has opposite growth degrees at the two ends.

Start conceptually at a tangle with a zero at one cut. Any
nonempty reduced word without an initial power at that cut
first uses the other basis. Both gaps there have absolute
value at most two, by the transition matrix. Applying \(i^k\)
changes the gaps in its own basis by \(-6k,+6k\) respectively.
Thus both new absolute values are at least four. In switching
bases the larger coordinate strictly dominates the smaller
in both sums, by \(|d-e|\le2\). The new gaps are again at
most two in absolute value. No entry vanishes. This repeats
at every step.

Therefore, starting at the supplied tangle with no zero, if
either second coordinate in (3) vanishes there can be no
solution. Otherwise there is at most one possible next move
\(i^k\) **toward** a zero. It must satisfy
\[
            k\ne0,\qquad |g_i^+-6k|\le2,\quad |g_i^-+6k|\le2.     \tag{4}
\]
The spacing six gives uniqueness on each basis, and a gap
of at least four on one makes the other basis ineligible.
If no move works stop with no solution. To apply a move at
\(A\), use
\[
       (u,v)\mapsto
       (q^{-6k}u,\ v+\bar N ((q^{-6k}-1)/D)u)
\]
and exchange labels and conjugate \(N\) at \(B\). These are
Laurent operations.

Each such move decreases height by at least \(2|k|\).
Indeed consider the inverse direction, from two small gaps.
Use determinant normalization, which shifts degrees oppositely
and leaves height unchanged. In the acting basis the larger
degree at each end increases by at least \(3|k|-2\ge |k|\).
Before this increase the maximum over both bases exceeds the
acting maximum by at most \(m\). Afterwards it exceeds it by
exactly \(m\), by strict domination in the basis switch. This
proves descent even for a move that ultimately fails. It bounds
the total absolute exponent used by half the original height.
Reaching a zero gives the shortest word since the final move
could not have made a zero in its own first coordinate.

## Example and checks

The [checker](../scripts/jones-two-triple-orbit.py) starts from
matching 11 by default. Give the two circle preparations followed
by the input tangle, all as signed boundary words in execution
order. It returns twist powers in execution order too.

~~~sh
python3 -S scripts/jones-two-triple-orbit.py '[]' '[2,4,3]' '[2,4,3,1,2,1,2,1,2,-3,-4,-2]' --face
python3 -S scripts/jones-two-triple-orbit.py --self-test
~~~

Here the answer is one inverse \(B\) twist, then any \(A\)
power. The face rank is two at the resulting cut. The optional
face check expands the returned word for a free group calculation,
which can grow with the word. The degree descent itself keeps
only the two Laurent coefficients and fixed transition data.
The tests also recover longer signed preparations from their
tangle vectors and check cases with no solution.
