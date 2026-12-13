# Returning to a fixed triple and a normally generating free subgroup

On a three-bridge sphere for the unknot, fix one circle
\(F\) enclosing three ends. Use a collection of further triple
circles \(E_i\). A circle also denotes a positive full twist
about it. The following test allows unboundedly many different
circles and imposes no sign condition.

A consequence for the [Torelli normal form](jones-torelli.md)
is that **there is a countably generated free subgroup whose
normal closure is the entire five-strand braid Torelli group
modulo the squared full twist, and every nonidentity element of
this subgroup gives Jones different from one** on the standard
bridge closure. In fact one Jones derivative detects every
nonempty reduced word in its displayed generators. The normal
closure statement does not extend the detection result to all
its conjugates, since conjugation can change the bridge closure.

## Test and constants

Use two rational tangles \(M,Z\) giving the unknot. With \(M\)
as input and \(Z\) on the closing side use the
[through projectors](jones-two-triple-twists.md#a-two-dimensional-calculation)
\(P_i=p_i\pi_i\), including label \(0\) for \(F\).
Put \(q=A_{\rm bracket}^{-2},\ t=q^2,\ D=1+t+t^{-1}\),
\(\zeta=e^{2\pi i/3},\ \epsilon=\zeta^2-\zeta\). Evaluate at
\(q=\zeta\) and set
\[
  w_i=(Dp_i)(\zeta),\quad u_i=\pi_i(M),\quad v_i=\pi_i(Z),\quad
  N_{ij}=\pi_i(w_j),\qquad \gamma=\langle Z,M\rangle .
\]
Thus \(N_{ii}=0,\ N_{ij}=\bar N_{ji}\), and \(|\gamma|=1\).
All coordinates use the convention omitting crossing phases.
The \(u_i,v_i,N_{ij}\) are Eisenstein integers.

Assume \(u_0 v_0\ne0\) and \(N_{i0}\ne0\) for each other
circle. For example take a coherent \(F\), meaning three like
orientations, and any mixed \(E_i\). This works by the
[calculation at one](jones-periodic-triple-twists.md#at-one-and-at-every-prime)
and \(\Phi_3(1)=3\), since the partitions of \(F,E_i\) differ
and all three strings cross the \(F\) cut on either side.
Choose \(H\ge0\) bounding
\[
 \frac1{\sqrt3}\left|\frac{u_i}{u_0 N_{i0}}\right|,\qquad
 \frac1{\sqrt3}\left|\frac{v_i}{v_0 N_{i0}}\right|,\qquad
 \frac1{\sqrt3}\left|\frac{N_{ij}}{N_{i0}N_{0j}}\right|          \tag{1}
\]
for all \(i,j\ne0\). For any finite collection this is automatic.

**Theorem (paper proof, scalar inequalities checked in Lean).**
Apply in execution order
\[
   F^{a_0}, E_{i_1}^{b_1}, F^{a_1}, \ldots,
                     E_{i_n}^{b_n}, F^{a_n},\qquad n\ge1 .
\]
If all \(b_j\ne0\) and each \(a_j\) satisfies
\[
                  |a_j|\ge4,\qquad 7|a_j|\ge16+36H,              \tag{2}
\]
the knot polynomial is different from one. More precisely, with
\(\partial=t\,d/dt\),
\[
 \left|\partial V(\zeta^2)\right|
           \ \ge\ \frac38\,2^n\prod_{j=0}^n|a_j|
                                      \prod_{j=1}^n|b_j| .        \tag{3}
\]
The labels \(i_j\) can repeat. The threshold is independent of
the number of returns and of every intervening exponent.

## Proof by tracking one coordinate

At this cube root the normalized action of \(k\) full twists
is \(x\mapsto x+k\epsilon w_i\pi_i(x)\), as in the
[two-circle length calculation](jones-two-triple-length.md#from-the-first-variation-to-two-shears).
The writhe phase \(t^{6k\eta_i}\), for \(\eta_i\) the coherence
indicator, is one here. If \(x_j\) is the state before a
syllable with label \(i\) and exponent \(k\), its contribution
to the Euler derivative is
\[
                 6 k\eta_i+3k\bar v_i\pi_i(x_j)/\gamma .          \tag{4}
\]
Indeed telescope the product minus identity, applying the
preceding part to \(M\), then pairing each increment with the
original \(Z\). Before specialization this pairs the projection
by \((t+t^{-1})\bar v_i\pi_i(x_j)\) and its multiplier
\(t^{-3k}-1\) vanishes simply. This proof works for any number
of labels. It preserves the order information through \(x_j\).

Let \(z_j\) be the through coordinate at \(F\) before \(F^{a_j}\).
In particular \(z_0=u_0\). For \(i=i_{j+1}\) let \(y\) be the
through coordinate just before \(E_i^{b_{j+1}}\), divided by
\(\epsilon N_{i0}\). Directly summing the earlier increments,
\[
 \begin{split}
 y &=
 \frac{u_i}{\epsilon N_{i0}}+
 \sum_{l=0}^{j} a_l z_l+
 \sum_{l=1}^{j}\frac{N_{i,i_l}}{\epsilon N_{i0}N_{0,i_l}}
                                (z_l-z_{l-1}),\\
 z_{j+1}&=z_j-3 b_{j+1}|N_{i0}|^2 y .
 \end{split}                                                     \tag{5}
\]
At step \(j\) use the nonnegative scalars
\[
 Z_j=|z_j|,\quad X_j=\sum_{l<j}|a_l z_l|,\quad
 T_j=|z_0|+\sum_{l=1}^{j}|z_l-z_{l-1}|,\quad
 L_j=\sum_{l<j}(|a_l|+|b_{l+1}|).
\]
The invariants are
\[
         Z_j\ge1,\quad 7X_j\le4Z_j,\quad 7T_j\le9Z_j,\quad
                                4L_j\le3Z_j.                     \tag{6}
\]
These hold initially. Put \(a=|a_j|, b=|b_{j+1}|\). By (2),(6)
the error \(X_j+HT_j\le a Z_j/4\). Then (5) gives
\[
   |y|\ge 3a Z_j/4,\qquad Z_{j+1}\ge 3b|y|-Z_j\ge2ab Z_j.
\]
To propagate (6) use \(X_{j+1}=X_j+a Z_j\),
\(T_{j+1}\le T_j+Z_j+Z_{j+1}\), \(L_{j+1}=L_j+a+b\),
and \(a\ge4,\ b\ge1\). For example
\(3+4a+4b\le6ab\) bounds \(4L_{j+1}/Z_j\).

For the last return put \(a=|a_n|\). In (4) the sum of the
through contributions, divided by \(3\bar v_0/\gamma\), is
\[
       \sum_{l=0}^n a_l z_l+
       \sum_{l=1}^n\frac{\bar v_{i_l}}{\epsilon\bar v_0 N_{0,i_l}}
                               (z_l-z_{l-1}).
\]
It differs from \(a_n z_n\) by at most \(X_n+HT_n\le a Z_n/4\).
The coherence terms contribute at most \(6(L_n+a)\) to the
unscaled derivative. Using \(|v_0|\ge1,\ Z_n\ge8\), we obtain
\[
        |\partial V|\ge 9a Z_n/4-6(L_n+a)\ge 3a Z_n/8 .
\]
This proves (3). The [Lean module](../Proofs/JonesTripleReturns.lean)
checks (6), the growth step and this closing bound over an
arbitrary linearly ordered commutative ring, taking the scalar
triangle inequalities from (5) and the closing pairing as inputs.
The Jones specialization is a paper proof.

## A normally generating free subgroup

Use the standard matchings
\(M=(12)(34)(56),\ Z=(16)(23)(45)\) with the sixth point fixed.
Let \(G=BI_5/\langle\Delta_5^4\rangle\), removing the square of
the central full twist. This quotient acts on the bridge sphere
since the five-point circle encloses just one complementary
point. By [Brendle–Margalit–Putman, Theorem C](https://arxiv.org/pdf/1211.4018#page=3)
the group \(G\) is generated by squares of full twists on triples.
List those generators as \(C_1^2,C_2^2,\ldots\), allowing any
choice of one representative for each conjugacy class in \(G\)
or even repetitions.

**Claim.** There are \(g_j\in G\) such that the elements
\(g_j^{-1} C_j^2 g_j\) freely generate a subgroup, every
nonidentity element of which gives a knot satisfying (3) for
some \(n\ge1\). Their normal closure **in \(G\)** is all of \(G\).

To construct them specify a circle by the preparatory braid
which brings its ends to 123, with signed indices read in
execution order. Use the three circles
\[
             F=(2,4,3),\qquad R=(),\qquad T=(3).
\]
Here \(F\) is coherent, selecting \(1,3,5\). The through
coefficients of \(M,Z\) at \(F\) are \(q^3,q^5\), and at
\(R,T\) are respectively \((0,0),(0,q)\). The squared
magnitudes of \(N_{R0},N_{T0},N_{RT}\) are \(1,4,1\), by
the matching rule. Thus the quantities (1) with \(R,T\) are
at most \(1/\sqrt{12}\), **strictly** below \(1/\sqrt3\).

For each \(C_j\), choose \(P=R\) or \(T\) with partition
different from that of \(C_j\). Hence \(N_{C_j P}\ne0\).
First conjugate \(C_j\) by an even power \(P^k\), obtaining
\(E_j=P^{-k}C_j P^k\) in composition order. At the cube root
the through covector and vector can be taken to be
\[
       \pi_{E_j}=\pi_{C_j}+k\epsilon N_{C_jP}\pi_P,\qquad
       w_{E_j}= w_{C_j}-k\epsilon N_{PC_j}w_P .
\]
This follows from the rank-one action and its inverse. Any
opposite scalar phases cancel in the following ratios.
As \(k\) tends to infinity through even integers,
\[
   \left(\frac{\pi_{E_j}}{N_{E_j0}},\frac{w_{E_j}}{N_{0E_j}}\right)
      \longrightarrow
   \left(\frac{\pi_P}{N_{P0}},\frac{w_P}{N_{0P}}\right).
\]
Both limiting denominators are nonzero. The three bounds in
(1) are continuous functions of one or two such normalized
pairs. By the strict margin at the two limit pairs, choose
neighborhoods of them so **all** pairs of points in their
union satisfy (1) with \(H=1/\sqrt3\). Choose \(k\) separately
for every \(j\) to reach this fixed union. This makes the
bound uniform even on an infinite list.

Now take as generators
\[
                              F^{-6j}E_j^2 F^{6j}.
\]
All conjugations used even powers and so lie in \(G\).
In a nonempty reduced word, after combining powers of the
same generator, the intervening \(F\) exponents are six
times differences of consecutive distinct positive indices.
The end exponents are signed multiples of six with nonzero
indices as well. Condition (2) holds with minimum magnitude
six. Thus (3) proves detection. A relation in \(G\) would
give the original unknot, proving freeness. Each generator
is \(G\)-conjugate to the corresponding \(C_j^2\), giving
normal generation.

This produces determinant-one knots by the Torelli form.
It does not prove that the subgroup itself is all of \(G\).
For instance \(R^2\) preserves the input matching and is
nonidentity in \(G\) (its generic two-channel eigenvalue ratio
is nonconstant), so it cannot be in the subgroup.

## Checks

The [checker](../scripts/jones-triple-returns.py) computes the
smallest integer threshold from (1),(2). Its optional word
is a list of pairs of a circle index (zero for the fixed one)
and a full twist count in execution order. It also computes
(4) exactly in the basis \(1,\zeta\) even outside the theorem.

~~~sh
python3 -S scripts/jones-triple-returns.py '[[],[3],[3,2,4,3],[3,2,4,-3],[2,3],[4,3]]' --word '[[0,6],[1,1],[0,-6]]'
python3 -S scripts/jones-triple-returns.py --self-test
~~~

For this six-circle collection and the default \(F\), the
threshold is six and the given knot has derivative \(324\zeta\).
The self-test compares to direct Laurent calculations on four
fixed small examples. Outside those tests no power is expanded.
