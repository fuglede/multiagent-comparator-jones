# Several repeated braid pieces, with no commutativity assumption

Fix \(N\ge2\) strands and a family
\[
           b(k)=u_0 b_1^k u_1\cdots b_s^k u_s,\qquad k\in\mathbb Z,   \tag{1}
\]
where \(s\ge1\). The words and the sizes of their crossings are
unrestricted. Affine exponents with different slopes can be
absorbed in this notation. Take \(P\) to be the least common
multiple of the orders of the permutations of \(b_1,\ldots,b_s\).
On one residue \(k=k_0+Pz\), suppose the closure is a knot for
one, hence every, \(z\).

**Results (paper proofs).**

1. Put \(d_j=\binom Nj-\binom N{j-1}\). If Jones one holds for
   \(1+\sum_{j=0}^{\lfloor N/2\rfloor} d_j^s\) **distinct** values
   of \(z\), it holds for every integer \(z\). The exceptional set
   is therefore a union of whole residue classes and a bounded
   finite set. No restriction on the spacing of the tests is needed.
2. There is an explicit integer \(D\) below, using just signed
   crossing counts and permutations, such that \(D\ne0\) reduces
   the bound on the number of unit-Jones values to **two**.
   In particular this holds if the linking numbers in the pure
   braids \(b_i^P\) are all nonnegative or all nonpositive, with
   at least one nonzero entry across the whole family. Zero
   linkings and arbitrary crossings of either sign in the fixed
   pieces are allowed. The bound is sharp. On two strands
   \(\sigma_1^{2z+1}\) gives unknots at \(z=-1,0\).
3. There is a second test on the linking data, using all
   derivatives, that can rule out an entire residue class of
   successes even when \(D=0\). Here ruling out an entire class
   means that at least one exponent must fail, so the first
   result bounds the number that can pass.

For example, the second result applies at any width to a full
twist family \(F^z u\), or to simultaneous insertions of any
number of positive powers of full twists on overlapping sets
of strands. At width five there is a stronger
[uniqueness result for a single full twist](five-strand-full-twist.md).

## Interpolation at the identity

On the residue under consideration move all fixed pieces to the
right by conjugation. This gives
\[
                       a_1^z \cdots a_s^z b_0 ,
\]
where \(b_0=b(k_0)\), and \(a_i\) is \(b_i^P\) conjugated by
the fixed prefix through \(u_{i-1}\) (including each previous
\(b_j^{k_0}\)). In particular \(a_i\) is pure. Write
\(W=\sum w(a_i)\).

Use the [block formula](jones-powers-blocks.md). In block \(j\)
the dependence on \(z\) comes from applying a fixed linear
functional to the \(z\)-th power of
\[
       X_j=M_j(a_1)\otimes M_j(a_2)\otimes\cdots\otimes M_j(a_s).
\]
On a simple tensor the functional multiplies the factors **in
order**, appends \(M_j(b_0)\), takes the trace, and multiplies by
\([N+1-2j]\). This extends linearly by multilinearity. Include
one scalar block \(q^{-W}\) with multiplier
\(-[2]q^{-w(b_0)}\). Thus the vanishing test is \(\ell(X^z)=0\)
for a direct sum matrix \(X\) of the stated dimension \(R\).
Importantly \(X(1)=I\).

For any \(R\) distinct integers \(z_i\), the powers \(X^{z_i}\)
span all powers over \(\mathbb Q(q)\). To prove this, divide
\(Y^{z_i}\) by the characteristic polynomial in the Laurent
polynomial algebra in \(Y\). The remainders in degrees
\(0,\ldots,R-1\) are regular at \(q=1\), also for negative
exponents since the constant term is a unit there.
At 1 they are the remainders modulo \((Y-1)^R\), with coefficients
\(\binom{z_i}{h}\) in the basis \((Y-1)^h\). This is an invertible
evaluation matrix since the binomial polynomials have successive
degrees \(0,\ldots,R-1\) and nonzero leading coefficients.
The remainders thus form a basis before specialization as well.
Substitution of \(X\) and Cayley–Hamilton prove the claim, even
with repeated eigenvalues. Apply \(\ell\) to finish.

## An integer for the quadratic term

Let \(C\) be the permutation of \(b_0\). For each unordered pair
of strands, write \(e\) for the corresponding transposition and
\(l_{ie}\) for its linking number in \(a_i\). Equivalently relabel
the pairs of \(b_i^P\) by the prefix permutation. Define
\[
   B(e,f)={\bf1}\{efC\ \text{is an }N\text{-cycle}\},
   \qquad
   D=\sum_i\sum_{e,f} l_{ie}l_{if} B(e,f)
        +2\sum_{i<j}\sum_{e,f}l_{ie}l_{jf} B(e,f).                    \tag{2}
\]
The inner sums use ordered pairs, including \(e=f\). For
noncommuting pieces one must keep the indicated order.

If \(V_z(t)\) is the normalized Jones polynomial on this residue,
then
\[
        \left.\frac{d^2}{dx^2}V_z(e^x)\right|_{x=0}
             \quad\text{is a polynomial in }z
                    \text{ with quadratic coefficient } -3D.        \tag{3}
\]
Thus three distinct \(z\)'s with \(V_z=1\) force \(D=0\).
Under the common sign condition every summand in (2) is
nonnegative, and \(B(e,e)=1\) gives
\(D\ge\sum_{i,e} l_{ie}^2>0\).

## The limiting trace on subsets

Here is a calculation of the highest possible coefficient in
**every** derivative. It includes a proof of (3).
In the permutation representation on all \(2^N\) subsets let
\(P_g\) denote the permutation matrix of \(g\). Put
\[
              L=\sum_{i,e}l_{ie}=W/2,\qquad
              H_i=\sum_e l_{ie}(I-P_e).
\]
The \(k\)-th logarithmic derivative at 1 of \(V_z\) is polynomial
in \(z\) of degree at most \(k\). Its coefficient of \(z^k\)
is the \(k\)-th derivative at zero of
\[
        G(x)=\tfrac12 e^{Lx}
            \operatorname{tr}\big(e^{xH_1}\cdots e^{xH_s}P_C\big).     \tag{4}
\]

Indeed the matrix \(M_j(a_i)\) at \(t=e^x\) has form
\(I+xH_{ij}+O(x^2)\), where \(H_{ij}\) uses the same combination
of transpositions in block \(j\), by the
[derivative formula](jones-power-linking.md#computing-the-derivative).
The binomial expansion of its \(z\)-th power proves the degree
bound. Keeping the highest possible degree in \(z\) at each order
replaces that factor by \(\exp(xH_{ij})\), since the top term
of \(\binom zk\) is \(z^k/k!\). For the writhe factor we get
\(e^{Lx}\). All other factors are evaluated at 1, giving weights
\((N+1-2j)/2\) and the permutation \(C\). The representation on
all subsets has character \(\sum_j(N+1-2j)\chi_j\) by the
[subset character calculation](jones-powers-blocks.md#the-cycle-traces-at-1),
including the complementary sizes. The same trace identity
holds on the group algebra by linearity, giving (4).

The trace of \(P_g\) is \(2^{\#\text{cycles}(g)}\), since each
fixed subset is a union of cycles. In particular
\[
 \operatorname{tr}P_C=2,\qquad
 \operatorname{tr}((I-P_e)P_C)=-2,\qquad
 \operatorname{tr}((I-P_e)(I-P_f)P_C)=2-6B(e,f).
\]
A transposition splits the single cycle and a second one either
joins or splits. In (4) the derivatives of the inner trace at
zero are consequently \(2,-2L,2L^2-6D\) in orders zero through
two, and \(G''(0)=-3D\).

If every exponent works, then \(G=1\) by the Taylor series.
The \(H_i\) are real symmetric, so a necessary condition is
that \(-L\) be a sum of one eigenvalue of each \(H_i\).
Expand the exponentials by their orthogonal spectral projectors
and use linear independence of exponentials. More precisely,
the traces of the ordered products of projectors followed by
\(P_C\), grouped by the sum of eigenvalues, must total two at
\(-L\) and zero at all other values. This uses only linking
numbers and the final cycle. It remains meaningful with mixed
signs and uses no Jones polynomial evaluation.
