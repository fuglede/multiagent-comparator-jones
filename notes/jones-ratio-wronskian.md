# Splitting powers with zeros and poles

The [earlier Wronskian lemma](jones-power-wronskian.md) assumed
Laurent units, as supplied by invertible braid matrices. Here the
functions need only be **nonzero**. This matters for
[repeated tangles](jones-periodic-traces.md), where even the
nonzero eigenvalues can vanish at finite nonzero parameters.
We also improve the bound by counting bad branches separately
for each column.

**Lemma (paper proof).** Over \(\mathbb C(t)\) take \(L\ge3\)
terms \(f_i=t^{b_i}\alpha_i^n\) with \(b_i\) arbitrary integers
and \(\alpha_i\) nonzero algebraic functions. Suppose each ratio
\(\alpha_i/\alpha_j\) has degree at most \(E\) over \(\mathbb C(t)\).
If
\[
                     n>2(L-1)(L-2)(2E-1),                         \tag{1}
\]
every constant linear relation on the terms vanishes separately
within each class modulo constant multiples.

It suffices to bound the degrees of the ratios used together
in minimal dependent lists. For instance if the \(\alpha_i\)
come from a total of \(D\) eigenvalues of rational matrices, one
may use \(E=D^2\), or the square of the maximum matrix dimension.
There is no bound on the degrees in \(t\) of the matrix entries.

## Cost of one ratio

Use base-coordinate orders and averages over the Galois group
of a common splitting field, as in the
[branches and orders argument](jones-power-wronskian.md#branches-and-orders).
Write
\[
                H(u)=\sum_a \mathbb E|\operatorname{ord}_a u|,
\]
where the sum includes 0 and infinity. The corresponding sum
without absolute values is zero by the norm. Also \(H(u)=0\)
for nonzero \(u\) implies \(u\) is constant.

Fix \(\rho=\alpha_i/\alpha_j,\ u=t^b\rho^n=f_i/f_j\), and
write \(\rho_1,\ldots,\rho_e\) for the distinct conjugates of
\(\rho\). Put \(u_k=t^b\rho_k^n\). Off 0 and infinity call a
branch bad if its order is nonzero or it is ramified, meaning it
is moved by local monodromy. We claim
\[
  \sum_{a\ne0,\infty}\mathbb E\,{\boldsymbol 1}
          \{\rho\text{ bad at }a\}
            \ \le\ (2e-1) H(u)/n .                                \tag{2}
\]
To prove it, put
\[
 B_a=2\sum_{k<l}\big(\operatorname{ord}_a(\rho_k-\rho_l)
          -\min(v_k,v_l)\big),\qquad v_k=\operatorname{ord}_a\rho_k .
\]
This is nonnegative. At any point a local monodromy cycle of
length \(h>1\) and order zero contributes at least \(h-1\)
to \(B_a\) through its internal pairs, since the branches have
the same constant term and their differences have order at least
\(1/h\). Thus at most \(2B_a\) bad branches have order zero.

There is a subtlety with the other cycles. If the order \(v\)
is fractional, the leading coefficients need not coincide and
the sum \(h|v|\) can be as small as one even when there are \(h\)
bad branches. To count all of them retain the slack in the
triangle inequality. Write \(w_k=\operatorname{ord}_a u_k\) and
\[
       J_a=\sum_{k<l}\big(|w_k|+|w_l|-|w_k-w_l|\big).
\]
For a cycle of length \(h\) and nonzero order \(v\) off the two
ends, every \(w_k=nv\) in the cycle. Its internal pairs give
\(h(h-1)n|v|\) to \(J_a\). Adding its share of \(\sum_k |w_k|\)
gives \(h^2 n|v|\ge hn\). Hence the number of bad conjugates
at this point is at most
\[
                     2 B_a + (J_a+\sum_k |w_k|)/n .                \tag{3}
\]

Now the squared product of all pair differences is rational and
nonzero. Its orders sum to zero. So do those of \(\prod_k\rho_k\).
Expanding twice the minimum as sum minus absolute difference gives
\[
    n\sum_a B_a
      =n\sum_a\sum_{k<l}|v_k-v_l|
      =\sum_a\sum_{k<l}|w_k-w_l|
      =(e-1)e H(u)-\sum_a J_a .
\]
The common \(t^b\) cancels even at the ends. Sum (3), divide by
\(e\) and discard the remaining nonpositive slack term to get (2).

## Applying a Wronskian

Use minimal dependent sublists over constants (circuits), and
take \(R\) to be the maximum \(H(f_i/f_j)\) over pairs in any
one circuit. Any relation is a sum of circuit relations by
eliminating one index at a time. If there are no circuits, or
if the maximum is zero, the conclusion follows.

Take a circuit attaining this maximum, of size \(r+1\), and
denote its maximizing pair by \(i,j\). Let \(W_k\) be the
Wronskian of all its functions except \(f_k\) with derivatives
of orders 0 through \(r-1\) using \(t\,d/dt\). Put
\(Z_k=W_k/\prod_{l\ne k} f_l\) within this circuit.
The [Wronskian facts](jones-power-wronskian.md#logarithmic-differentiation-of-a-circuit)
apply verbatim. Each \(W_k\) is nonzero and they are proportional
over constants. The \(Z_k\) are invariant under multiplying every
function by the same nonzero function.

Choose any one index \(h\) in the circuit as reference. At a
point off the two ends and for a fixed choice of branches, let
\(M_a\) count the other indices \(l\) with \(\alpha_l/\alpha_h\)
bad there. Put \(M_a=0\) at both ends. For every \(k\)
\[
                     \operatorname{ord}_a Z_k\ge -(r-1)M_a .
\]
Indeed divide all functions by \(f_h\). A good column then costs
nothing since its function is a holomorphic unit. A bad column
can cost at most \(r-1\) orders after dividing by its function.
At the ends the derivation preserves or increases order.
Thus
\[
 |\operatorname{ord}_a(f_i/f_j)|
    =|\operatorname{ord}_a Z_i-\operatorname{ord}_a Z_j|
    \le \operatorname{ord}_a Z_i+\operatorname{ord}_a Z_j
                                      +2(r-1)M_a.
\]
Average, sum over all points, use the norm and apply (2) to each
of the \(r\) ratios. This gives
\[
              R\le 2(r-1)r(2E-1)R/n .
\]
Since \(r\le L-1\), (1) forces \(R=0\), as claimed.
