# The five-strand full-twist bound

Fix a five-strand braid with knot closure. Lean proves that among its
integral full-twist insertions, at most two twist counts can have
unit Jones polynomial. Inserting a full twist preserves the
strand permutation and hence the knot closure condition.

In the Burau parameter (t=A^{-4}), a positive full twist multiplies the reduced
Burau block by (t^5) and the one-through-strand block by (t^8).
The corresponding inverse twist acts by (t^{-5}) and (t^{-8}).
The basis identities are checked with the integer Laurent evaluator.
Each full twist adds twenty to the writhe.

Let (P_0=t^{-2}+1+t^2), let (P_1) be the reduced Burau trace
times (t+t^{-1}), and let (P_2) be the one-through trace. If a
twist count (m) gives unit Jones, the coefficient equation is
[
 P_0+t^{5m}P_1+t^{8m}P_2=t^{-h-10m},qquad h=w/2.
]
At (t=1), the two shifted terms have values (-2) and (0)
for a knot. The second Laurent moment gives a quadratic equation
in (m) with leading coefficient (-150). If two distinct counts
(m,n) give unit Jones, Lean verifies the more precise relation
[
  150(m+n)=10M_1(P_1)+16M_1(P_2)-20h,
]
where (M_1) is the first Laurent moment. Three distinct counts
would give incompatible sums.

The new and changed Lean modules compiled with Lean 4.36.0 and
passed kernel replay. The full-twist theorems use
only standard Lean axioms. The unrestricted detection problem
remains open.
