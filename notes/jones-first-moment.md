# The Jones value and first moment at one

The coefficient skein relation gives two identities for the value
$J(b)=V_b(1)$ and first moment $M(b)=sum_e e[A^e]V_b$.

$$
J_+=J_-, qquad M_+-M_-=-4J_0-8J_+ .
$$

`LaurentFirstMoment` proves that both finite sums depend only on
the coefficient function, including when a term list contains repeated
degrees. `JonesMoments` applies this to the reference evaluator
and to the exact coefficient relation. An unused last strand multiplies
the polynomial by $-A^2-A^{-2}$ and hence the value at one by $-2$.

## Last-strand induction

`CoxeterBraidReduction` proves that an adjacent-transposition word on
$n+2$ strands is equivalent to a word using the first $n$ generators
followed by a descending chain starting at the last generator, or by
an empty chain. Appending one crossing updates that chain by a
cancellation, an extension, or local commutations and a braid relation.
If the chain is empty, the last strand is unused. Otherwise cycling
puts the single last generator at the end for destabilization.

`CoxeterClosureComponents` shows that the local symmetric-group
relations preserve the exact closure component count. Widening with a
separate strand adds one component and stabilization preserves the
count. It also checks that inserting a transposition changes the
permutation cycle count by one, so deleting a crossing from a
one-component braid gives two components.

The value at one is invariant under sign changes and Markov moves.
This also gives invariance under the symmetric-group relations,
since a repeated equal-sign pair can be switched to an inverse pair.
Induction on the last strand proves $J=(-2)^{c-1}$ for a closure
with $c$ components.

For a knot, $J_+=J_-=1$ and $J_0=-2$, so the skein first moment
identity gives $M_+=M_-$. Applying the same induction to the
function equal to the first moment on knots and zero on links with
more than one component gives $M=0$ on knots. If a knot polynomial
has a single term $aA^d$, its value and first moment give
$a=1$ and $da=0$.

## Verification

`lake build Proofs.JonesFirstMomentAtOne` builds the dependency chain.
Kernel replay targets `ClosurePermutation`, `StabilizationSmoothing`,
`JonesStabilization`, `CoxeterBraidReduction`, `CoxeterClosureComponents`,
`LaurentFirstMoment`, `JonesMoments`, and `JonesFirstMomentAtOne`
under `Proofs`.
