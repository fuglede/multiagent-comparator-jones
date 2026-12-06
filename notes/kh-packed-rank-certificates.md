# Packed certificates for ordinary reduced Khovanov homology

For bidegree \((p,q)\), `bidegreeStates` enumerates the corresponding
enhanced states in a fixed order. The proof checks that this list is
complete for the bidegree and has no duplicates. A cycle candidate is a
list of zero-based indices in these rows. Repeated indices cancel over
\(\mathbb F_2\), and an index outside the list contributes zero.
The bit at index \(i\) in the natural number mask is the value of the
dual functional on row \(i\).

`checkDegreeCycle` checks that the outgoing differential vanishes in
\((p+1,q)\), the mask annihilates each incoming column from
\((p-1,q)\), and the mask evaluates to one on the supplied cycle.
Lean proves that the outgoing slice captures the full differential of
the cycle and that the incoming slice spans the projection of all
boundaries to \((p,q)\). Acceptance thus forces \((p,q)\) to occur in
`homologyDegrees`. `findDegreeCycleObstruction` can generate a mask
for a supplied cochain by column elimination. Lean proves that the finder
succeeds exactly when the cochain is closed and is outside the boundary
image. Each returned mask passes the checker.

`checkDegreeCyclePair` verifies two cycles in one bidegree and requires
the first functional to vanish on the second cycle. Their classes are
distinct and nonzero, hence independent over \(\mathbb F_2\).
Acceptance gives `2 ≤ (homologyDegrees b).length`. The executable
checks use just these slices. The proofs use the existing graded normal
form to transfer the conclusions to the homology table.

Lean's kernel accepts the positive trefoil witness in bidegree
\((3,8)\) and the two independent classes in bidegree \((0,0)\) of the
three-component unlink. It rejects the doubled trefoil index, an empty
unknot bidegree, and the same unlink class supplied twice. On the
positive stabilization of the unknot, the finder accepts the cycle in
\((0,0)\) and rejects both ends of the nonzero differential in quantum
degree two. The certificate soundness and completeness lemmas use only
Comparator-permitted axioms.
