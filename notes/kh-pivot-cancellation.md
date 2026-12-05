# Homology-preserving pivot cancellation

The executable edge lists give coefficients modulo two. The linear
extension sums over the verified duplicate-free basis. An exchange
of finite sums identifies each coefficient of its square with the
two-step multiplicity, so the existing cube theorem gives square zero
on all vectors. The basis coefficient and grading of this extension
agree with those of the executable differential.

For a pivot from (x) to (y), define (h(v)=v_y e_x).
The map (P=1+dh+hd) commutes with the differential, is idempotent,
and projects to the subspace where (v_y=(dv)_y=0). Restricting
that subspace to the coordinates other than (x,y) identifies it
with the smaller chain group. The resulting chain maps and
homotopy induce inverse maps on cycles modulo boundaries. The two
chain maps preserve homological and quantum degree.

The smaller differential is computed by adding the pivot column
to every column with a nonzero entry at (y), then retaining only
the surviving coordinates. The two removed basis elements lie in
adjacent homological degrees and the same quantum degree, so their
Euler contributions cancel. Every nonzero entry of the reduced
braid cube meets these grading conditions.

Checked with `lake build Proofs.KhovanovLinearizedCube` and individual
kernel replays of the four new modules with Lean 4.36.0. The axiom
audit reports only the permitted standard axioms. A one-crossing
positive stabilization gives three basis elements. One pivot
leaves one basis element with zero differential.
