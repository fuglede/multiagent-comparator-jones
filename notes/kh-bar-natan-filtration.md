# Reduced Bar–Natan quantum filtration

On a saddle, a coloring appearing on both sides is determined by the
coarse partition. Every coarse coloring extends to the fine partition
by copying its colors to the contained circles. At a fixed monomial
source and target, the two tensor basis changes therefore give a sum
over independent Boolean choices on the coarse circles.

For an unchanged circle, the sum of the two change-of-basis factors is
the identity matrix entry. At the changed circles it is the deformed
merge or split table. If the mark is in a coarse circle, the monomial
source already requires X at the mark and the summand with color false
is zero. This argument works in either saddle direction, including
saddles involving the marked circle.

The global proof expands the actual predecessor-based idempotent
differential, reorders the finite sums, and restricts each summation to
the resolution with exactly one lowered bit. The pointwise calculation
then matches the graded-saddle branch's existing monomial differential.
Transport of cycles and boundaries uses the same involution.

The filtration is decreasing in quantum degree. The correction takes
cochains supported in degree at least `q` to cochains supported in degree
at least `q + 2`. The ordinary differential induces the coefficient in
degree `q`. This identifies the filtered complex needed for a spectral
sequence or a direct filtered lifting argument. Turning the deformation
into a rank constraint on ordinary homology requires a further argument.

## Verification

- Lean 4.36.0 targeted build of the filtration and challenge modules.
- Kernel replay of the coarsening, tensor, saddle comparison,
  conjugation, and filtered complex modules.
- Axiom audit of the full conjugation, associated graded coefficient,
  filtration shift, and canonical inverse. The audit reports standard Lean axioms.
- Task registry lint and Git whitespace check.
