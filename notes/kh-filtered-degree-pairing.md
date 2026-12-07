# Minimum-gap Bar–Natan pivot pairing

Suppose every nonzero differential coefficient increases quantum
degree by at least `r`, and choose a pivot with increase `r`. The
rank-one update is the pivot source column multiplied by the coefficient
at the pivot target. Applied to a cochain supported at or above `q`,
that coefficient is zero if the pivot target lies below `q + r`.
Otherwise the pivot source is at or above `q`, so its column vanishes
below `q + r`. The reduced differential still raises quantum
filtration by at least `r`.

The pivot homotopy lowers filtration by at most `r`. Its compositions
with the differential therefore preserve filtration. The pivot projection,
inclusion, and retraction preserve filtration and give inverse maps on
homology. The ordinary pivot sequence used first has quantum increase
zero and has the same filtration property on the deformed differential.

Apply the minimum-increase rule until the operator is zero. Every
removed pair records one homological step and an increase of at least
two in quantum degree. One index remains because the deformed knot
homology has one Boolean coordinate. The canonical nonzero class is
represented in homological degree zero and that degree is preserved
throughout. The terminal index records its maximum quantum filtration
level because the filtered homology maps are inverse.

Each ordered pair contributes its source sign at the source quantum
degree and the opposite sign at the target. For unit Jones, the sum
of these contributions is the difference of the monomial at zero
and the survivor monomial. If there are three generators, one pair
must account for the difference by joining quantum degree zero to
the survivor, so the survivor has absolute quantum degree at least
two. This is a restriction on rank three with no assumption that the
canonical level is determined by the Jones polynomial.

## Verification

- Lean 4.36.0 targeted build of the pairing and challenge modules.
- Kernel replay of the filtered pivot, pairing, filtered complex,
  reduced model, and braid degree-pairing modules.
- Axiom audit of the generic pairing, the unit-Jones identity, and
  the rank-three and rank-five conditions.
- Task registry lint and Git whitespace check.
