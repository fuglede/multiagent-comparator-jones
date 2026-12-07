import Proofs.FiveStrandLaurentIdentity

/-!
# The five-strand blocks at parameter one

The four-dimensional Burau action at one is the strand permutation on
adjacent differences of the five standard basis vectors. Its trace is
the fixed-point character minus one. For a knot, the strand permutation
has no fixed points, which also determines the other trace for unit Jones.
-/

namespace Jones.TL₅

open ClosurePermutation Lean.Grind

private theorem fin_five (p : Fin 5) : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega

variable {K : Type} [CommRing K]

private def rootVector (u : Column4 K) (x : Fin 5) : K :=
  if x = 0 then u 0 else if x = 1 then u 1-u 0 else if x = 2 then u 2-u 1 else
    if x = 3 then u 3-u 2 else -u 3

private theorem rootVector_generator (c : Crossing 4) (u : Column4 K) (x : Fin 5) :
    rootVector (burauGenerator4 1 1 c u) x = rootVector u (strandPermutation [c] x) := by
  obtain ⟨i, s⟩ := c
  rcases fin_four i with rfl | rfl | rfl | rfl <;>
    rcases fin_five x with rfl | rfl | rfl | rfl | rfl <;> cases s <;>
    simp (config := {decide := true}) [rootVector, burauGenerator4] <;> grind

private theorem strandPermutation_cons (c : Crossing 4) (w : BraidWord 4) (x : Fin 5) :
    strandPermutation (c :: w) x = strandPermutation w (strandPermutation [c] x) := rfl

private theorem rootVector_word (w : BraidWord 4) (u : Column4 K) (x : Fin 5) :
    rootVector (burauWord4 1 1 w u) x = rootVector u (strandPermutation w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [burauWord4, rootVector_generator c (burauWord4 1 1 w u) x,
      ih (strandPermutation [c] x)]
    exact congrArg (rootVector u) (strandPermutation_cons c w x).symm

private def pointMass (y x : Fin 5) : K := if x = y then 1 else 0

private theorem rootVector_basis (j : Fin 4) (x : Fin 5) :
    rootVector (supported j (1 : K)) x = pointMass (⟨j.val, by omega⟩ : Fin 5) x -
      pointMass (⟨j.val+1, by omega⟩ : Fin 5) x := by
  rcases fin_four j with rfl | rfl | rfl | rfl <;>
    rcases fin_five x with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [rootVector, supported, pointMass] <;> grind

private def delta (w : BraidWord 4) (x y : Fin 5) : K := pointMass y (strandPermutation w x)

private theorem trace_telescope (w : BraidWord 4) :
    standardBurauTrace4 (1 : K) 1 w =
      delta w 0 0 + delta w 1 1 + delta w 2 2 + delta w 3 3 -
      (delta w 0 4 + delta w 1 4 + delta w 2 4 + delta w 3 4) := by
  have vector (i : Fin 4) (x : Fin 5) :
      rootVector (burauWord4 1 1 w (supported i (1 : K))) x =
        delta w x ⟨i.val, by omega⟩ - delta w x ⟨i.val+1, by omega⟩ :=
    (rootVector_word w _ x).trans (rootVector_basis i (strandPermutation w x))
  have zero := vector 0 0
  have one₀ := vector 1 0
  have one₁ := vector 1 1
  have two₀ := vector 2 0
  have two₁ := vector 2 1
  have two₂ := vector 2 2
  have three₀ := vector 3 0
  have three₁ := vector 3 1
  have three₂ := vector 3 2
  have three₃ := vector 3 3
  simp (config := {decide := true}) [rootVector] at zero one₀ one₁ two₀ two₁ two₂ three₀ three₁ three₂ three₃
  unfold standardBurauTrace4 sum4
  grind

private theorem mass_sum (w : BraidWord 4) :
    delta (K := K) w 0 4 + delta w 1 4 + delta w 2 4 + delta w 3 4 + delta w 4 4 = 1 := by
  obtain ⟨y, hy⟩ := (strandPermutation_bijective w).2 4
  have unique (x : Fin 5) : strandPermutation w x = 4 ↔ x = y :=
    ⟨fun h => (strandPermutation_bijective w).1 (h.trans hy.symm), fun h => h ▸ hy⟩
  rcases fin_five y with rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [delta, pointMass, unique] <;> grind

/-- At parameter one the reduced trace is the permutation character minus one. -/
theorem standardBurauTrace4_at_one (w : BraidWord 4) :
    standardBurauTrace4 (1 : K) 1 w =
      let fix (i : Fin 5) := if strandPermutation w i = i then 1 else 0
      fix 0 + fix 1 + fix 2 + fix 3 + fix 4 - 1 := by
  rw [trace_telescope]
  have mass := mass_sum (K := K) w
  dsimp only [delta, pointMass] at mass ⊢
  grind

private theorem knot_has_no_fixed_strand (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (i : Fin 5) : strandPermutation w i ≠ i := by
  intro fixed
  let indices := w.map Crossing.index
  have atI : follow indices i.val = i.val := congrArg Fin.val fixed
  have invariant (x : Nat) : follow indices x = i.val ↔ x = i.val := by
    constructor
    · intro atX
      have reverted := congrArg (follow indices.reverse) (atX.trans atI.symm)
      simpa only [follow_reverse] using reverted
    · rintro rfl
      exact atI
  have all (x : Fin 5) : x.val = i.val := by
    have same := (isKnot_iff_singleCycle ⟨4,w⟩).mp knot i x
    exact (SameCycle.invariant (p := fun v => v = i.val) same invariant).mp rfl
  have zero := all 0
  have one := all 1
  omega

/-- The trace of reduced Burau at parameter one is minus one for a five-strand knot. -/
theorem standardBurauTrace4_at_one_of_knot (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    standardBurauTrace4 (1 : K) 1 w = -1 := by
  rw [standardBurauTrace4_at_one]
  simp [knot_has_no_fixed_strand w knot]
  grind

/-- The other block's trace at parameter one is zero for a five-strand unit-Jones knot. -/
theorem oneThroughLaurentTrace_at_one_of_unit (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    oneThroughLaurentTrace (1 : Rat) 1 w = 0 := by
  have trace := unitJones_traceConstraintAtBurau 1 (by decide) w knot unit
  have invOne : (1 : Rat)⁻¹ = 1 := by
    simpa only [Rat.one_mul] using Rat.mul_inv_cancel 1 (by decide)
  have power (n : Int) : (1 : Rat)^n = 1 := by
    have natPower (m : Nat) : (1 : Rat)^m = 1 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [Rat.pow_succ, ih, Rat.mul_one]
    cases n with
    | ofNat m => exact natPower m
    | negSucc m =>
      rw [show Int.negSucc m = -((m+1 : Nat) : Int) by omega, Rat.zpow_neg, Rat.zpow_natCast,
        natPower, invOne]
  rw [invOne, standardBurauTrace4_at_one_of_knot w knot, power] at trace
  grind

end Jones.TL₅
