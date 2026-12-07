import Proofs.BarNatanReidemeisterTwoDiagonal

/-! Lift a canonical cycle through insertion of an inverse crossing pair. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ConcreteCube Pivot
open BarNatan (differential differential_square)
open BarNatanBasisChange (changeCube changeCube_add changeCube_involutive)
open BarNatanConjugation (monomialComplex quantumFiltered monomial_filtered conjugates_differential intertwines_differential)
open BarNatanBasepointCube (canonicalAboveAt canonical_basepoint original complexAt_original_d changeAt_original quantumDegreeAt_original)
open Reduction (canonicalClassAbove)
open Classical

noncomputable section

variable {n : Nat} (i : Fin n) (sign : Sign) (w : BraidWord n)

private def liftIdempotent (v : Vector (State w)) : Vector (PairState i sign w) :=
  add (includeThrough i sign w v) (duplicateCircle i sign w (differential (includeThrough i sign w v)))

private theorem liftIdempotent_cycle (v : Vector (State w)) (cycle : differential v = zero) :
    differential (liftIdempotent i sign w v) = zero := by
  let u := includeThrough i sign w v
  have add_map (x y : Vector (PairState i sign w)) : differential (add x y) = add (differential x) (differential y) :=
    (BarNatan.complex (pairWord i sign w)).map_add x y
  change differential (add u (duplicateCircle i sign w (differential u))) = zero
  rw [add_map, duplicateCircle_differential i sign w (differential u) (through_residual i sign w v cycle), differential_square]
  have dupZero : duplicateCircle i sign w zero = zero := by
    funext t
    by_cases cap : DoubleCap i sign w t <;> simp [duplicateCircle, cap, zero]
  rw [dupZero, add_zero, add_self]

private theorem liftIdempotent_canonical (v : Vector (State w)) :
    liftIdempotent i sign w v (BarNatanColoring.canonical (pairWord i sign w)) = v (BarNatanColoring.canonical w) := by
  let t := BarNatanColoring.canonical (pairWord i sign w)
  have through : Through i sign w t := by
    change t.bits = verticalBits sign (tailBits t.bits)
    change (BarNatanColoring.canonical (pairWord i sign w)).bits = _
    rw [canonical_bits, tailBits_vertical]
  have noCap : ¬DoubleCap i sign w t := by
    intro cap
    have a := ((vertical_iff_bits sign _).mp through).1
    have b := ((cap_iff_bits sign _).mp cap).1
    rw [a] at b
    contradiction
  have initial : includeThrough i sign w v t = v (BarNatanColoring.canonical w) := by
    change includeThrough i sign w v (BarNatanColoring.canonical (pairWord i sign w)) = _
    rw [← through_canonical i sign w, includeThrough_at]
  change (includeThrough i sign w v t ^^ duplicateCircle i sign w (differential (includeThrough i sign w v)) t) = _
  rw [initial, duplicateCircle, dite_eq_right noCap, Bool.xor_false]

/-- The through-sector cochain lifted by the degree-preserving correction. -/
def liftMonomial (v : Vector (State w)) : Vector (PairState i sign w) :=
  changeCube (liftIdempotent i sign w (changeCube v))

/-- In monomial coordinates the correction inserts a circle with label 1. -/
theorem liftMonomial_formula (v : Vector (State w)) : liftMonomial i sign w v =
    add (includeThrough i sign w v) (includeCircleOne i sign w ((monomialComplex (pairWord i sign w)).d (includeThrough i sign w v))) := by
  rw [liftMonomial, liftIdempotent, changeCube_add, duplicateCircle_change,
    ← includeThrough_change i sign w v, changeCube_involutive]
  change add (includeThrough i sign w v) (includeCircleOne i sign w (changeCube (differential (changeCube (includeThrough i sign w v))))) = _
  rw [conjugates_differential]
  rfl

private theorem change_zero (u : BraidWord n) : changeCube (zero : Vector (State u)) = zero := by
  funext t
  simp [BarNatanConjugation.changeCube_eq_transform, BarNatanConjugation.transform, zero]

theorem liftMonomial_cycle (v : Vector (State w)) (cycle : (monomialComplex w).d v = zero) :
    (monomialComplex (pairWord i sign w)).d (liftMonomial i sign w v) = zero := by
  have old : differential (changeCube v) = zero := by
    calc
      _ = changeCube ((monomialComplex w).d v) := (intertwines_differential v).symm
      _ = zero := by rw [cycle, change_zero]
  change BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.deformedRule (liftMonomial i sign w v) = zero
  rw [← conjugates_differential, liftMonomial, changeCube_involutive, liftIdempotent_cycle i sign w _ old, change_zero]

theorem liftMonomial_filtered {q : Int} {v : Vector (State w)} (filtration : quantumFiltered q v) :
    quantumFiltered q (liftMonomial i sign w v) := by
  have throughSupport := includeThrough_filtered i sign w filtration
  have correctionSupport := includeCircleOne_filtered i sign w (monomial_filtered throughSupport)
  intro t below
  rw [liftMonomial_formula]
  change ((includeThrough i sign w v t) ^^
    includeCircleOne i sign w ((monomialComplex (pairWord i sign w)).d (includeThrough i sign w v)) t) = false
  rw [throughSupport _ below, correctionSupport _ below]
  rfl

theorem liftMonomial_canonical (v : Vector (State w)) :
    changeCube (liftMonomial i sign w v) (BarNatanColoring.canonical (pairWord i sign w)) =
      changeCube v (BarNatanColoring.canonical w) := by
  rw [liftMonomial, changeCube_involutive, liftIdempotent_canonical]

/-- Inserting adjacent inverse crossings of either sign order preserves
any lower bound on the canonical filtration of the knot. -/
theorem canonical_insert (knot : IsKnot ⟨n,w⟩) (q : Int) (above : canonicalClassAbove ⟨n,w⟩ q) :
    canonicalClassAbove ⟨n,pairWord i sign w⟩ q := by
  have targetKnot := (knot_cancel i sign w).mpr knot
  obtain ⟨v,filtration,cycle,canonical⟩ :=
    (canonical_basepoint ⟨n,w⟩ knot (original w) q).mpr above
  apply (canonical_basepoint ⟨n,pairWord i sign w⟩ targetKnot (original _) q).mp
  refine ⟨liftMonomial i sign w v,?_,?_,?_⟩
  · have support : quantumFiltered q v := by
      simpa only [Above, quantumFiltered, quantumDegreeAt_original] using filtration
    simpa only [Above, quantumFiltered, quantumDegreeAt_original] using liftMonomial_filtered i sign w support
  · rw [complexAt_original_d]
    apply liftMonomial_cycle i sign w
    simpa only [complexAt_original_d] using cycle
  · rw [changeAt_original, liftMonomial_canonical]
    simpa only [changeAt_original] using canonical

end

end Jones.Khovanov.BarNatanReidemeisterTwo
