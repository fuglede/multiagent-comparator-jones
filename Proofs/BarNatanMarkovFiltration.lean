import Proofs.BarNatanFilteredReidemeisterThree
import Proofs.BarNatanFilteredInverseCancellation
import Proofs.BarNatanFilteredDistant
import Proofs.BarNatanFilteredStabilization
import Proofs.BarNatanBraidBounds

/-! The canonical reduced Bar–Natan filtration is a knot invariant. -/

namespace Jones.Khovanov.Reduction

open BarNatanCycling (knot_cycle canonical_cycle)
open BarNatanReidemeisterTwo (pairWord knot_cancel canonical_cancel)
open BarNatanReidemeisterThree (word knot_relation canonical_relation)
open BarNatanDistant (knot_swap canonical_swap)
open StabilizationColors (rightBraid rightBraid_knot canonical_stabilization)

private structure Agreement (a b : Braid) : Prop where
  knot : IsKnot a ↔ IsKnot b
  filtered : IsKnot a → ∀ q, canonicalClassAbove a q ↔ canonicalClassAbove b q

private theorem Agreement.same (a : Braid) : Agreement a a :=
  ⟨Iff.rfl, fun _ _ => Iff.rfl⟩

private theorem Agreement.reverse {a b : Braid} (ab : Agreement a b) : Agreement b a :=
  ⟨ab.knot.symm, fun h q => (ab.filtered (ab.knot.mpr h) q).symm⟩

private theorem Agreement.trans {a b c : Braid} (ab : Agreement a b) (bc : Agreement b c) :
    Agreement a c :=
  ⟨ab.knot.trans bc.knot, fun h q => (ab.filtered h q).trans (bc.filtered (ab.knot.mp h) q)⟩

variable {n : Nat}

private theorem agree_cycle (front back : BraidWord n) :
    Agreement ⟨n,front ++ back⟩ ⟨n,back ++ front⟩ :=
  ⟨knot_cycle front back, canonical_cycle front back⟩

private theorem agree_context (front back a b : BraidWord n)
    (h : Agreement ⟨n,a ++ back ++ front⟩ ⟨n,b ++ back ++ front⟩) :
    Agreement ⟨n,front ++ a ++ back⟩ ⟨n,front ++ b ++ back⟩ := by
  have move : Agreement ⟨n,(a ++ back) ++ front⟩ ⟨n,(b ++ back) ++ front⟩ := h
  have agreement := (agree_cycle front (a ++ back)).trans
    (move.trans (agree_cycle front (b ++ back)).reverse)
  simpa only [List.append_assoc] using agreement

private theorem agree_artin_append {a b : BraidWord n} (move : BraidStep a b) (tail : BraidWord n) :
    Agreement ⟨n,a ++ tail⟩ ⟨n,b ++ tail⟩ := by
  induction move generalizing tail with
  | cancel i s =>
    change Agreement ⟨n,pairWord i s tail⟩ ⟨n,tail⟩
    refine ⟨knot_cancel i s tail, fun knot q => ?_⟩
    exact canonical_cancel i s tail ((knot_cancel i s tail).mp knot) q
  | commute i j separated =>
    exact ⟨knot_swap ⟨i,.positive⟩ ⟨j,.positive⟩ tail separated,
      canonical_swap ⟨i,.positive⟩ ⟨j,.positive⟩ tail separated⟩
  | braid i j adjacent =>
    change Agreement ⟨n,word i j .aba tail⟩ ⟨n,word i j .bab tail⟩
    exact ⟨knot_relation i j adjacent tail, canonical_relation i j adjacent tail⟩
  | @context front back a b _ ih =>
    have h : Agreement ⟨n,a ++ (back ++ tail) ++ front⟩ ⟨n,b ++ (back ++ tail) ++ front⟩ := by
      simpa only [List.append_assoc] using ih (back ++ tail ++ front)
    simpa only [List.append_assoc] using agree_context front (back ++ tail) a b h

private theorem agree_markovStep {a b : Braid} (move : MarkovStep a b) : Agreement a b := by
  cases move with
  | artin step => simpa only [List.append_nil] using agree_artin_append step []
  | cycle front back => exact agree_cycle front back
  | @stabilize n w sign =>
    change Agreement ⟨n,w⟩ (rightBraid ⟨n,w⟩ sign)
    exact ⟨(rightBraid_knot ⟨n,w⟩ sign).symm,
      fun knot q => (canonical_stabilization ⟨n,w⟩ knot sign q).symm⟩

private theorem agree_markov {a b : Braid} (move : MarkovEquivalent a b) : Agreement a b := by
  induction move with
  | step step => exact agree_markovStep step
  | refl a => exact Agreement.same a
  | symm _ ih => exact ih.reverse
  | trans _ _ left right => exact left.trans right

/-- All the specified Markov moves, in both directions, preserve knot status. -/
theorem isKnot_markov {a b : Braid} (move : MarkovEquivalent a b) : IsKnot a ↔ IsKnot b :=
  (agree_markov move).knot

/-- The canonical quantum filtration threshold is an invariant of a knot closure. -/
theorem canonicalClassAbove_markov {a b : Braid} (move : MarkovEquivalent a b)
    (knot : IsKnot a) (q : Int) : canonicalClassAbove a q ↔ canonicalClassAbove b q :=
  (agree_markov move).filtered knot q

theorem unknot_isKnot : IsKnot unknot := by
  change componentCount ([] : List (Fin 0 × Routing)) = 1
  decide +kernel

/-- The unknot's canonical class is supported at quantum degree zero. -/
theorem canonicalClassAbove_unknot (q : Int) : canonicalClassAbove unknot q ↔ q ≤ 0 := by
  have positive : ∀ c ∈ unknot.word, c.sign = .positive := by
    intro c member
    exact (List.not_mem_nil member).elim
  simpa [unknot, writhe] using canonical_positive unknot unknot_isKnot positive q

theorem canonicalClassAbove_of_isUnknot {b : Braid} (h : IsUnknot b) (q : Int) :
    canonicalClassAbove b q ↔ q ≤ 0 :=
  (canonicalClassAbove_markov h ((isKnot_markov h).mpr unknot_isKnot) q).trans
    (canonicalClassAbove_unknot q)

/-- A different canonical quantum threshold certifies that a braid is nontrivial. -/
theorem not_isUnknot_of_canonical_threshold {b : Braid} {q : Int}
    (different : ¬ (canonicalClassAbove b q ↔ q ≤ 0)) : ¬ IsUnknot b :=
  fun unknot => different (canonicalClassAbove_of_isUnknot unknot q)

/-- For an unknot braid, the magnitude of the writhe is at most the number of gaps. -/
theorem writhe_bounds_of_isUnknot {b : Braid} (h : IsUnknot b) :
    -(b.gaps : Int) ≤ writhe b.word ∧ writhe b.word ≤ b.gaps := by
  have knot := (isKnot_markov h).mpr unknot_isKnot
  have low := canonical_classAbove_le_writhe_add_gaps b ((canonicalClassAbove_of_isUnknot h 0).mpr (Int.le_refl _))
  have high := (canonicalClassAbove_of_isUnknot h (writhe b.word - b.gaps)).mp
    (canonical_above_writhe_sub_gaps b knot)
  exact ⟨by omega, by omega⟩

end Jones.Khovanov.Reduction
