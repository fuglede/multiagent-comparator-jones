import Proofs.TwoSideSwitchCount
import Proofs.CornerConflictCovers

/-! Compute every Euler coefficient from single-switch circle data on one side. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

theorem selectedCrossings_switched_perm {m : Nat} (base : Bool) (chosen : List (Fin m)) (nd : chosen.Nodup) :
    (selectedCrossings base (switchedCode base chosen)).Perm chosen := by
  have selectedND : (selectedCrossings base (switchedCode base chosen)).Nodup :=
    (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup selectedND nd).mpr
  intro i
  rw [mem_selectedCrossings, switchedCode]
  by_cases mem : i ∈ chosen <;> cases base <;> simp [mem]

theorem codeHeight_switched_of_nodup {m : Nat} (base : Bool) (chosen : List (Fin m)) (nd : chosen.Nodup) :
    codeHeight (switchedCode base chosen) = if base then m - chosen.length else chosen.length := by
  have size := selectedCrossings_length base (switchedCode base chosen)
  rw [(selectedCrossings_switched_perm base chosen nd).length_eq] at size
  have bound := codeHeight_le (switchedCode base chosen)
  cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true] at size ⊢ <;> omega

def singletonSplitCornerWeight (b : Braid) (base side : Bool) (q : Int)
    (chosen : List (Fin b.word.length)) : Int :=
  let height := if base then b.word.length - chosen.length else chosen.length
  let circles := switchesCircleCountFromSingletons b (fun _ => base) side chosen
  paritySign (homologicalDegree b.word height) *
    labelCoefficient (circles - 1) (q - quantumShift b.word height)

/-- The chosen first side only needs to contain loops. The other
side can contain arbitrary crossings, and either side may be chosen. -/
theorem singletonSplitCornerWeight_eq (b : Braid) (base side : Bool) (q : Int)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup)
    (loopsOnFirstSide : ∀ i ∈ chosen, crossingTag b base i = side → CornerLoop b base i) :
    singletonSplitCornerWeight b base side q chosen = cubeEulerTerm b.word q (switchedCode base chosen) := by
  have circles := switchesCircleCountFromSingletons_eq b (fun _ => base) side chosen nd
    (fun i hi tag => (cornerLoop_iff_tails b base i).mp (loopsOnFirstSide i hi tag))
  unfold singletonSplitCornerWeight cubeEulerTerm
  rw [codeHeight_switched_of_nodup base chosen nd, circles]
  rfl

/-- If one side of a corner consists entirely of loops, every Euler
coefficient is a sum computed from the original smoothing and the
single-switch circle partitions on that side. -/
theorem euler_eq_singleton_split_corner_sum (b : Braid) (base side : Bool) (q : Int)
    (loopsOnFirstSide : ∀ i : Fin b.word.length, crossingTag b base i = side → CornerLoop b base i) :
    reducedChainEulerCoefficient b q =
      sumOverSubsets (singletonSplitCornerWeight b base side q) (List.finRange b.word.length) := by
  rw [euler_eq_corner_subset_sum b base q]
  apply subsetSum_congr_sublist
  intro chosen sub
  exact (singletonSplitCornerWeight_eq b base side q chosen (sub.nodup (List.nodup_finRange _))
    (fun i _ tag => loopsOnFirstSide i tag)).symm

end Jones.Khovanov.Adequacy
