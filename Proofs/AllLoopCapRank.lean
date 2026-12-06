import Proofs.AllLoopCornerExcess
import Proofs.SplitConflictRankTwo
import Proofs.TwelveCrossingDetection

/-! Bound the cap count by the rank of the whole all-loop conflict matrix. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

/-- The transition from a one-circle corner to the vertical resolution
makes at most as many merges as the rank of the full conflict matrix. -/
theorem cornerCaps_le_gaps_add_twice_rank (b : Braid) (base side : Bool)
    (oneCircle : componentCount (cornerRows b.word base) = 1)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    (cornerCapCrossings b base).length ≤ b.gaps +
      2 * cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  let caps := cornerCapCrossings b base
  let p := fun i => decide (i ∈ caps)
  let l := left.filter p
  let r := right.filter p
  have part := all_loops_side_partition b base side allLoops
  have nd := part.nodup_iff.mpr (List.nodup_finRange _)
  have lSub : l.Sublist left := List.filter_sublist
  have rSub : r.Sublist right := List.filter_sublist
  have selectedND := (lSub.append rSub).nodup nd
  have partitionCap : (l ++ r).Perm caps := by
    have capsND : caps.Nodup := (List.nodup_finRange _).filter _
    apply (List.perm_ext_iff_of_nodup selectedND capsND).mpr
    intro i
    change i ∈ left.filter p ++ right.filter p ↔ i ∈ caps
    rw [← List.filter_append, List.mem_filter]
    exact ⟨fun h => of_decide_eq_true h.2, fun h =>
      ⟨part.mem_iff.mpr (List.mem_finRange i), decide_eq_true h⟩⟩
  have count := corner_loop_switch_count_eq_conflict_rank b base side l r selectedND
    (fun i hi => mem_cornerLoopSide.mp (lSub.subset hi))
    (fun i hi => mem_cornerLoopSide.mp (rSub.subset hi))
  rw [switched_of_perm base partitionCap, partitionCap.length_eq, oneCircle] at count
  change componentCount (rows b.word (switchedCode base (cornerCapCrossings b base))) + _ = _ at count
  rw [cornerCaps_switch_componentCount] at count
  have upper := cornerConflictRank_mono b base side nd
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp) lSub rSub
  change cornerConflictRank b base l r ≤ cornerConflictRank b base left right at upper
  change caps.length ≤ b.gaps + 2 * cornerConflictRank b base left right
  omega

/-- At a repeated-generator all-loop corner of rank two, survival of
the coefficient at inward distance twice the word length minus six
forces a braid of at most twelve crossings. -/
theorem detects_of_all_loop_rank_two_of_far_coefficient (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2)
    (unit : jonesCoefficient b = oneCoefficient)
    (far : reducedChainEulerCoefficient b
      (cornerQuantum b base + (if base then -(2*((b.word.length : Int)-3)) else 2*((b.word.length : Int)-3))) ≠ 0) :
    IsUnknot b := by
  let degree := cornerQuantum b base + (if base then -(2*((b.word.length : Int)-3)) else 2*((b.word.length : Int)-3))
  change reducedChainEulerCoefficient b degree ≠ 0 at far
  rw [(jonesCoefficient_eq_one_iff b).mp unit, oneCoefficient] at far
  have zero : degree = 0 := by
    apply Classical.byContradiction
    intro off
    exact far (ite_eq_right off)
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have q := cornerQuantum_of_one_circle b base oneCircle
  have caps : (cornerCapCrossings b base).length + 2 = b.word.length := by
    dsimp [degree] at zero
    cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true] at q zero <;> omega
  have bound := cornerCaps_le_gaps_add_twice_rank b base side oneCircle allLoops
  rw [rank] at bound
  have repeats := GeneratorRepetition.length_ge_twice_gaps_of_no_singletons b knot
    (fun i once => by have twice := multiple i; omega)
  exact TwelveCrossing.detects_for_word_length_le_twelve b (by omega) knot unit

end Jones.Khovanov.Adequacy
