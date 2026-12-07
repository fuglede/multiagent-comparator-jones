import Proofs.AllLoopCompleteConflictBlocks
import Proofs.AllLoopRepresentative
import Proofs.AllLoopRankOneDetection
import Proofs.AllLoopRankTwoNormalForm
import Proofs.FourTypePathFarCoefficient
import Proofs.TwelveCrossingDetection

/-! Any counterexample has an all-loop representative outside the known detection ranges. -/

namespace Jones.Khovanov.Adequacy

/-- The unrestricted detection statement is equivalent to detection
on repeated-generator all-loop words longer than twelve crossings
whose corner conflict matrix has a nonzero two-by-two minor. -/
theorem jones_detection_iff_large_all_loop_conflicts (base : Bool) :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      (∀ j : Fin b.word.length, CornerLoop b base j) →
      (∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2) →
      12 < b.word.length → HasNonzeroConflictMinor b base (List.finRange b.word.length) →
      IsUnknot b) := by
  constructor
  · exact fun detects b knot unit _ _ _ _ => detects b knot unit
  · intro detects
    apply (jones_detection_iff_all_loop_repeated base).mpr
    intro b knot unit allLoops multiple
    by_cases short : b.word.length ≤ 12
    · exact TwelveCrossing.detects_for_word_length_le_twelve b short knot unit
    · by_cases minor : HasNonzeroConflictMinor b base (List.finRange b.word.length)
      · exact detects b knot unit allLoops multiple (Nat.lt_of_not_ge short) minor
      · exact detects_of_all_loops_of_no_conflict_minor b knot base unit allLoops minor

/-- The nonzero-minor condition is precisely the rank-two threshold
for the whole all-loop conflict matrix. -/
theorem rank_ge_two_iff_all_loop_conflict_minor (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    2 ≤ cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) ↔
      HasNonzeroConflictMinor b base (List.finRange b.word.length) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have part := all_loops_side_partition b base side allLoops
  have nd := part.nodup_iff.mpr (List.nodup_finRange _)
  have count := corner_loop_switch_count_eq_conflict_rank b base side left right nd
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp)
  rw [switched_of_perm base part, part.length_eq] at count
  rw [corner_loops_two_merges_iff_nonzero_minor b base _ (List.nodup_finRange _) (fun i _ => allLoops i)]
  change 2 ≤ cornerConflictRank b base left right ↔ _
  omega

/-- After reduction to a repeated-generator all-loop corner, it is
enough to handle rank at least three and the specified rank-two paths. -/
theorem jones_detection_iff_all_loop_high_rank_or_paths (base side : Bool) :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      (∀ j : Fin b.word.length, CornerLoop b base j) →
      (∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2) →
      12 < b.word.length →
      (3 ≤ cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) ∨
        HasFourTypePathFamily b base) → IsUnknot b) := by
  constructor
  · exact fun detects b knot unit _ _ _ _ => detects b knot unit
  · intro detects
    apply (jones_detection_iff_large_all_loop_conflicts base).mpr
    intro b knot unit loops repeats long minor
    have lower := (rank_ge_two_iff_all_loop_conflict_minor b base side loops).mpr minor
    by_cases rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2
    · apply Classical.byContradiction
      intro nontrivial
      have family := rank_two_counterexample_has_four_type_path_family b knot base side loops repeats rank unit nontrivial
      exact nontrivial (detects b knot unit loops repeats long (.inr family))
    · exact detects b knot unit loops repeats long (.inl (by omega))

/-- Unrestricted Jones detection is equivalent to detection on
repeated-generator all-loop words with more than twelve crossings and
conflict rank at least three. -/
theorem jones_detection_iff_all_loop_rank_ge_three (base side : Bool) :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      (∀ j : Fin b.word.length, CornerLoop b base j) →
      (∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2) →
      12 < b.word.length →
      3 ≤ cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) →
      IsUnknot b) := by
  constructor
  · exact fun detects b knot unit _ _ _ _ => detects b knot unit
  · intro detects
    apply (jones_detection_iff_large_all_loop_conflicts base).mpr
    intro b knot unit loops repeats long minor
    have lower := (rank_ge_two_iff_all_loop_conflict_minor b base side loops).mpr minor
    by_cases rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2
    · exact detects_of_all_loop_rank_two_repeated b knot base side loops repeats rank unit
    · exact detects b knot unit loops repeats long (by omega)

/-- In the remaining rank-three and rank-four cases the conflict matrix
cannot be reordered into nonempty complete bipartite components. -/
theorem jones_detection_iff_all_loop_without_small_complete_blocks (base side : Bool) :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      (∀ j : Fin b.word.length, CornerLoop b base j) →
      (∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2) →
      12 < b.word.length →
      3 ≤ cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) →
      (cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) ≤ 4 →
        ¬ ∃ left right, (cornerLoopSide b base side).Perm left ∧
          (cornerLoopSide b base (!side)).Perm right ∧ CompleteConflictBlocks b base left right) →
      IsUnknot b) := by
  constructor
  · exact fun detects b knot unit _ _ _ _ _ => detects b knot unit
  · intro detects
    apply (jones_detection_iff_all_loop_rank_ge_three base side).mpr
    intro b knot unit loops repeats long rank
    apply Classical.byContradiction
    intro nontrivial
    apply nontrivial (detects b knot unit loops repeats long rank _)
    rintro small ⟨left, right, lp, rp, blocks⟩
    have nd := (all_loops_side_partition b base side loops).nodup_iff.mpr (List.nodup_finRange _)
    have reorder := cornerConflictRank_eq_of_side_perms b base side lp rp nd
      (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp)
    exact nontrivial (detects_of_all_loop_complete_conflict_blocks b knot base side loops unit lp rp blocks
      (reorder ▸ small))

end Jones.Khovanov.Adequacy
