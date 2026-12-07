import Proofs.AllLoopConflictComponents
import Proofs.TwelveCrossingDetection

/-! Count the crossings and the rank of an all-loop conflict matrix
whose nonempty components are all complete bipartite graphs. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube

/-- The lists are ordered by nonempty, pairwise disconnected complete
bipartite blocks. -/
inductive CompleteConflictBlocks (b : Braid) (base : Bool) :
    List (Fin b.word.length) → List (Fin b.word.length) → Prop
  | nil : CompleteConflictBlocks b base [] []
  | cons {left₁ left₂ right₁ right₂ : List (Fin b.word.length)}
      (leftPos : 0 < left₁.length) (rightPos : 0 < right₁.length)
      (complete : ∀ i ∈ left₁, ∀ j ∈ right₁, cornerConflictEntry b base i j = true)
      (zero₁₂ : ∀ i ∈ left₁, ∀ j ∈ right₂, cornerConflictEntry b base i j = false)
      (zero₂₁ : ∀ i ∈ left₂, ∀ j ∈ right₁, cornerConflictEntry b base i j = false)
      (rest : CompleteConflictBlocks b base left₂ right₂) :
      CompleteConflictBlocks b base (left₁ ++ left₂) (right₁ ++ right₂)

/-- In a unit determinant matrix made of complete bipartite blocks,
each block has three indices and contributes one to the rank. -/
theorem complete_conflict_blocks_length_eq_triple_rank (b : Braid) (base side : Bool)
    (one : componentCount (cornerRows b.word base) = 1)
    {left right : List (Fin b.word.length)}
    (blocks : CompleteConflictBlocks b base left right) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (unit : (conflictDeterminantSum b base left right).natAbs = 1) :
    left.length + right.length = 3 * cornerConflictRank b base left right := by
  induction blocks with
  | nil => simp [cornerConflictRank, cornerConflictRankFrom]
  | @cons left₁ left₂ right₁ right₂ leftPos rightPos complete zero₁₂ zero₂₁ rest ih =>
    rw [conflictDeterminantSum_block_diagonal b base side one left₁ left₂ right₁ right₂ nd
      leftSide rightSide zero₁₂ zero₂₁, Int.natAbs_mul] at unit
    have first := Nat.eq_one_of_mul_eq_one_right unit
    have second := Nat.eq_one_of_mul_eq_one_left unit
    rw [conflictDeterminantSum_complete b base left₁ right₁ complete] at first
    have sizes := complete_conflict_block_sizes_of_unit _ _ leftPos rightPos first
    have size : left₁.length + right₁.length = 3 := by omega
    have restND := ((List.sublist_append_right left₁ left₂).append
      (List.sublist_append_right right₁ right₂)).nodup nd
    have tail := ih restND (fun i hi => leftSide i (List.mem_append_right _ hi))
      (fun j hj => rightSide j (List.mem_append_right _ hj)) second
    rw [cornerConflictRank_block_diagonal b base left₁ left₂ right₁ right₂ zero₁₂ zero₂₁,
      cornerConflictRank_of_complete b base left₁ right₁ complete,
      ite_eq_right (not_or.mpr ⟨List.length_pos_iff.mp leftPos, List.length_pos_iff.mp rightPos⟩)]
    simp only [List.length_append]
    omega

/-- An all-loop unit-Jones knot of rank at most four with only complete
bipartite conflict components is covered by the twelve-crossing detector. -/
theorem detects_of_all_loop_complete_conflict_blocks (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    {left right : List (Fin b.word.length)}
    (lp : (cornerLoopSide b base side).Perm left)
    (rp : (cornerLoopSide b base (!side)).Perm right)
    (blocks : CompleteConflictBlocks b base left right)
    (rank : cornerConflictRank b base left right ≤ 4) : IsUnknot b := by
  have partition := all_loops_side_partition b base side allLoops
  have nd := partition.nodup_iff.mpr (List.nodup_finRange _)
  have reorder := lp.append rp
  have one := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have determinant := unit_conflict_determinant b knot base side allLoops unit
  change conflictDeterminantSum b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 1 ∨
    conflictDeterminantSum b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = -1 at determinant
  rw [conflictDeterminantSum_perm b base side lp rp nd (fun _ => mem_cornerLoopSide.mp)
    (fun _ => mem_cornerLoopSide.mp)] at determinant
  have size := complete_conflict_blocks_length_eq_triple_rank b base side one blocks (reorder.nodup_iff.mp nd)
    (fun i hi => mem_cornerLoopSide.mp (lp.mem_iff.mpr hi))
    (fun j hj => mem_cornerLoopSide.mp (rp.mem_iff.mpr hj)) (Int.natAbs_eq_iff.mpr determinant)
  have whole := (reorder.symm.trans partition).length_eq
  simp only [List.length_append, List.length_finRange] at whole
  exact TwelveCrossing.detects_for_word_length_le_twelve b (by omega) knot unit

end Jones.Khovanov.Adequacy
