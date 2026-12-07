import Proofs.AllLoopInwardBounds
import Proofs.SplitConflictRankTwo

/-! A loop at the opposite corner of a one-circle diagram is an essential
row or column of its all-loop conflict matrix. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

private theorem rankFrom_snoc (b : Braid) (base : Bool) (left seen tail : List (Fin b.word.length))
    (i : Fin b.word.length) :
    cornerConflictRankFrom b base left seen (tail ++ [i]) =
      cornerConflictRankFrom b base left seen tail +
        (if CornerConflictColumnSpan b base left (seen ++ tail) i then 0 else 1) := by
  induction tail generalizing seen with
  | nil => simp [cornerConflictRankFrom]
  | cons j rest ih =>
    simp only [List.cons_append, cornerConflictRankFrom, ih, List.append_assoc, List.nil_append]
    omega

/-- Deleting a column changes the rank by one exactly when that column
lies outside the span of the surviving columns. -/
theorem cornerConflictRank_erase_right (b : Braid) (base side : Bool)
    {left right : List (Fin b.word.length)} (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    {i : Fin b.word.length} (hi : i ∈ right) :
    cornerConflictRank b base left right =
      cornerConflictRank b base left (right.erase i) +
        (if CornerConflictColumnSpan b base left (right.erase i) i then 0 else 1) := by
  have order : right.Perm (right.erase i ++ [i]) :=
    (List.perm_cons_erase hi).trans (List.perm_append_comm (l₁ := [i]))
  rw [cornerConflictRank_eq_of_side_perms b base side (List.Perm.refl left) order nd leftSide rightSide]
  unfold cornerConflictRank
  rw [rankFrom_snoc, List.nil_append]

private theorem whole_switch_code (b : Braid) (base : Bool) :
    switchedCode base (List.finRange b.word.length) = fun _ => !base := by
  funext j
  simp [switchedCode]

private theorem erased_switch_code (b : Braid) (base : Bool) (i : Fin b.word.length) :
    switchedCode base ((List.finRange b.word.length).erase i) = toggle (fun _ => !base) i := by
  have nd := List.nodup_finRange b.word.length
  funext j
  by_cases same : j = i
  · subst j
    simp [switchedCode, toggle, nd.not_mem_erase]
  · have mem : j ∈ (List.finRange b.word.length).erase i :=
      nd.mem_erase_iff.mpr ⟨same, List.mem_finRange j⟩
    simp [switchedCode, toggle, same, mem]

/-- At the opposite corner, a crossing on the column side is a loop
exactly when deleting it lowers the all-loop conflict rank. -/
theorem opposite_loop_iff_erase_right_rank_drop (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) {i : Fin b.word.length}
    (hi : i ∈ cornerLoopSide b base (!side)) :
    CornerLoop b (!base) i ↔
      cornerConflictRank b base (cornerLoopSide b base side) ((cornerLoopSide b base (!side)).erase i) + 1 =
        cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have part := all_loops_side_partition b base side allLoops
  have nd : (left ++ right).Nodup := part.nodup_iff.mpr (List.nodup_finRange _)
  have off : i ∉ left := by
    intro mem
    exact (List.nodup_append.mp nd).2.2 i mem i hi rfl
  have order : (left ++ right.erase i).Perm ((List.finRange b.word.length).erase i) := by
    have perm := part.erase i
    change ((left ++ right).erase i).Perm _ at perm
    rwa [List.erase_append_right _ off] at perm
  have lessND : (left ++ right.erase i).Nodup := ((List.Sublist.refl left).append List.erase_sublist).nodup nd
  have full := corner_loop_switch_count_eq_conflict_rank b base side left right nd
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp)
  have erased := corner_loop_switch_count_eq_conflict_rank b base side left (right.erase i) lessND
    (fun _ => mem_cornerLoopSide.mp) (fun _ hj => mem_cornerLoopSide.mp (List.erase_subset hj))
  rw [switched_of_perm base part, part.length_eq, whole_switch_code, List.length_finRange] at full
  rw [switched_of_perm base order, order.length_eq, erased_switch_code,
    List.length_erase_of_mem (List.mem_finRange i), List.length_finRange] at erased
  rw [cornerLoop_iff_tails, cornerRows, ← toggle_splits_iff b.word (fun _ => !base) i]
  change componentCount (rows b.word (fun _ => !base)) + 1 = componentCount (rows b.word (toggle (fun _ => !base) i)) ↔
    cornerConflictRank b base left (right.erase i) + 1 = cornerConflictRank b base left right
  have positive := i.isLt
  constructor <;> intro h <;> omega

/-- A column that becomes a loop at the opposite corner lies outside the
span of all remaining columns of the original conflict matrix. -/
theorem opposite_loop_column_outside_span (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) {i : Fin b.word.length}
    (hi : i ∈ cornerLoopSide b base (!side)) (oppositeLoop : CornerLoop b (!base) i) :
    ¬ CornerConflictColumnSpan b base (cornerLoopSide b base side) ((cornerLoopSide b base (!side)).erase i) i := by
  intro span
  have nd := (all_loops_side_partition b base side allLoops).nodup_iff.mpr (List.nodup_finRange _)
  have drop := (opposite_loop_iff_erase_right_rank_drop b base side allLoops hi).mp oppositeLoop
  have equal := cornerConflictRank_erase_right b base side nd
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp) hi
  rw [ite_eq_left span, Nat.add_zero] at equal
  omega

/-- A nontrivial unit-Jones knot with an all-loop corner has an essential
conflict column after choosing the side of an opposite loop. -/
theorem counterexample_has_essential_conflict_column (b : Braid) (knot : IsKnot b) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b) :
    ∃ (side : Bool) (i : Fin b.word.length), i ∈ cornerLoopSide b base (!side) ∧
      CornerLoop b (!base) i ∧
      ¬ CornerConflictColumnSpan b base (cornerLoopSide b base side) ((cornerLoopSide b base (!side)).erase i) i := by
  have someLoop : ∃ i : Fin b.word.length, CornerLoop b (!base) i := by
    apply Classical.byContradiction
    intro none
    exact nontrivial (detects_for_adequate_corner b knot (!base)
      (adequate_of_no_corner_loop b (!base) (fun i h => none ⟨i,h⟩)) unit)
  obtain ⟨i,oppositeLoop⟩ := someLoop
  let side := !(crossingTag b base i)
  have hi : i ∈ cornerLoopSide b base (!side) :=
    mem_cornerLoopSide.mpr ⟨allLoops i, by simp [side]⟩
  exact ⟨side,i,hi,oppositeLoop,opposite_loop_column_outside_span b base side allLoops hi oppositeLoop⟩

end Jones.Khovanov.Adequacy
