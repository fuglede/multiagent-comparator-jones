import Proofs.AllLoopCornerExcess
import Proofs.FourExcessDetection

/-! Jones detection at an all-loop corner with binary conflict rank at most one. -/
namespace Jones.Khovanov.Adequacy

/-- At an all-loop corner without a nonzero two-by-two conflict minor,
unit Jones polynomial forces the closure to be the unknot. -/
theorem detects_of_all_loops_of_no_conflict_minor (b : Braid) (knot : IsKnot b)
    (base : Bool) (unit : jonesCoefficient b = oneCoefficient)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (noMinor : ¬ HasNonzeroConflictMinor b base (List.finRange b.word.length)) : IsUnknot b := by
  rcases isUnknot_or_excess_le_four_of_all_loops_of_no_conflict_minor b knot base unit allLoops noMinor with
    detected | short
  · exact detected
  · exact detectsUnknot_of_excess_le_four b knot unit short

/-- The nonisolated crossings may form any complete bipartite graph. -/
theorem detects_of_all_loops_of_complete_nonisolated_conflicts (b : Braid) (knot : IsKnot b)
    (base : Bool) (unit : jonesCoefficient b = oneCoefficient)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (complete : LoopConflictsCompleteBetweenNonisolated b base (List.finRange b.word.length)) : IsUnknot b :=
  detects_of_all_loops_of_no_conflict_minor b knot base unit allLoops
    ((no_nonzero_conflict_minor_iff_complete b base _).mpr complete)

/-- Any all-loop corner of a unit-Jones counterexample contains a
four-crossing witness to at least two merges. -/
theorem has_conflict_minor_of_counterexample_all_loops (b : Braid) (knot : IsKnot b)
    (base : Bool) (unit : jonesCoefficient b = oneCoefficient)
    (nontrivial : ¬ IsUnknot b) (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    HasNonzeroConflictMinor b base (List.finRange b.word.length) := by
  apply Classical.byContradiction
  exact fun noMinor => nontrivial (detects_of_all_loops_of_no_conflict_minor b knot base unit allLoops noMinor)

end Jones.Khovanov.Adequacy
