import Proofs.SplitConflictRankTwoSecond
import Proofs.SixExcessDetection

/-! Detect four-type paths with a surviving first inward coefficient and a small core. -/
namespace Jones.Khovanov.Adequacy

/-- A unit-Jones knot with a four-type path core of at most seven
crossings is the unknot when the first inward coefficient survives. -/
theorem detects_of_unit_four_type_path_at_most_seven (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient)
    (removed leftEnd leftInner rightEnd rightInner : List (Fin b.word.length))
    (partition : (removed ++ ((leftEnd ++ leftInner) ++ (rightEnd ++ rightInner))).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ leftEnd ++ leftInner, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ rightEnd ++ rightInner, CornerLoop b base j ∧ crossingTag b base j = !side)
    (endsLeft : leftEnd ≠ []) (innerLeft : leftInner ≠ []) (endsRight : rightEnd ≠ []) (innerRight : rightInner ≠ [])
    (edges : ∀ i ∈ leftEnd ++ leftInner, ∀ j ∈ rightEnd ++ rightInner,
      CornerLoopConflict b base i j ↔ i ∉ leftEnd ∨ j ∉ rightEnd)
    (same : leftEnd.length = 1 ↔ rightEnd.length = 1)
    (shortCore : b.word.length ≤ removed.length + 7) : IsUnknot b := by
  have excess := (excess_bounds_of_unit_four_type_path b knot base side unit removed leftEnd leftInner rightEnd rightInner
    partition isolated leftSide rightSide endsLeft innerLeft endsRight innerRight edges same).2.2 shortCore
  exact Jones.detectsUnknot_of_excess_le_six b knot unit excess

/-- A four-type path with one crossing of each type detects the unknot,
regardless of the number of isolated crossings. -/
theorem detects_of_unit_four_crossing_path (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient)
    (removed leftEnd leftInner rightEnd rightInner : List (Fin b.word.length))
    (partition : (removed ++ ((leftEnd ++ leftInner) ++ (rightEnd ++ rightInner))).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ leftEnd ++ leftInner, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ rightEnd ++ rightInner, CornerLoop b base j ∧ crossingTag b base j = !side)
    (endsLeft : leftEnd ≠ []) (innerLeft : leftInner ≠ []) (endsRight : rightEnd ≠ []) (innerRight : rightInner ≠ [])
    (edges : ∀ i ∈ leftEnd ++ leftInner, ∀ j ∈ rightEnd ++ rightInner,
      CornerLoopConflict b base i j ↔ i ∉ leftEnd ∨ j ∉ rightEnd)
    (shortCore : b.word.length ≤ removed.length + 4) : IsUnknot b := by
  have total := partition.length_eq
  simp only [List.length_append, List.length_finRange] at total
  have l := List.length_pos_iff.mpr endsLeft
  have li := List.length_pos_iff.mpr innerLeft
  have r := List.length_pos_iff.mpr endsRight
  have ri := List.length_pos_iff.mpr innerRight
  have leftOne : leftEnd.length = 1 := by omega
  have rightOne : rightEnd.length = 1 := by omega
  exact detects_of_unit_four_type_path_at_most_seven b knot base side unit removed leftEnd leftInner rightEnd rightInner
    partition isolated leftSide rightSide endsLeft innerLeft endsRight innerRight edges
    ⟨fun _ => rightOne, fun _ => leftOne⟩ (by omega)

end Jones.Khovanov.Adequacy
