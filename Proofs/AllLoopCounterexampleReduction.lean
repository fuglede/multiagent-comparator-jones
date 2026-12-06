import Proofs.AllLoopRepresentative
import Proofs.AllLoopRankOneDetection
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

end Jones.Khovanov.Adequacy
