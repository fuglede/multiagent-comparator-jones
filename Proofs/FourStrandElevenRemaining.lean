import Proofs.FourStrandElevenPackedCover
import Proofs.MatchingLaurentEvaluation
import Proofs.MatchingTable4

/-! Exact Jones polynomials and knot-closure checks for the three remaining words. -/

namespace Jones.FourStrandEleven

open FourStrandNine (Word)
open BoundaryMatchingTransfer SparseLaurent

private theorem close_positive (m : Fin (13+1)) : 0 < Strands4.model.closes m := by
  have checked : ((List.finRange (13+1)).all fun state =>
      decide (0 < Strands4.model.closes state)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked m (List.mem_finRange m))

private def passes (w : Word) : Bool :=
  w.length == 11 &&
    ClosurePermutation.cycleCount (w.map Crossing.index) == 1 &&
    matchingPolynomial Strands4.model w == [(0,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem remaining_pass : remainingRepresentatives.all passes = true := by
  decide +kernel

/-- Each outstanding representative has eleven crossings, a knot closure
and normalized Jones polynomial one. -/
theorem remaining_checked (w : Word) (listed : w ∈ remainingRepresentatives) :
    w.length = 11 ∧ IsKnot ⟨3,w⟩ ∧ jonesCoefficient ⟨3,w⟩ = oneCoefficient := by
  have checked := List.all_eq_true.mp remaining_pass w listed
  simp only [passes,Bool.and_eq_true,beq_iff_eq] at checked
  obtain ⟨⟨length,cycles⟩,poly⟩ := checked
  refine ⟨length,(CoxeterBraid.isKnot_iff_closureCount _).mpr ?_,?_⟩
  · rw [CoxeterBraid.closureCount_eq_cycleCount]
    exact cycles
  · funext e
    rw [← matchingPolynomial_correct Strands4.model Strands4.vertical close_positive,poly]
    simp [coefficient,oneCoefficient]

/-- With the cover checked, eleven-crossing detection is equivalent to
the three remaining unknot claims. -/
theorem detects_eleven_iff_remaining
    (covered : FourStrandMinimalOrder.roots.all coveredRoot = true) :
    (∀ b : Braid, b.word.length ≤ 11 → IsKnot b →
      jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
      ∀ w ∈ remainingRepresentatives, IsUnknot ⟨3,w⟩ := by
  constructor
  · intro detect w listed
    obtain ⟨length,knot,unit⟩ := remaining_checked w listed
    exact detect ⟨3,w⟩ (Nat.le_of_eq length) knot unit
  · intro finish b length knot unit
    rcases reduce_eleven_crossings_of_packed_cover covered b length knot unit with done |
      ⟨w,listed,equiv⟩
    · exact done
    · exact equiv.mpr (finish w listed)

end Jones.FourStrandEleven
