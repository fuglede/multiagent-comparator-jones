import Proofs.MatchingLaurentEvaluation
import Proofs.SixExcessResidual

/-!
# Exact Jones polynomials of the two residual six-excess braids
-/

namespace Jones.OverlapPartition

open BoundaryMatchingTransfer ExactEvaluator SparseLaurent

private theorem close_positive (m : Fin (131+1)) : 0 < Strands6.model.closes m := by
  have checked : ((List.finRange (131+1)).all fun state =>
      decide (0 < Strands6.model.closes state)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked m (List.mem_finRange m))

set_option maxRecDepth 8192 in
private theorem polynomial_a :
    matchingPolynomial Strands6.model sixExcessExceptionA.word = [(0,1)] := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem polynomial_b :
    matchingPolynomial Strands6.model sixExcessExceptionB.word = [(0,1)] := by
  decide +kernel

private theorem unit_of_matching (w : BraidWord 5)
    (computed : matchingPolynomial Strands6.model w = [(0,1)]) :
    jonesCoefficient ⟨5,w⟩ = oneCoefficient := by
  funext e
  rw [← matchingPolynomial_correct Strands6.model Strands6.vertical close_positive, computed]
  simp [coefficient, oneCoefficient]

theorem sixExcessExceptionA_unit : jonesCoefficient sixExcessExceptionA = oneCoefficient :=
  unit_of_matching _ polynomial_a

theorem sixExcessExceptionB_unit : jonesCoefficient sixExcessExceptionB = oneCoefficient :=
  unit_of_matching _ polynomial_b

/-- Jones detection at crossing excess at most six is equivalent to the
unknot claims for the two explicit residual braids. -/
theorem detects_six_excess_iff_two_exceptions :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      b.word.length ≤ b.gaps+6 → IsUnknot b) ↔
      IsUnknot sixExcessExceptionA ∧ IsUnknot sixExcessExceptionB := by
  constructor
  · intro detect
    exact ⟨detect _ sixExcessExceptionA_isKnot sixExcessExceptionA_unit (by decide +kernel),
      detect _ sixExcessExceptionB_isKnot sixExcessExceptionB_unit (by decide +kernel)⟩
  · rintro ⟨first,second⟩
    exact detects_six_excess_of_two_exceptions first second

end Jones.OverlapPartition
