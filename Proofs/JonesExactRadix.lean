import Proofs.JonesCoefficientMagnitude
import Proofs.JonesCoefficientSupport
import Proofs.LaurentRadix
import Proofs.ExactJonesEvaluator

/-! A large integer value can identify the exact Jones Laurent polynomial. -/

namespace Jones

open CoefficientMagnitude CoefficientSupport ExactEvaluator SparseLaurent

/-- Evaluating the Jones polynomial at a radix strictly larger than its
coefficient bound plus one certifies unit Jones when the value is one. -/
theorem jones_unit_of_large_evaluation (b : Braid) (base : Int)
    (sufficient : 2^(b.gaps+2*b.word.length)+1 < base.natAbs)
    (test : evaluate (base : Rat) (referencePolynomial b) = 1) : jonesCoefficient b = oneCoefficient := by
  let diff := addShift (referencePolynomial b) [(0,1)] 0 (-1)
  have coefficient_diff (e : Int) : coefficient diff e = jonesCoefficient b e - oneCoefficient e := by
    rw [coefficient_addShift,referencePolynomial_correct]
    simp [coefficient,oneCoefficient,Int.sub_eq_add_neg]
  have nonzero : base ≠ 0 := by intro eq; simp [eq] at sufficient
  have hbase : (base : Rat) ≠ 0 := by
    intro eq
    exact nonzero (Rat.intCast_inj.mp (eq.trans Rat.intCast_zero.symm))
  have bounded (e : Int) : (coefficient diff e).natAbs < base.natAbs := by
    rw [coefficient_diff]
    have triangle := Int.natAbs_sub_le (jonesCoefficient b e) (oneCoefficient e)
    have left := jones_coefficient_bound b e
    have right : (oneCoefficient e).natAbs ≤ 1 := by unfold oneCoefficient; split <;> decide
    omega
  let lo := (exponentInterval b).1
  let hi := (exponentInterval b).2
  let width := (hi+1-lo).toNat
  have ends : lo ≤ 0 ∧ 0 ≤ hi := exponentInterval_has_zero b
  have top : lo + (width : Int) = hi+1 := by unfold width; omega
  have outside (e : Int) (out : e < lo ∨ lo+(width : Int) ≤ e) : coefficient diff e = 0 := by
    rw [coefficient_diff, jonesCoefficient_outside b e (by
      rw [top] at out
      exact out.imp id (by omega))]
    have ne : e ≠ 0 := by omega
    simp [oneCoefficient,ne]
  have zero : evaluate (base : Rat) diff = 0 := by
    unfold diff
    rw [evaluate_addShift _ hbase,test]
    simp [evaluate,Rat.add_zero,Rat.mul_one]
    decide +kernel
  have cert := coefficients_zero_of_large_radix diff base lo width nonzero bounded outside zero
  funext e
  have eq := cert e
  rw [coefficient_diff] at eq
  omega

end Jones
