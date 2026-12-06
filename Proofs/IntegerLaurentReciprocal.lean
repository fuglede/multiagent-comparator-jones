import Proofs.IntegerLaurentRing

/-!
# Inverting the variable in an integer Laurent polynomial

The substitution `u ↦ u⁻¹` reverses exponents while preserving products.
It lets upper degree bounds also control coefficients at the lower end.
-/

namespace Jones.SparseLaurent

open Lean.Grind

/-- Reverse every exponent in a sparse Laurent list. -/
def reverseExponents (p : Polynomial) : Polynomial := p.map fun (e,c) => (-e,c)

private theorem inverse_zpow (t : Rat) (n : Int) : (t⁻¹)^n = t^(-n) := by
  cases n with
  | ofNat m =>
    change (t⁻¹)^((m : Nat) : Int) = t^(-((m : Nat) : Int))
    rw [Rat.zpow_neg,Rat.zpow_natCast,Rat.zpow_natCast,Field.inv_pow]
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1 : Nat) : Int) by omega]
    simp only [Rat.zpow_neg,Int.neg_neg,Rat.zpow_natCast,← Field.inv_pow,Rat.inv_inv]

private theorem evaluate_reverseExponents (t : Rat) (p : Polynomial) :
    evaluate t (reverseExponents p) = evaluate t⁻¹ p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    change (c:Rat)*t^(-e)+evaluate t (reverseExponents p) = (c:Rat)*(t⁻¹)^e+evaluate t⁻¹ p
    rw [inverse_zpow,ih]

private def inverseParameter (t : Parameter) : Parameter :=
  ⟨t.val⁻¹,fun zero => by have h := Rat.mul_inv_cancel t.val t.property; rw [zero,Rat.mul_zero] at h; contradiction⟩

/-- Evaluate a Laurent polynomial after inverting its variable. -/
def reciprocal (p : Laurent) : Laurent := ⟨fun t => p.val (inverseParameter t),by
  obtain ⟨terms,h⟩ := p.property
  refine ⟨reverseExponents terms,?_⟩
  funext t
  rw [h,evaluate_reverseExponents]
  rfl⟩

theorem reciprocal_ofPolynomial (p : Polynomial) : reciprocal (ofPolynomial p) = ofPolynomial (reverseExponents p) := by
  apply ext_value
  intro t
  exact (evaluate_reverseExponents t.val p).symm

theorem reciprocal_add (p q : Laurent) : reciprocal (p+q) = reciprocal p+reciprocal q := rfl

theorem reciprocal_mul (p q : Laurent) : reciprocal (p*q) = reciprocal p*reciprocal q := rfl

theorem reciprocal_neg (p : Laurent) : reciprocal (-p) = -reciprocal p := rfl

theorem reciprocal_one : reciprocal (1 : Laurent) = 1 := rfl

theorem reciprocal_pow (p : Laurent) (n : Nat) : reciprocal (p^n) = (reciprocal p)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,reciprocal_one,Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ,reciprocal_mul,ih,Semiring.pow_succ]

theorem reciprocal_monomial (d : Int) : reciprocal (monomial d) = monomial (-d) := by
  rw [monomial,reciprocal_ofPolynomial]
  rfl

private theorem coefficient_reverseExponents (p : Polynomial) (e : Int) :
    coefficient (reverseExponents p) e = coefficient p (-e) := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨d,c⟩ := term
    change (if e = -d then c else 0)+coefficient (reverseExponents p) e =
      (if -e = d then c else 0)+coefficient p (-e)
    simp [ih,show (e = -d) ↔ (-e = d) by omega]

theorem laurentCoefficient_reciprocal (p : Laurent) (e : Int) :
    laurentCoefficient (reciprocal p) e = laurentCoefficient p (-e) := by
  obtain ⟨terms,h⟩ := p.property
  have pEq : p = ofPolynomial terms := ext_value fun t => congrFun h t
  rw [pEq,reciprocal_ofPolynomial,laurentCoefficient_ofPolynomial,laurentCoefficient_ofPolynomial]
  exact coefficient_reverseExponents terms e

end Jones.SparseLaurent
