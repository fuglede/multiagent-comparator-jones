import Proofs.MatrixTraceDerivatives
import Proofs.FourStrandTrace
import Proofs.IntegerLaurentRing

/-! Fifth powers of the two four-strand trace blocks satisfy a Laurent
coefficient Frobenius congruence modulo five. -/

namespace Jones.MatrixTraceDerivatives

open Lean.Grind FiniteRingSum

variable {K : Type} [CommRing K]

theorem matrixTrace_fifth_factor_fin3 (A : SqMatrix (Fin 3) K) :
    ∃ r : K, matrixTrace ([0,1,2] : List (Fin 3)) (matrixPositivePower [0,1,2] A 4) =
      (matrixTrace [0,1,2] A)^5 + 5*r := by
  let s := matrixTrace [0,1,2] A
  let p := A 0 0*A 1 1-A 0 1*A 1 0 +
    (A 0 0*A 2 2-A 0 2*A 2 0)+(A 1 1*A 2 2-A 1 2*A 2 1)
  let d := A 0 0*(A 1 1*A 2 2-A 1 2*A 2 1) -
    A 0 1*(A 1 0*A 2 2-A 1 2*A 2 0) +
    A 0 2*(A 1 0*A 2 1-A 1 1*A 2 0)
  refine ⟨-(s^3*p)+s*p^2+s^2*d-p*d, ?_⟩
  simp only [s, p, d, matrixPositivePower, matrixTrace, matrixMul, sumOver, List.foldr_cons,
    List.foldr_nil, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, Semiring.add_zero]
  grind only

/-- The fifth trace of a two-dimensional matrix depends on its trace
and determinant by the quadratic Newton identity. -/
theorem matrixTrace_fifth_pairing (A : SqMatrix Jones.TL₄.Pairing K) :
    let x := matrixTrace [.parallel,.nested] A
    let d := A .parallel .parallel*A .nested .nested-A .parallel .nested*A .nested .parallel
    matrixTrace [.parallel,.nested] (matrixPositivePower [.parallel,.nested] A 4) =
      x^5-5*(x^3*d)+5*(x*d^2) := by
  simp only [matrixPositivePower,matrixTrace,matrixMul,sumOver,List.foldr_cons,List.foldr_nil,
    Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Semiring.add_zero]
  grind only

theorem matrixTrace_fifth_factor_pairing (A : SqMatrix Jones.TL₄.Pairing K) :
    ∃ r : K, matrixTrace [.parallel,.nested] (matrixPositivePower [.parallel,.nested] A 4) =
      (matrixTrace [.parallel,.nested] A)^5+5*r := by
  let x := matrixTrace [.parallel,.nested] A
  let d := A .parallel .parallel*A .nested .nested-A .parallel .nested*A .nested .parallel
  refine ⟨-(x^3*d)+x*d^2, ?_⟩
  rw [matrixTrace_fifth_pairing]
  change x^5-5*(x^3*d)+5*(x*d^2) = x^5+5*(-(x^3*d)+x*d^2)
  grind only

end Jones.MatrixTraceDerivatives

namespace Jones.SparseLaurent

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private def scaleDegreeFive (p : Polynomial) : Polynomial :=
  p.map fun (e,c) => (5*e,c)

private theorem coefficient_scaleDegreeFive (p : Polynomial) (e : Int) :
    coefficient (scaleDegreeFive p) (5*e) = coefficient p e := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨degree,c⟩ := term
    change (if 5*e = 5*degree then c else 0)+coefficient (scaleDegreeFive p) (5*e) =
      (if e = degree then c else 0)+coefficient p e
    simp only [show 5*e = 5*degree ↔ e = degree by omega, ih]

private theorem five_dvd_fifth_sub_self (c : Int) : (5 : Int) ∣ c^5-c := by
  let r := c % 5
  have reduced : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by dsimp [r]; omega
  have atResidue : (5 : Int) ∣ r^5-r := by
    rcases reduced with h | h | h | h | h <;> rw [h] <;> decide
  have shift : (5 : Int) ∣ c-r := by dsimp [r]; omega
  have powers : (5 : Int) ∣ c^5-r^5 := by
    rw [show c^5-r^5 = (c-r)*(c^4+c^3*r+c^2*r^2+c*r^3+r^4) by grind only]
    exact Int.dvd_trans shift (Int.dvd_mul_right ..)
  rw [show c^5-c = (c^5-r^5)+(r^5-r)-(c-r) by omega]
  exact Int.dvd_sub (Int.dvd_add powers atResidue) shift

private theorem ofPolynomial_cons (e c : Int) (p : Polynomial) :
    ofPolynomial ((e,c)::p) = Int.cast c*monomial e+ofPolynomial p := by
  rw [← weightedEval_monomial ((e,c)::p), weightedEval_cons, weightedEval_monomial]

private theorem monomial_fifth (e : Int) : (monomial e)^5 = monomial (5*e) := by
  rw [show 5*e = e+e+e+e+e by omega]
  simp only [monomial_add, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]

private theorem fifth_factor (p : Polynomial) :
    ∃ r : Laurent, (ofPolynomial p)^5 = ofPolynomial (scaleDegreeFive p)+5*r := by
  induction p with
  | nil =>
    refine ⟨0, ?_⟩
    rw [← weightedEval_monomial []]
    change (0 : Laurent)^5 = ofPolynomial (scaleDegreeFive [])+5*0
    rw [show scaleDegreeFive [] = [] from rfl, ← weightedEval_monomial []]
    change (0 : Laurent)^5 = 0+5*0
    grind only
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    obtain ⟨r,hr⟩ := ih
    obtain ⟨z,hz⟩ := five_dvd_fifth_sub_self c
    let a : Laurent := Int.cast c*monomial e
    let b := ofPolynomial p
    have castPower : (Int.cast c : Laurent)^5 = Int.cast c+5*(Int.cast z) := by
      have eq : c^5 = c+5*z := by omega
      have lifted := congrArg (fun x : Int => (Int.cast x : Laurent)) eq
      rw [Ring.intCast_pow, Ring.intCast_add, Ring.intCast_mul] at lifted
      exact lifted
    have aPower : a^5 = Int.cast c*monomial (5*e)+5*(Int.cast z*monomial (5*e)) := by
      unfold a
      rw [CommSemiring.mul_pow, castPower, monomial_fifth]
      grind only
    have bPower : b^5 = ofPolynomial (scaleDegreeFive p)+5*r := hr
    let blend := a^4*b+2*a^3*b^2+2*a^2*b^3+a*b^4
    refine ⟨blend+Int.cast z*monomial (5*e)+r, ?_⟩
    rw [ofPolynomial_cons]
    change (a+b)^5 = ofPolynomial ((5*e,c)::scaleDegreeFive p)+5*(blend+Int.cast z*monomial (5*e)+r)
    rw [ofPolynomial_cons]
    calc
      (a+b)^5 = a^5+b^5+5*blend := by dsimp only [blend]; grind only
      _ = _ := by rw [aPower,bPower]; grind only

/-- A Laurent polynomial equal to a fifth power modulo five has, in
degree `5*e`, the same coefficient modulo five as the seed in degree `e`. -/
theorem dvd_coefficient_sub_of_fifth_factor (p q : Polynomial) (e : Int)
    (power : ∃ r : Laurent, ofPolynomial q = (ofPolynomial p)^5+5*r) :
    (5 : Int) ∣ coefficient q (5*e)-coefficient p e := by
  obtain ⟨r,hr⟩ := power
  obtain ⟨b,hb⟩ := fifth_factor p
  have eq : ofPolynomial q = ofPolynomial (scaleDegreeFive p)+5*(b+r) := by
    rw [hr,hb]
    grind only
  have entry := congrArg (fun v => laurentCoefficient v (5*e)) eq
  rw [laurentCoefficient_add, laurentCoefficient_ofPolynomial, laurentCoefficient_ofPolynomial,
    coefficient_scaleDegreeFive] at entry
  change _ = _+laurentCoefficient ((Int.cast (5 : Int) : Laurent)*(b+r)) (5*e) at entry
  rw [laurentCoefficient_int_mul] at entry
  exact ⟨laurentCoefficient (b+r) (5*e), by omega⟩

end Jones.SparseLaurent
