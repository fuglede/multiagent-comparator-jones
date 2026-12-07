import Proofs.FiveStrandTracePowers
import Proofs.IntegerLaurentRing

/-! Divisibility of Laurent coefficients of the Euler derivatives of the
traces of five-strand braid powers. -/

namespace Jones.TL₅

open Lean.Grind MatrixTraceDerivatives SparseLaurent
attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

private def eulerJet (e : Int) : FirstJet Laurent := ⟨monomial e, Int.cast e*monomial e⟩

private theorem eulerJet_zero : eulerJet 0 = 1 := by
  unfold eulerJet
  rw [monomial_zero, Ring.intCast_zero, Semiring.zero_mul]
  rfl

private theorem eulerJet_add (a b : Int) : eulerJet (a+b) = eulerJet a*eulerJet b := by
  change FirstJet.mk (monomial (a+b)) (Int.cast (a+b)*monomial (a+b)) =
    FirstJet.mk (monomial a*monomial b) (monomial a*(Int.cast b*monomial b)+Int.cast a*monomial a*monomial b)
  rw [monomial_add, Ring.intCast_add]
  congr 1
  grind only

private def eulerPolynomial (p : Polynomial) : Polynomial := p.map fun (e,c) => (e,e*c)

private theorem coefficient_eulerPolynomial (p : Polynomial) (e : Int) :
    coefficient (eulerPolynomial p) e = e*coefficient p e := by
  induction p with
  | nil => simp [eulerPolynomial, coefficient]
  | cons term p ih =>
    obtain ⟨j,c⟩ := term
    change (if e=j then j*c else 0)+coefficient (eulerPolynomial p) e =
      e*((if e=j then c else 0)+coefficient p e)
    rw [ih]
    by_cases h : e=j <;> simp [h, Int.mul_add]

private theorem eulerJet_weightedEval (p : Polynomial) :
    (weightedEval eulerJet p).slope = ofPolynomial (eulerPolynomial p) := by
  rw [← weightedEval_monomial]
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    change (weightedEval eulerJet ((e,c)::p)).slope = weightedEval monomial ((e,e*c)::eulerPolynomial p)
    rw [weightedEval_cons, jetSlope_add, jetSlope_mul, ih, weightedEval_cons]
    change Int.cast c*(Int.cast e*monomial e)+0*monomial e+weightedEval monomial (eulerPolynomial p) =
      Int.cast (e*c)*monomial e+weightedEval monomial (eulerPolynomial p)
    rw [Ring.intCast_mul]
    grind only

private theorem dvd_eulerCoefficient_of_trace_power {I : Type} (indices : List I)
    (A : SqMatrix I (FirstJet Laurent)) (p : Polynomial) (n : Nat)
    (trace : weightedEval eulerJet p = matrixTrace indices (matrixPositivePower indices A n)) (e : Int) :
    (n+1 : Int) ∣ e*coefficient p e := by
  obtain ⟨q,factor⟩ := trace_slope_power_factor indices A n
  have slope := congrArg (fun x : FirstJet Laurent => x.slope) trace
  rw [eulerJet_weightedEval, factor] at slope
  have cast : (n : Laurent)+1 = (Int.cast (n+1 : Int) : Laurent) := by
    rw [Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_one]
  rw [cast] at slope
  have entry := congrArg (fun x => laurentCoefficient x e) slope
  rw [laurentCoefficient_ofPolynomial, coefficient_eulerPolynomial, laurentCoefficient_int_mul] at entry
  exact ⟨_,entry⟩

/-- In a trace polynomial of an `n`th power, `n` divides the coefficient
at each degree multiplied by its degree, for both five-strand blocks. -/
theorem power_dvd_eulerTraceCoefficients (w : BraidWord 4) (n : Nat) (positive : 0 < n) (e : Int) :
    let power := (List.replicate n w).flatten
    (n : Int) ∣ e*coefficient (burauTracePolynomial power) e ∧
      (n : Int) ∣ e*coefficient (oneThroughTracePolynomial power) e := by
  cases n with
  | zero => omega
  | succ n =>
    let power := (List.replicate (n+1) w).flatten
    have hb := weightedEval_burauTracePolynomial eulerJet eulerJet_zero eulerJet_add power
    have hc := weightedEval_oneThroughTracePolynomial eulerJet eulerJet_zero eulerJet_add power
    obtain ⟨rb,rc⟩ := wordPower_traces (eulerJet 1) (eulerJet (-1)) w n
    exact ⟨dvd_eulerCoefficient_of_trace_power _ _ _ n (hb.trans rb) e,
      dvd_eulerCoefficient_of_trace_power _ _ _ n (hc.trans rc) e⟩

end Jones.TL₅
