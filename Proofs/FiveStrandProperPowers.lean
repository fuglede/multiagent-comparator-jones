import Proofs.FiveStrandPowerDivisibility
import Proofs.TaylorFour
import Proofs.ReciprocalPower
import Proofs.SmallTraceFrobenius
import Proofs.SingletonWidthReduction
import Init.GrindInstances.Ring.Fin

/-! Proper powers on five strands are incompatible with knot closure and
unit Jones polynomial. A second-derivative condition leaves exponents
`2`, `3`, and `6`. The local Laurent identities in characteristics two
and three exclude squares and cubes by examining degrees three and four
in `t-1`, respectively. -/

namespace Jones.TL₅

open Lean.Grind SparseLaurent MatrixTraceDerivatives TaylorFour

attribute [local instance] Lean.Grind.Ring.intCast

private abbrev weight {K : Type} [CommRing K] : Int → TaylorFour K :=
  ReciprocalPower.power parameter reciprocal

private theorem weight_multiplicative {K : Type} [CommRing K] (a b : Int) :
    (weight (a+b) : TaylorFour K) = weight a * weight b :=
  ReciprocalPower.power_add parameter reciprocal parameter_mul_reciprocal a b

private theorem weight_c0 {K : Type} [CommRing K] (e : Int) : (weight e : TaylorFour K).c0 = 1 := by
  have natPow (r : TaylorFour K) (hr : r.c0 = 1) (n : Nat) : (r^n).c0 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Semiring.pow_succ, coeff_zero_mul, ih, hr, Semiring.one_mul]
  cases e with
  | ofNat n => exact natPow parameter rfl n
  | negSucc n => exact natPow reciprocal rfl (n+1)

private theorem weightedEval_taylor_c0 {K : Type} [CommRing K] (p : Polynomial) :
    (weightedEval weight p : TaylorFour K).c0 = weightedEval (fun _ => (1 : K)) p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    simp only [weightedEval_cons, coeff_zero_add, coeff_zero_mul, weight_c0, ih]
    rfl

private theorem burau_taylor_c0 {K : Type} [CommRing K] (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    (standardBurauTrace4 parameter reciprocal w : TaylorFour K).c0 = -1 := by
  have expand := weightedEval_burauTracePolynomial (weight (K := K)) (ReciprocalPower.power_zero ..)
    weight_multiplicative w
  simp only [weight, ReciprocalPower.power_one, ReciprocalPower.power_neg_one] at expand
  rw [← expand, weightedEval_taylor_c0, weightedEval_burauTracePolynomial _ rfl]
  · exact standardBurauTrace4_at_one_of_knot w knot
  · intro a b
    exact (Semiring.one_mul _).symm

private theorem no_unitJones_square (w : BraidWord 4)
    (knot : IsKnot ⟨4,(List.replicate 2 w).flatten⟩)
    (unit : jonesCoefficient ⟨4,(List.replicate 2 w).flatten⟩ = oneCoefficient) : False := by
  let p := (List.replicate 2 w).flatten
  let t : TaylorFour (Fin 2) := parameter
  let ti : TaylorFour (Fin 2) := reciprocal
  let b := standardBurauTrace4 t ti w
  let c := oneThroughLaurentTrace t ti w
  let r : TaylorFour (Fin 2) := weight (-(writhe w/2))
  have e := unitJones_traceConstraintInRing (weight (K := Fin 2))
    (ReciprocalPower.power_zero ..) weight_multiplicative p knot unit
  simp only [weight, ReciprocalPower.power_one, ReciprocalPower.power_neg_one] at e
  change (t+ti)*(t+ti)-1+(t+ti)*standardBurauTrace4 t ti p+oneThroughLaurentTrace t ti p = _ at e
  have traces := wordPower_traces t ti w 1
  have char : (2 : TaylorFour (Fin 2)) = 0 := by decide +kernel
  rw [traces.1, traces.2, matrixTrace_square_fin4 _ char, matrixTrace_square_fin5 _ char,
    burauWordMatrix_trace, throughWordMatrix_trace, negativeHalfWrithe_power w 2 knot,
    ReciprocalPower.power_mul_nat _ _ (parameter_mul_reciprocal (K := Fin 2))] at e
  have project := congrArg (fun x : TaylorFour (Fin 2) => x.c3) e
  change ((t+ti)*(t+ti)-1+(t+ti)*b^2+c^2).c3 = (r^2).c3 at project
  have b0 := burau_taylor_c0 (K := Fin 2) w (ClosurePermutation.isKnot_of_power w 2 knot)
  have left := normalized_square_c3 b c (by decide +kernel) b0
  change ((t+ti)*(t+ti)-1+(t+ti)*b^2+c^2).c3 = 1 at left
  rw [left, square_c3_char_two r (by decide +kernel)] at project
  exact (by decide +kernel : (1 : Fin 2) ≠ 0) project

private theorem no_unitJones_cube (w : BraidWord 4)
    (knot : IsKnot ⟨4,(List.replicate 3 w).flatten⟩)
    (unit : jonesCoefficient ⟨4,(List.replicate 3 w).flatten⟩ = oneCoefficient) : False := by
  let p := (List.replicate 3 w).flatten
  let t : TaylorFour (Fin 3) := parameter
  let ti : TaylorFour (Fin 3) := reciprocal
  let b := standardBurauTrace4 t ti w
  let c := oneThroughLaurentTrace t ti w
  let r : TaylorFour (Fin 3) := weight (-(writhe w/2))
  have e := unitJones_traceConstraintInRing (weight (K := Fin 3))
    (ReciprocalPower.power_zero ..) weight_multiplicative p knot unit
  simp only [weight, ReciprocalPower.power_one, ReciprocalPower.power_neg_one] at e
  change (t+ti)*(t+ti)-1+(t+ti)*standardBurauTrace4 t ti p+oneThroughLaurentTrace t ti p = _ at e
  have traces := wordPower_traces t ti w 2
  have char : (3 : TaylorFour (Fin 3)) = 0 := by decide +kernel
  rw [traces.1, traces.2, matrixTrace_cube_fin4 _ char, matrixTrace_cube_fin5 _ char,
    burauWordMatrix_trace, throughWordMatrix_trace, negativeHalfWrithe_power w 3 knot,
    ReciprocalPower.power_mul_nat _ _ (parameter_mul_reciprocal (K := Fin 3))] at e
  have project := congrArg (fun x : TaylorFour (Fin 3) => x.c4) e
  change ((t+ti)*(t+ti)-1+(t+ti)*b^3+c^3).c4 = (r^3).c4 at project
  have b0 := burau_taylor_c0 (K := Fin 3) w (ClosurePermutation.isKnot_of_power w 3 knot)
  have left := normalized_cube_c4 b c (by decide +kernel) b0
  change ((t+ti)*(t+ti)-1+(t+ti)*b^3+c^3).c4 = 1 at left
  rw [left, cube_c4_char_three r (by decide +kernel)] at project
  exact (by decide +kernel : (1 : Fin 3) ≠ 0) project

/-- A proper five-strand power that closes to a knot has nonunit Jones polynomial. -/
theorem not_unitJones_of_proper_power (w : BraidWord 4) (m : Nat) (proper : 1 < m)
    (knot : IsKnot ⟨4,(List.replicate m w).flatten⟩) :
    jonesCoefficient ⟨4,(List.replicate m w).flatten⟩ ≠ oneCoefficient := by
  intro unit
  rcases powerExponent_cases_of_unitJones w m knot unit with rfl | rfl | rfl | rfl
  · omega
  · exact no_unitJones_square w knot unit
  · exact no_unitJones_cube w knot unit
  · have square : (List.replicate 6 w).flatten =
        (List.replicate 2 (List.replicate 3 w).flatten).flatten := by
      simp [List.replicate_succ, List.append_assoc]
    rw [square] at knot unit
    exact no_unitJones_square (List.replicate 3 w).flatten knot unit

/-- A unit-Jones knot has no five-strand proper-power representative under Markov equivalence. -/
theorem not_markov_proper_power_of_unitJones {b : Braid} (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (w : BraidWord 4) (m : Nat) (proper : 1 < m) :
    ¬ MarkovEquivalent b ⟨4,(List.replicate m w).flatten⟩ := by
  intro move
  have knotPower := SingletonCut.isKnot_of_markov move knot
  have unitPower := (jonesCoefficient_markov move).symm.trans unit
  exact not_unitJones_of_proper_power w m proper knotPower unitPower

end Jones.TL₅
