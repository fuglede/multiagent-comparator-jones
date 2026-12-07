import Proofs.FiveStrandBurauSixthRoot
import Proofs.FiveStrandFullTwist

/-!
Two unit-Jones full twists would force a Burau trace of modulus at least
five at a primitive sixth root. The positive Hermitian form bounds the
modulus by four.
-/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

private def timesSixthFactor (p : Polynomial) : Polynomial :=
  addShift (addShift [] p 0 (-1)) p 6 1

private theorem coefficients_bounded_above (p : Polynomial) :
    ∃ hi : Int, ∀ e : Int, hi < e → coefficient p e = 0 := by
  induction p with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons term p ih =>
    obtain ⟨d,c⟩ := term
    obtain ⟨hi,h⟩ := ih
    refine ⟨max d hi, fun e he => ?_⟩
    change (if e = d then c else 0)+coefficient p e = 0
    simp only [ite_eq_right (show e ≠ d by omega), h e (by omega), Int.zero_add]

private theorem coefficient_eq_of_nonRoots (p q : Polynomial)
    (equal : ∀ t : Rat, t ≠ 0 → t^6 ≠ 1 → evaluate t p = evaluate t q) :
    coefficient p = coefficient q := by
  have multiplied : coefficient (timesSixthFactor p) = coefficient (timesSixthFactor q) := by
    apply coefficient_eq_of_evaluations
    intro t ht
    have nil : evaluate t [] = 0 := rfl
    simp only [timesSixthFactor, evaluate_addShift _ ht, nil, Rat.intCast_one, Rat.intCast_neg,
      Rat.zpow_zero, show t^(6 : Int) = t^(6 : Nat) from rfl]
    by_cases h : t^6 = 1
    · rw [h]
      grind only
    · rw [equal t ht h]
  have recurrence (e : Int) :
      coefficient p (e-6) - coefficient q (e-6) = coefficient p e - coefficient q e := by
    have eq := congrFun multiplied e
    simp only [timesSixthFactor, coefficient_addShift, Int.sub_zero] at eq
    grind only
  have stable (e : Int) (n : Nat) :
      coefficient p (e+6*n) - coefficient q (e+6*n) = coefficient p e - coefficient q e := by
    induction n with
    | zero => simp
    | succ n ih =>
      have recur := recurrence (e+6*(n+1 : Nat))
      rw [show e+6*((n+1 : Nat) : Int)-6 = e+6*n by omega] at recur
      grind only
  obtain ⟨hp, bp⟩ := coefficients_bounded_above p
  obtain ⟨hq, bq⟩ := coefficients_bounded_above q
  funext e
  let n := (max hp hq - e + 1).toNat
  have positive : hp < e+6*n ∧ hq < e+6*n := by
    dsimp only [n]
    omega
  have eq := stable e n
  rw [bp _ positive.1, bq _ positive.2] at eq
  omega

private def traceBase : Polynomial := [(0,1),(4,1),(8,1),(12,1)]
private def traceCorrection : Polynomial := [(0,1),(2,-1),(4,1)]
private def traceCorrectionShifts : Polynomial :=
  addShift (addShift traceCorrection traceCorrection 12 1) traceCorrection 24 1

private def forcedTracePolynomial (h : Int) : Polynomial :=
  addShift (addShift [] traceBase (-11) (-1)) traceCorrectionShifts (h-29) 1

private theorem evaluate_forcedTracePolynomial (t : Rat) (ht : t ≠ 0) (h : Int) :
    evaluate t (forcedTracePolynomial h) =
      -(t⁻¹)^11*(1+t^4+t^8+t^12)+t^h*(t⁻¹)^29*(1-t^2+t^4)*(1+t^12+t^24) := by
  simp only [forcedTracePolynomial, traceCorrectionShifts, evaluate_addShift _ ht]
  simp only [traceBase, traceCorrection, evaluate, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.intCast_one, Rat.intCast_neg, Rat.zpow_zero]
  rw [show h-29 = h+(-29) by omega, Rat.zpow_add ht]
  have inv11 : t^(-11 : Int) = (t⁻¹)^11 := by
    rw [show (-11 : Int) = -(11 : Int) by rfl, Rat.zpow_neg]
    exact Field.inv_pow t 11
  have inv29 : t^(-29 : Int) = (t⁻¹)^29 := by
    rw [show (-29 : Int) = -(29 : Int) by rfl, Rat.zpow_neg]
    exact Field.inv_pow t 29
  rw [inv11, inv29]
  simp only [show t^(2 : Int) = t^(2 : Nat) from rfl,
    show t^(4 : Int) = t^(4 : Nat) from rfl, show t^(8 : Int) = t^(8 : Nat) from rfl,
    show t^(12 : Int) = t^(12 : Nat) from rfl, show t^(24 : Int) = t^(24 : Nat) from rfl]
  grind only

private theorem forcedTraceCoefficients (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m n : Int) (ordered : m < n)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient) :
    coefficient (burauTracePolynomial (fullTwistInsertion w m)) =
      coefficient (forcedTracePolynomial (-(writhe w/2+10*m))) := by
  apply coefficient_eq_of_nonRoots
  intro t ht ht6
  rw [evaluate_burauTracePolynomial t ht, evaluate_forcedTracePolynomial t ht]
  exact standardBurauTrace4_of_unitJones_twist_pair w knot m n ordered first second t ht ht6

namespace AtSixthRoot

open SixthRoot

private def weight (e : Int) : Scalar := t^(e%6).toNat

private theorem residues (e : Int) :
    e%6 = 0 ∨ e%6 = 1 ∨ e%6 = 2 ∨ e%6 = 3 ∨ e%6 = 4 ∨ e%6 = 5 := by omega

private theorem weightZero : weight 0 = 1 := by decide +kernel

private theorem weightAdd (a b : Int) : weight (a+b) = weight a*weight b := by
  unfold weight
  rw [Int.add_emod]
  rcases residues a with h | h | h | h | h | h <;>
    rcases residues b with k | k | k | k | k | k <;> rw [h,k] <;> decide +kernel

private theorem weightOne : weight 1 = t := by decide +kernel
private theorem weightNegOne : weight (-1) = ti := by decide +kernel

private theorem forcedTraceValue (h : Int) :
    weightedEval weight (forcedTracePolynomial h) = 6*weight h-t := by
  have base : weightedEval weight (addShift [] traceBase (-11) (-1)) = -t := by decide +kernel
  have factor : weight (-29)*weightedEval weight traceCorrectionShifts = 6 := by decide +kernel
  rw [forcedTracePolynomial, weightedEval_addShift weight weightAdd, base,
    show h-29 = h+(-29) by omega, weightAdd]
  simp only [Ring.intCast_one, Semiring.one_mul]
  grind only

private theorem norm_forced (h : Int) : 25 ≤ norm (6*weight h-t) := by
  unfold weight
  rcases residues h with e | e | e | e | e | e <;> rw [e] <;> decide +kernel

private theorem no_pair (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) (m n : Int) (ordered : m < n)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient) :
    False := by
  have compare := weightedEval_congr weight
    (congrFun (forcedTraceCoefficients w knot m n ordered first second))
  rw [weightedEval_burauTracePolynomial weight weightZero weightAdd,
    weightOne, weightNegOne, forcedTraceValue] at compare
  have bound := norm_burauTrace_le (fullTwistInsertion w m)
  rw [compare] at bound
  have impossible := norm_forced (-(writhe w/2+10*m))
  grind only

end AtSixthRoot

/-- At most one integral full-twist insertion on a five-strand knot word
can have unit Jones polynomial. -/
theorem fullTwistInsertion_unitJones_unique (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩)
    (m n : Int)
    (first : jonesCoefficient ⟨4,fullTwistInsertion w m⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨4,fullTwistInsertion w n⟩ = oneCoefficient) :
    m = n := by
  rcases Int.lt_trichotomy m n with ordered | equal | ordered
  · exact (AtSixthRoot.no_pair w knot m n ordered first second).elim
  · exact equal
  · exact (AtSixthRoot.no_pair w knot n m ordered second first).elim

end Jones.TL₅
