import Proofs.TemperleyLiebZeroJones
import Proofs.QuadraticExtension

/-! Relate the exact integer Jones specialization to the integral Fox
determinant by evaluating in the ring with an eighth root of unity. -/

namespace Jones.TemperleyLiebZero

open Lean.Grind SparseLaurent

attribute [local instance] Ring.intCast

private abbrev Gaussian := Quadratic (-1 : Int)
private abbrev Cyclotomic := Quadratic (Quadratic.generator : Gaussian)

private def eighthRoot : Cyclotomic := Quadratic.generator

private def eighthWeight (e : Int) : Cyclotomic := eighthRoot^(e%8).toNat

private theorem eighthWeight_add (a b : Int) :
    eighthWeight (a+b) = eighthWeight a * eighthWeight b := by
  unfold eighthWeight
  rw [← Semiring.pow_add, Int.add_emod]
  have rootPower : eighthRoot^8 = 1 := by decide +kernel
  by_cases small : a%8+b%8 < 8
  · rw [show ((a%8+b%8)%8).toNat = (a%8).toNat + (b%8).toNat by omega]
  · rw [show (a%8).toNat + (b%8).toNat = ((a%8+b%8)%8).toNat + 8 by omega,
      Semiring.pow_add, rootPower, Semiring.mul_one]

private def realInt (z : Cyclotomic) : Int := z.real.real

private theorem realInt_add (x y : Cyclotomic) : realInt (x+y) = realInt x + realInt y := rfl

private theorem realInt_mul_intCast (x : Cyclotomic) (j : Int) :
    realInt (x * Int.cast j) = realInt x * j := by
  simp only [realInt, Quadratic.real_mul_intCast]
  rfl

private theorem realInt_weight (e : Int) : realInt (eighthWeight e) = minusOneWeight e := by
  have residue : e%8=0 ∨ e%8=1 ∨ e%8=2 ∨ e%8=3 ∨ e%8=4 ∨ e%8=5 ∨ e%8=6 ∨ e%8=7 := by
    omega
  rcases residue with h | h | h | h | h | h | h | h <;>
    unfold eighthWeight minusOneWeight <;> rw [h] <;> decide +kernel

private theorem realInt_weightedEval (p : Polynomial) :
    realInt (weightedEval eighthWeight p) = weightedSum p minusOneWeight := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    change realInt ((Int.cast c : Cyclotomic) * eighthWeight e + weightedEval eighthWeight p) =
      c * minusOneWeight e + weightedSum p minusOneWeight
    rw [realInt_add, CommSemiring.mul_comm (Int.cast c : Cyclotomic), realInt_mul_intCast,
      realInt_weight, ih, Int.mul_comm]

private theorem eighthWeight_pow_two (n : Nat) : (eighthWeight 2)^n = eighthWeight (2*(n : Int)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Semiring.pow_succ, ih, ← eighthWeight_add]
    congr 1

/-- For every braid, the integer Jones evaluation is the integral
bordered Fox determinant multiplied by the real coordinate of its phase. -/
theorem evalAtMinusOne_eq_phase_borderedFoxDeterminant (w : BraidWord n) :
    evalAtMinusOne w =
      Khovanov.paritySign (Khovanov.writhe w) *
        minusOneWeight (2*(n : Int)-2*Khovanov.writhe w) * Tensor.borderedFoxDeterminant Int w := by
  rw [evalAtMinusOne_eq_reference, ← realInt_weightedEval, weightedEval_eq_borderedFoxDeterminant eighthWeight
    (by decide +kernel) eighthWeight_add (by decide +kernel), ← Tensor.borderedFoxDeterminant_cast,
    ← Semiring.mul_assoc, realInt_mul_intCast, Semiring.mul_assoc, eighthWeight_pow_two, ← eighthWeight_add,
    CommSemiring.mul_comm (Int.cast (Khovanov.paritySign _)), realInt_mul_intCast, realInt_weight]
  rw [Int.mul_comm (minusOneWeight _), show -2*Khovanov.writhe w + 2*(n : Int) =
    2*(n : Int)-2*Khovanov.writhe w by omega]

private theorem phase_eq_sign (writhe gaps : Int) (same : (writhe+gaps)%2 = 0) :
    Khovanov.paritySign writhe * minusOneWeight (2*gaps-2*writhe) =
      Khovanov.paritySign ((writhe+gaps)/2) := by
  unfold Khovanov.paritySign minusOneWeight
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- At `t = -1`, the exact integer Jones value of a knot is its integral
bordered Fox determinant with the writhe-and-width sign. -/
theorem evalAtMinusOne_eq_borderedFoxDeterminant {w : BraidWord n} (knot : IsKnot ⟨n,w⟩) :
    evalAtMinusOne w =
      Khovanov.paritySign ((Khovanov.writhe w+(n : Int))/2) * Tensor.borderedFoxDeterminant Int w := by
  have parity := Khovanov.Adequacy.quantumParity_knot ⟨n,w⟩ knot
  rw [Khovanov.Adequacy.quantumParity_writhe_gaps] at parity
  rw [evalAtMinusOne_eq_phase_borderedFoxDeterminant, phase_eq_sign _ _ parity]

/-- Every unit-Jones knot has a unimodular integral bordered Fox matrix,
at arbitrary braid width. -/
theorem borderedFoxDeterminant_isUnit_of_unitJones {w : BraidWord n} (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    Tensor.borderedFoxDeterminant Int w = 1 ∨ Tensor.borderedFoxDeterminant Int w = -1 := by
  have value := evalAtMinusOne_of_unitJones w unit
  rw [evalAtMinusOne_eq_borderedFoxDeterminant knot] at value
  unfold Khovanov.paritySign at value
  split at value <;> omega

end Jones.TemperleyLiebZero
