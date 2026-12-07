import Proofs.EKTClaspIntegerEvaluation
import Proofs.EKTClaspTwistReconnection
import Init.Data.Nat.Power2.Bitwise

/-!
# Integer power test for the EKT clasp

Every writhe normalization at bracket parameter two is a signed
power of two. The scaled integer bracket therefore supplies an
obstruction that does not require the oriented writhe as input.
-/

namespace Jones.EKT

open SparseLaurent Lean.Grind

private theorem intCast_zpow_natAbs {value exponent : Int} (h : (value : Rat) = (2 : Rat)^exponent) :
    value.natAbs.isPowerOfTwo := by
  cases exponent with
  | ofNat n =>
    change (value : Rat) = (2 : Rat)^(n : Int) at h
    rw [Rat.zpow_natCast, show (2 : Rat) = ((2 : Int) : Rat) by decide +kernel,
      ← Rat.intCast_pow] at h
    exact ⟨n,by rw [Rat.intCast_inj.mp h, Int.natAbs_pow]; rfl⟩
  | negSucc n =>
    have upper := two_zpow_mono (show Int.negSucc n ≤ (-1 : Int) by omega)
    have positive : (0 : Rat) < (2 : Rat)^(Int.negSucc n) := Rat.zpow_pos (by decide)
    rw [← h] at upper positive
    rw [show (2 : Rat)^(-1 : Int) = (1/2 : Rat) by decide +kernel] at upper
    have intPositive : (0 : Int) < value := Rat.intCast_lt_intCast.mp positive
    have oneLe : (1 : Rat) ≤ (value : Rat) := Rat.intCast_le_intCast.mpr (by omega : (1 : Int) ≤ value)
    grind

private theorem intCast_signed_zpow_natAbs {value exponent : Int} (s : Rat) (sign : s = 1 ∨ s = -1)
    (h : (value : Rat) = s*(2 : Rat)^exponent) : value.natAbs.isPowerOfTwo := by
  rcases sign with hs | hs
  · rw [hs, Rat.one_mul] at h
    exact intCast_zpow_natAbs h
  · have opposite : ((-value : Int) : Rat) = (2 : Rat)^exponent := by
      rw [Rat.intCast_neg, h, hs]
      grind
    simpa only [Int.natAbs_neg] using intCast_zpow_natAbs opposite

private theorem scale_as_power (n : Nat) : (2 : Rat)^36*(8 : Rat)^n = (2 : Rat)^((36+3*n : Nat) : Int) := by
  rw [Rat.zpow_natCast, Lean.Grind.Semiring.pow_add]
  have cube (k : Nat) : (8 : Rat)^k = (2 : Rat)^(3*k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Rat.pow_succ, ih, show 3*(k+1) = 3*k+3 by omega, Lean.Grind.Semiring.pow_add]
      rfl
  rw [cube]

/-- A unit normalized clasp polynomial forces the exact scaled bracket
integer to have power-of-two magnitude. -/
theorem scaledSignedClaspAtTwo_isPowerOfTwo_of_unit (word : BraidWord 3) (writhe : Int)
    (unit : coefficient (addShift [] (claspBracketFor word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo))
      (-3*writhe) (Khovanov.paritySign writhe)) = oneCoefficient) :
    (scaledSignedClaspAtTwo word).natAbs.isPowerOfTwo := by
  let s : Rat := Khovanov.paritySign writhe
  let b := claspEvaluation 2 word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
  have ha : (2 : Rat) ≠ 0 := by decide
  have unitAtTwo := evaluate_congr 2 (q := [(0,1)]) (fun e => by rw [congrFun unit e]; simp [coefficient, oneCoefficient])
  rw [evaluate_addShift _ ha, ← claspEvaluation_correct _ ha] at unitAtTwo
  simp only [show evaluate 2 [] = 0 from rfl, Rat.zero_add,
    show evaluate 2 [(0,1)] = 1 by decide +kernel] at unitAtTwo
  have eval : s*(2 : Rat)^(-3*writhe)*b = 1 := by
    simpa only [s, b, Rat.mul_assoc] using unitAtTwo
  have sign : s = 1 ∨ s = -1 := by
    change (Khovanov.paritySign writhe : Rat) = 1 ∨ (Khovanov.paritySign writhe : Rat) = -1
    unfold Khovanov.paritySign
    split <;> simp
  have sSquared : s*s = 1 := by rcases sign with hs | hs <;> rw [hs] <;> decide +kernel
  have exponentCancel : (2 : Rat)^(-3*writhe)*(2 : Rat)^(3*writhe) = 1 := by
    rw [← Rat.zpow_add ha, show (-3 : Int)*writhe+3*writhe = 0 by omega, Rat.zpow_zero]
  have raw : b = s*(2 : Rat)^(3*writhe) := by
    calc
      b = (s*(2 : Rat)^(-3*writhe)*b)*(s*(2 : Rat)^(3*writhe)) := by grind
      _ = _ := by rw [eval, Rat.one_mul]
  apply intCast_signed_zpow_natAbs s sign (exponent := ((36+3*word.length : Nat) : Int)+3*writhe)
  have scaled := scaledSignedClaspAtTwo_correct word
  change (scaledSignedClaspAtTwo word : Rat) = (2 : Rat)^36 * (8 : Rat)^word.length * b at scaled
  rw [scaled, scale_as_power, raw, Rat.zpow_add ha]
  grind

/-- The fast integer test for a possible unit value at parameter two. -/
def hasDyadicMagnitude (value : Int) : Bool :=
  let a := value.natAbs
  decide (a ≠ 0 ∧ a &&& (a-1) = 0)

def claspAtTwoDyadic (word : BraidWord 3) : Bool := hasDyadicMagnitude (scaledSignedClaspAtTwo word)

theorem claspAtTwoDyadic_of_unit (word : BraidWord 3) (writhe : Int)
    (unit : coefficient (addShift [] (claspBracketFor word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo))
      (-3*writhe) (Khovanov.paritySign writhe)) = oneCoefficient) : claspAtTwoDyadic word = true :=
  decide_eq_true (Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.mpr
    (scaledSignedClaspAtTwo_isPowerOfTwo_of_unit word writhe unit))

/-- Failure of the integer test at two excludes unit Jones for every writhe. -/
theorem clasp_nonunit_of_not_dyadic (word : BraidWord 3) (rejected : claspAtTwoDyadic word = false) (writhe : Int) :
    coefficient (addShift [] (claspBracketFor word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo))
      (-3*writhe) (Khovanov.paritySign writhe)) ≠ oneCoefficient := by
  intro unit
  have passes := claspAtTwoDyadic_of_unit word writhe unit
  rw [rejected] at passes
  contradiction

end Jones.EKT
