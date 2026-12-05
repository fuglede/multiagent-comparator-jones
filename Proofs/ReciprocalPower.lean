import Init.Grind

/-! Signed powers using explicitly supplied reciprocal elements of a commutative ring. -/

namespace Jones.ReciprocalPower

open Lean.Grind

variable {K : Type} [CommRing K]

def power (t ti : K) : Int → K
  | .ofNat n => t^n
  | .negSucc n => ti^(n+1)

@[simp] theorem power_zero (t ti : K) : power t ti 0 = 1 := Semiring.pow_zero _
@[simp] theorem power_one (t ti : K) : power t ti 1 = t := Semiring.pow_one _
@[simp] theorem power_neg_one (t ti : K) : power t ti (-1) = ti := Semiring.pow_one _

private theorem power_add_one (t ti : K) (h : t*ti = 1) (a : Int) :
    power t ti (a+1) = power t ti a*t := by
  cases a with
  | ofNat n => exact Semiring.pow_succ _ _
  | negSucc n =>
    cases n with
    | zero =>
      change power t ti 0 = power t ti (-1)*t
      rw [power_zero, power_neg_one, CommSemiring.mul_comm, h]
    | succ n =>
      change ti^(n+1) = ti^(n+1+1)*t
      rw [Semiring.pow_succ ti (n+1), Semiring.mul_assoc, CommSemiring.mul_comm ti t, h, Semiring.mul_one]

private theorem power_sub_one (t ti : K) (h : t*ti = 1) (a : Int) :
    power t ti (a-1) = power t ti a*ti := by
  have step := power_add_one t ti h (a-1)
  rw [Int.sub_add_cancel] at step
  rw [step, Semiring.mul_assoc, h, Semiring.mul_one]

theorem power_add (t ti : K) (h : t*ti = 1) (a b : Int) :
    power t ti (a+b) = power t ti a*power t ti b := by
  cases b with
  | ofNat n =>
    induction n with
    | zero => simp [Semiring.mul_one]
    | succ n ih =>
      rw [show (Int.ofNat (n+1) : Int) = Int.ofNat n+1 from rfl, ← Int.add_assoc,
        power_add_one _ _ h, ih, power_add_one _ _ h, Semiring.mul_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      change power t ti (a+(-1)) = power t ti a*power t ti (-1)
      rw [power_neg_one, ← Int.sub_eq_add_neg, power_sub_one _ _ h]
    | succ n ih =>
      rw [show Int.negSucc (n+1) = Int.negSucc n-1 from rfl, ← Int.add_sub_assoc,
        power_sub_one _ _ h, ih, power_sub_one _ _ h, Semiring.mul_assoc]

theorem power_mul_nat (t ti : K) (h : t*ti = 1) (a : Int) (n : Nat) :
    power t ti ((n : Int)*a) = power t ti a^n := by
  induction n with
  | zero => simp [power_zero, Semiring.pow_zero]
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, power_add _ _ h, ih, Semiring.pow_succ]

end Jones.ReciprocalPower
