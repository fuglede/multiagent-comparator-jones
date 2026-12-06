import Init.Grind

/-! Bounds on the fourth exponent after fixing either the prefix or the sum. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- The long-run signs bound the normalized fourth exponent by four
expressions. Each expression is affine in the remaining parameter when
either the normalized prefix or the fourth-plus-sixth sum is fixed. -/
theorem fiveLongSecondFifth_fourth_bounds (p d t e : Int)
    (short : e=1 ∨ e= -1)
    (dLong : d ≤ -3 ∨ 3 ≤ d) (fLong : t-d ≤ -3 ∨ 3 ≤ t-d)
    (df : d*(t-d)<0)
    (aLong : e*d-(p+e)*t ≤ -3 ∨ 3 ≤ e*d-(p+e)*t)
    (cLong : p-(e*d-(p+e)*t) ≤ -3 ∨ 3 ≤ p-(e*d-(p+e)*t))
    (ad : if e=1 then 0 < (e*d-(p+e)*t)*d else (e*d-(p+e)*t)*d < 0)
    (ac : (e*d-(p+e)*t)*(p-(e*d-(p+e)*t)) < 0) :
    (3 ≤ d ∧ t+3 ≤ d ∧ e*(p+e)*t+3 ≤ d ∧ e*(p+e)*t+e*p+3 ≤ d) ∨
    (d ≤ -3 ∧ d ≤ t-3 ∧ d ≤ e*(p+e)*t-3 ∧ d ≤ e*(p+e)*t+e*p-3) := by
  let a := e*d-(p+e)*t
  let c := p-a
  have square : e*e=1 := by rcases short with rfl | rfl <;> decide
  have aValue : e*a=d-e*(p+e)*t := by
    dsimp [a]
    rw [Int.mul_sub,← Int.mul_assoc e e d,square,Int.one_mul,← Int.mul_assoc]
  have cValue : e*c=e*p-e*a := Int.mul_sub _ _ _
  have eaLong : e*a ≤ -3 ∨ 3 ≤ e*a := by
    change a ≤ -3 ∨ 3 ≤ a at aLong
    rcases short with rfl | rfl <;> simp only [Int.one_mul,Int.neg_one_mul] <;> omega
  have ecLong : e*c ≤ -3 ∨ 3 ≤ e*c := by
    change c ≤ -3 ∨ 3 ≤ c at cLong
    rcases short with rfl | rfl <;> simp only [Int.one_mul,Int.neg_one_mul] <;> omega
  have eaSign : 0 < (e*a)*d := by
    change (if e=1 then 0 < a*d else a*d < 0) at ad
    rcases short with rfl | rfl
    · simpa only [ite_true,Int.one_mul] using ad
    · simp only [Int.neg_mul]
      exact Int.neg_pos_of_neg (by simpa using ad)
  have ecSign : (e*a)*(e*c)<0 := by
    change a*c<0 at ac
    rwa [show (e*a)*(e*c)=(e*e)*(a*c) by ac_rfl,square,Int.one_mul]
  rcases dLong with low | high
  · have fPos := Int.pos_of_mul_neg_right df (by omega : d < 0)
    have eaNeg := Int.neg_of_mul_pos_left eaSign (by omega : d < 0)
    have ecPos := Int.pos_of_mul_neg_right ecSign eaNeg
    right
    omega
  · have fNeg := Int.neg_of_mul_neg_right df (by omega : 0 < d)
    have eaPos := Int.pos_of_mul_pos_left eaSign (by omega : 0 < d)
    have ecNeg := Int.neg_of_mul_neg_right ecSign eaPos
    left
    omega

end Jones.TL₄.FoldKernelTransfer
