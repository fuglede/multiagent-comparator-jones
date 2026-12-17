import ArborescentTopology.InvariantSpan

/-!
# Affine transformations with an integral exponent
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

/-- The transformation `x ↦ shift + T ^ power x`, retaining the integral
exponent even when the linear action has finite order. -/
@[ext] structure Motion (T : E ≃ₗ[ℚ] E) where
  power : ℤ
  shift : E

namespace Motion

instance : Group (Motion T) where
  one := ⟨0,0⟩
  mul x y := ⟨x.power + y.power,x.shift + (T ^ x.power) y.shift⟩
  inv x := ⟨-x.power,- (T ^ (-x.power)) x.shift⟩
  one_mul x := by
    refine Motion.ext (zero_add _) ?_
    change 0 + (T ^ (0:ℤ)) x.shift = _
    rw [zero_add,zpow_zero]
    rfl
  mul_one x := by
    refine Motion.ext (add_zero _) ?_
    change x.shift + (T ^ x.power) 0 = _
    rw [map_zero,add_zero]
  mul_assoc x y z := by
    refine Motion.ext (add_assoc _ _ _) ?_
    change x.shift + (T ^ x.power) y.shift + (T ^ (x.power+y.power)) z.shift =
      x.shift + (T ^ x.power) (y.shift + (T ^ y.power) z.shift)
    rw [zpow_add,mul_apply_eq_comp,map_add,add_assoc]
  inv_mul_cancel x := Motion.ext (neg_add_cancel _) (neg_add_cancel _)

variable (x y : Motion T)

theorem power_one : (1 : Motion T).power = 0 := rfl
theorem shift_one : (1 : Motion T).shift = 0 := rfl
theorem power_mul : (x*y).power = x.power + y.power := rfl
theorem power_inv : x⁻¹.power = -x.power := rfl
theorem shift_mul : (x*y).shift = x.shift + (T ^ x.power) y.shift := rfl
theorem shift_inv : x⁻¹.shift = - (T ^ (-x.power)) x.shift := rfl

theorem power_pow (k : ℤ) : (x ^ k).power = x.power * k := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero,power_one,mul_zero]
  | succ i ih => rw [zpow_add,zpow_one,power_mul,ih,mul_add,mul_one]
  | pred i ih => rw [zpow_sub_one,power_mul,ih,power_inv,mul_sub,mul_one,sub_eq_add_neg]

theorem quotient : (x*y⁻¹).shift = x.shift - (T ^ (x*y⁻¹).power) y.shift := by
  rw [shift_mul,shift_inv,map_neg,power_mul,power_inv,zpow_add,mul_apply_eq_comp,sub_eq_add_neg]

theorem conjugate (a : x.power = 0) : (y*x*y⁻¹).power = 0 ∧
    (y*x*y⁻¹).shift = (T ^ y.power) x.shift := by
  rw [quotient,shift_mul,power_mul,power_mul,power_inv,a,add_zero]
  exact ⟨add_neg_cancel _,by rw [add_neg_cancel,zpow_zero];change _ - y.shift = _;abel⟩

end Motion

end Jones.Arborescent.Pillow.Geometry.Screen
