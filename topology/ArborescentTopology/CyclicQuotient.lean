import ArborescentTopology.LinearMotion

/-!
# Translations in a subgroup with cyclic image modulo a subspace
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

namespace Motion

variable {L : Submodule ℚ E} {x y g : Motion T}

theorem in_power (a : L.map T.toLinearMap = L) {x : E} (k : x ∈ L) (n : ℤ) :
    (T ^ n) x ∈ L := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero];exact k
  | succ i ih =>
    rw [add_comm,zpow_add,zpow_one,mul_apply_eq_comp]
    rw [← a];exact ⟨_,ih,rfl⟩
  | pred i ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg_one,mul_apply_eq_comp]
    obtain ⟨y,h,t⟩ := Submodule.mem_map.mp (show (T ^ (-(i:ℤ))) x ∈ L.map T.toLinearMap by rwa [a])
    change T y = (T ^ (-(i:ℤ))) x at t
    rw [← t]
    exact (show T.symm (T y) ∈ L by rwa [T.symm_apply_apply])

/-- Modulo the invariant subspace, a power of one fixed element. -/
def Residual (g : Motion T) (L : Submodule ℚ E) (x : Motion T) :=
  ∃ k : ℤ, x.power = g.power*k ∧ x.shift - (g^k).shift ∈ L

theorem Residual.mul (a : L.map (T ^ g.power).toLinearMap = L) (u : Residual g L x)
    (v : Residual g L y) : Residual g L (x*y) := by
  obtain ⟨i,r,b⟩ := u
  obtain ⟨j,s,c⟩ := v
  refine ⟨i+j,by rw [power_mul,r,s,mul_add],?_⟩
  have t := in_power a c i
  rw [← zpow_mul,map_sub] at t
  rw [shift_mul,r,zpow_add,shift_mul,power_pow]
  convert L.add_mem b t using 1
  abel

theorem Residual.inv (a : L.map (T ^ g.power).toLinearMap = L)
    (u : Residual g L x) : Residual g L x⁻¹ := by
  obtain ⟨i,r,b⟩ := u
  refine ⟨-i,by rw [power_inv,r,mul_neg],?_⟩
  have t := in_power a b (-i)
  rw [← zpow_mul,mul_neg,map_sub] at t
  rw [zpow_neg,shift_inv,shift_inv,r,power_pow]
  convert L.neg_mem t using 1
  abel

theorem residual {A : Set (Motion T)} (a : L.map (T ^ g.power).toLinearMap = L)
    (u : ∀ x ∈ A, x.power = g.power ∧ x.shift - g.shift ∈ L)
    (k : x ∈ Subgroup.closure A) : Residual g L x := by
  induction k using Subgroup.closure_induction with
  | mem x h => exact ⟨1,by rw [mul_one];exact (u x h).1,by rw [zpow_one];exact (u x h).2⟩
  | one => exact ⟨0,by rw [power_one,mul_zero],by rw [zpow_zero,sub_self];exact L.zero_mem⟩
  | mul _ _ _ _ ih jh => exact ih.mul a jh
  | inv _ _ ih => exact ih.inv a

theorem Residual.translation (u : Residual g L x) (p : g.power ≠ 0) (t : x.power = 0) :
    x.shift ∈ L := by
  obtain ⟨k,s,v⟩ := u
  have d := (mul_eq_zero.mp (s.symm.trans t)).resolve_left p
  rwa [d,zpow_zero,shift_one,sub_zero] at v

end Motion

end Jones.Arborescent.Pillow.Geometry.Screen
