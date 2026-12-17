import ArborescentTopology.ChartOutside

/-!
# Flattening the bottom hemisphere to a disk on a coordinate plane
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball

def depth (p : Plane) := Real.sqrt (1-p.1^2-p.2^2)

def flatten : Space ≃ₜ Space where
  toFun x := (x.1,x.2 + depth x.1)
  invFun x := (x.1,x.2 - depth x.1)
  left_inv x := Prod.ext rfl (add_sub_cancel_right ..)
  right_inv x := Prod.ext rfl (sub_add_cancel ..)
  continuous_toFun := by unfold depth;fun_prop
  continuous_invFun := by unfold depth;fun_prop

theorem flatten_foot (p : Plane) : flatten (foot p) = (p,0) :=
  Prod.ext rfl (neg_add_cancel _)

theorem depth_sq (p : Plane) (d : p.1^2+p.2^2 ≤ 1) :
    depth p ^ 2 = 1-p.1^2-p.2^2 := Real.sq_sqrt (by linarith)

theorem foot_square {p : Plane} (m : p ∈ unit) : squares (foot p) = 1 := by
  change p.1^2+p.2^2+(-depth p)^2 = 1
  rw [neg_sq,depth_sq _ (le_of_lt m)]
  ring

theorem touches {x : Space} (n : squares x ≤ 1) (w : (flatten x).2 ≤ 0) :
    squares x = 1 ∧ x = foot x.1 := by
  change x.2 + depth x.1 ≤ 0 at w
  unfold squares at n
  have t := depth_sq x.1 (by linarith [sq_nonneg x.2])
  have e : x.2 = -depth x.1 := by
    have d : 0 ≤ depth x.1 := Real.sqrt_nonneg _
    nlinarith
  exact ⟨by unfold squares;rw [e,neg_sq,t];ring,Prod.ext rfl e⟩

def narrow : Set Space := {z | z.1 ∈ unit ∧ z.2 < 2*depth z.1}

theorem narrow_open : IsOpen narrow :=
  (isOpen_lt (show Continuous (fun z : Space => z.1.1^2+z.1.2^2) by fun_prop)
    (continuous_const (y := (1:ℝ)))).inter (isOpen_lt continuous_snd
      (show Continuous (fun z : Space => 2 * depth z.1) by unfold depth;fun_prop))

theorem narrow_zero {p : Plane} (m : p ∈ unit) : (p,0) ∈ narrow := by
  change p.1^2+p.2^2 < 1 at m
  have h : 0 < depth p := Real.sqrt_pos.mpr (by linarith)
  exact ⟨m,show 0 < 2*depth p by linarith⟩

theorem narrow_outside {z : Space} (m : z ∈ narrow) (v : 1 ≤ squares (flatten.symm z)) :
    z.2 ≤ 0 := by
  obtain ⟨d,k⟩ := m
  change 1 ≤ z.1.1^2 + z.1.2^2 + (z.2 - depth z.1)^2 at v
  by_contra! h
  nlinarith [depth_sq z.1 (le_of_lt d),mul_lt_mul_of_pos_left k h]

end Jones.Arborescent.Pillow.Geometry.Brown
