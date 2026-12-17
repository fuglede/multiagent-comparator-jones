import ArborescentTopology.ExitAngles

/-!
# Recovering angular order from the two bearings of a chord
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

theorem toward (h : u ≠ v) (k : 0 < r) (l : 0 ≤ s) :
    Winding.ray r u - Winding.ray s v ≠ 0 ∧
    arg (Winding.ray r u - Winding.ray s v) ≠ v := by
  rcases l.eq_or_lt with rfl|a
  · have e : Winding.ray 0 v = 0 := by simp [Winding.ray]
    rw [e,sub_zero,arg_ray k]
    exact ⟨Winding.ray_ne k _,h⟩
  exact ray_apart h.symm a k.le

theorem bearing_difference (h : y ≠ x) (u v) :
    phase (bearing u (y-x) - bearing v (x-y)) = v-u-phase 1 := by
  change phase (bearing u (y-x)) - phase (bearing v (x-y)) = _
  rw [bearing_phase,bearing_phase,← neg_sub y x,Sense.arg_opposite (sub_ne_zero.mpr h)]
  abel

theorem chord (h : u ≠ v) (k : 0 < r) (l : 0 < s) :
    bearing u (Winding.ray s v - Winding.ray r u) -
    bearing v (Winding.ray r u - Winding.ray s v) = CircuitOrder.dist u v - 1 := by
  let A := Winding.ray r u
  let B (t : I) := Winding.ray (t.val*s) v
  have b : Continuous B := ray_cont.comp
    ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
  let f (t : I) := bearing u (B t-A) - bearing v (A-B t)
  have c : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have p := mul_nonneg t.prop.1 l.le
    obtain ⟨j,o⟩ := ray_apart h k p
    obtain ⟨a,d⟩ := toward h k p
    exact ((bearing_cont j o).comp (f:=fun t => B t-A)
      (b.continuousAt.sub continuousAt_const)).sub ((bearing_cont a d).comp
        (f:=fun t => A-B t) (continuousAt_const.sub b.continuousAt))
  have g : B 0 = 0 := by simp [B,Winding.ray]
  have e : f 0 = CircuitOrder.dist u v - 1 := by
    have q : arg A = u := arg_ray k _
    have w := bearing_half (Winding.ray_ne k u)
    change bearing (arg A) (-A) = _ at w
    rw [q] at w
    unfold f
    rw [g,zero_sub,sub_zero,w,bearing_swap (q ▸ h : arg A ≠ v),q]
    ring
  have j : f = fun _ => CircuitOrder.dist u v - 1 := by
    apply circle_cover.eq_of_comp_eq c continuous_const _ 0 e
    funext t
    have d : B t ≠ A := sub_ne_zero.mp (ray_apart h k (mul_nonneg t.prop.1 l.le)).1
    change phase (f t) = phase (CircuitOrder.dist u v) - phase 1
    rw [value]
    exact bearing_difference d u v
  simpa only [f,B,A,show ((1:I):ℝ)=1 from rfl,one_mul] using congrFun j 1

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
