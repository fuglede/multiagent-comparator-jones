import ArborescentTopology.TrailOpen

/-!
# One-sided approach to an endpoint through a prescribed half-plane
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

def dot (v w : Plane) := v.1*w.1 + v.2*w.2

theorem dot_scale (v w) (t : ℝ) : dot v (t • w) = t * dot v w := by
  simp [dot]
  ring

theorem dot_self (k : v.1 + v.2 ≠ 0) : 0 < dot v v := by
  unfold dot
  nlinarith [sq_pos_of_ne_zero k,sq_nonneg (v.1-v.2)]

def Gate (U : Set Plane) (x v : Plane) :=
  ∀ᶠ y in 𝓝 x, y ∈ U ↔ 0 < dot v (y-x)

theorem dot_line (x y z v t) : dot v (line y z t - x) =
    (1-t) * dot v (y-x) + t * dot v (z-x) := by
  simp [line,dot]
  ring

theorem dot_corner (x v) (t : ℝ) :
    dot v (corner x (x + t • v) - x) = t * (v.1 + v.2)^2 / 2 := by
  simp [dot,corner]
  ring

theorem Gate.entry (g : Gate U x v) (k : v.1 + v.2 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Joinable U x (x + t • v) := by
  obtain ⟨r,h,p⟩ := Metric.eventually_nhds_iff.mp g
  let f (t : ℝ) := x + t • v
  have c : Continuous f := by unfold f;fun_prop
  have d : Continuous (fun t => corner x (f t)) :=
    corner_cont.comp (continuous_const.prodMk c)
  have a := c.tendsto 0
  have b := d.tendsto 0
  simp only [f,zero_smul,add_zero,corner_self] at a b
  have m := Metric.ball_mem_nhds x h
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (a m),
    eventually_nhdsWithin_of_eventually_nhds (b m)] with t (l : 0 < t) j y
  have q : 0 < dot v (corner x (x+t • v) - x) := by
    rw [dot_corner]
    exact div_pos (mul_pos l (sq_pos_of_ne_zero k)) zero_lt_two
  refine ⟨_,(p y).mpr q,⟨corner_first _ _,fun s u => ?_⟩,⟨corner_last _ _,fun s u => ?_⟩⟩
  · apply (p ((convex_ball x r).add_smul_sub_mem (Metric.mem_ball_self h) y
      (Ioo_subset_Icc_self u))).mpr
    rw [dot_line,sub_self,show dot v 0 = 0 by simp [dot],mul_zero,zero_add]
    exact mul_pos u.1 q
  apply (p ((convex_ball x r).add_smul_sub_mem y j (Ioo_subset_Icc_self u))).mpr
  rw [dot_line,add_sub_cancel_left,dot_scale]
  exact add_pos (mul_pos (sub_pos.mpr u.2) q) (mul_pos u.1 (mul_pos l (dot_self k)))

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
