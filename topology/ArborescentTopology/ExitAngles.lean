import ArborescentTopology.FlattenComparison

/-!
# Real angular increments with a specified radial cut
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

def bearing (u : Angle) (x : Plane) := CircuitOrder.dist u (arg x)

theorem bearing_cont (k : x ≠ 0) (m : arg x ≠ u) : ContinuousAt (bearing u) x := by
  have l : arg x - u ≠ (0:Angle) := sub_ne_zero.mpr m
  have q := AddCircle.continuousAt_equivIoc (2:ℝ) 0 (x:=arg x-u) l
  exact continuousAt_subtype_val.comp (q.comp (f:=fun a => arg a - u) ((arg_cont k).sub continuousAt_const))

theorem bearing_phase (u : Angle) (x : Plane) : phase (bearing u x) = arg x-u := value _ _

theorem bearing_half (h : x ≠ 0) : bearing (arg x) (-x) = 1 :=
  CircuitOrder.unique one_pos (by norm_num) (by rw [Sense.arg_opposite h,add_sub_cancel_left])

theorem bearing_swap (h : arg x ≠ u) :
    bearing u x = 2 - CircuitOrder.dist (arg x) u := by
  have v := short h
  have l := CircuitOrder.positive (arg x) u
  refine CircuitOrder.unique (by linarith) (by linarith) ?_
  change phase 2 - phase (CircuitOrder.dist (arg x) u) = _
  rw [value,show phase 2 = 0 from phase_iff.mpr ⟨1,by norm_num⟩]
  abel

theorem recover (h : x ≠ 0) : Winding.ray (SumBall.norm x) (arg x) = x := by
  have := norm_pos h
  ext <;> simp only [Winding.ray,arg_eq h,unitVec] <;> field_simp

theorem add_ray (a b : ℝ) (u : Angle) :
    Winding.ray (a+b) u = Winding.ray a u + Winding.ray b u := by
  ext <;> simp [Winding.ray,add_mul]

theorem further (g : y ≠ Winding.ray r u)
    (e : arg (y - Winding.ray r u) = u) :
    ∃ s > r, Winding.ray s u = y := by
  have b := sub_ne_zero.mpr g
  refine ⟨_,lt_add_of_pos_right r (norm_pos b),?_⟩
  have t := recover b
  rw [e] at t
  rw [add_ray,t,add_sub_cancel]

theorem ray_apart (h : u ≠ v) (k : 0 < r) (l : 0 ≤ s) :
    Winding.ray s v - Winding.ray r u ≠ 0 ∧
    arg (Winding.ray s v - Winding.ray r u) ≠ u := by
  have w (a : ℝ) (p : 0 < a) : Winding.ray s v ≠ Winding.ray a u := by
    intro e
    rcases l.eq_or_lt with rfl|d
    · exact Winding.ray_ne p u (by rw [← e];simp [Winding.ray])
    exact h (by rw [← arg_ray p u,← e,arg_ray d])
  refine ⟨sub_ne_zero.mpr (w _ k),fun e => ?_⟩
  obtain ⟨a,t,m⟩ := further (w _ k) e
  exact w _ (k.trans t) m.symm

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
