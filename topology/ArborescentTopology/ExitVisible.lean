import ArborescentTopology.ExitLast

/-!
# Last exits correspond to outermost points in the directed chart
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

variable {f : ℝ → Plane} {d t : ℝ} {Q : Plane → Plane} {U : Set Plane}

structure Radial (Q : Plane → Plane) (x : Plane) (f : ℝ → Plane) (d : ℝ)
    (v : Angle) (U : Set Plane) : Prop where
  cont : Continuous f
  start : f 0 = x
  pos : 0 < d
  inside : MapsTo f (Icc 0 d) U
  along : ∀ t ∈ Ioc 0 d, Q (f t) ≠ 0 ∧ arg (Q (f t)) = v

theorem Last.outside (h : Last x f d r t u) (k : 0 < r) {s : ℝ}
    (j : s ∈ Ioc t d) (v) : f s ≠ Sense.around x r v := by
  intro e
  have b := h.beyond s j
  change r < SumBall.norm (f s - x) at b
  rw [e,Sense.around,add_sub_cancel_left] at b
  exact b.ne (ray_norm k v).symm

theorem Radial.outer (a : Radial Q x f d v U) (c : Continuous Q) (i : InjOn Q U)
    (h : Last x f d r t u) (k : 0 < r)
    (b : ∀ w, Sense.around x r w ∈ U ∧
      SumBall.norm (Q (Sense.around x r w)) < SumBall.norm (Q (f d)))
    {s : ℝ} (l : SumBall.norm (Q (f t)) < s) :
    Winding.ray s v ∉ range (Q ∘ Sense.around x r) := by
  rintro ⟨w,e⟩
  let g (z) := SumBall.norm (Q (f z))
  have p : Continuous g := (show Continuous SumBall.norm by unfold SumBall.norm;fun_prop).comp
    (c.comp a.cont)
  have m : Q (Sense.around x r w) = Winding.ray s v := e
  have y := (b w).2
  have q := a.along t ⟨h.inside.1,h.inside.2.le⟩
  rw [m,ray_norm ((norm_pos q.1).trans l)] at y
  obtain ⟨z,j,n⟩ := intermediate_value_Icc h.inside.2.le p.continuousOn
    (show s ∈ Icc (g t) (g d) from ⟨l.le,y.le⟩)
  have zt : z ∈ Ioc t d := ⟨j.1.lt_of_ne (by rintro rfl;exact l.ne n),j.2⟩
  have zd : z ∈ Ioc 0 d := ⟨h.inside.1.trans zt.1,j.2⟩
  obtain ⟨A,B⟩ := a.along z zd
  have r₁ := recover A
  change SumBall.norm (Q (f z)) = s at n
  rw [B,n] at r₁
  exact h.outside k zt w (i (a.inside (Ioc_subset_Icc_self zd)) (b w).1 (m.trans r₁).symm)

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
