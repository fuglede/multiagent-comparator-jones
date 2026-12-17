import ArborescentTopology.FlattenReduction

/-!
# Last exits of a continuous arm from a small diamond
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

def sizeAt (x : Plane) (f : ℝ → Plane) (t : ℝ) := SumBall.norm (f t-x)

theorem sizeAt_cont (x : Plane) (c : Continuous f) : Continuous (sizeAt x f) := by
  unfold sizeAt SumBall.norm;fun_prop

theorem scalar_last {g : ℝ → ℝ} (c : Continuous g) (k : 0 < d)
    (l : g 0 < r) (p : r < g d) :
    ∃ t ∈ Ioo (0:ℝ) d, g t = r ∧ ∀ s ∈ Ioc t d, r < g s := by
  let V := Icc (0:ℝ) d ∩ g ⁻¹' {r}
  have j : IsCompact V := isCompact_Icc.inter_right (isClosed_singleton.preimage c)
  obtain ⟨s,a,b⟩ := intermediate_value_Icc k.le c.continuousOn (show r ∈ _ from ⟨l.le,p.le⟩)
  obtain ⟨t,⟨⟨m,n⟩,h⟩,w⟩ := j.exists_isMaxOn ⟨s,a,b⟩ continuous_id.continuousOn
  change g t = r at h
  refine ⟨t,⟨m.lt_of_ne (by rintro rfl;exact l.ne h),
    n.lt_of_ne (by rintro rfl;exact p.ne h.symm)⟩,h,fun y i => ?_⟩
  by_contra! e
  obtain ⟨z,u,v⟩ := intermediate_value_Icc i.2 c.continuousOn (show r ∈ _ from ⟨e,p.le⟩)
  have f := w (show z ∈ V from ⟨⟨m.trans (i.1.le.trans u.1),u.2⟩,v⟩)
  exact (i.1.trans_le u.1).not_ge f

structure Last (x : Plane) (f : ℝ → Plane) (d r t : ℝ) (u : Angle) : Prop where
  inside : t ∈ Ioo (0:ℝ) d
  endpt : f t = Sense.around x r u
  beyond : ∀ s ∈ Ioc t d, r < sizeAt x f s

theorem last_exit (c : Continuous f) (k : 0 < d) (v : f 0 = x) (q : f d ≠ x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ t u, Last x f d r t u := by
  have b : 0 < sizeAt x f d := norm_pos (sub_ne_zero.mpr q)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds b)] with r p l
  obtain ⟨t,w,h,j⟩ := scalar_last (sizeAt_cont x c) k
    (r:=r) (by simpa [sizeAt,v,SumBall.norm] using (show 0 < r from p)) l
  refine ⟨t,arg (f t-x),w,?_,j⟩
  have z : f t - x ≠ 0 := by
    intro e
    unfold sizeAt at h
    rw [e] at h
    exact (show 0 < r from p).ne (by simpa [SumBall.norm] using h)
  change f t = x + Winding.ray r _
  rw [← h,sizeAt,recover z,add_sub_cancel]

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
