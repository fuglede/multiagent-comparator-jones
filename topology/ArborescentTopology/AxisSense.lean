import ArborescentTopology.ChartParity

/-!
# A planar change of coordinates preserving the directed axis germs has degree one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

def line (b : Bool) (x : ℝ) : Plane := if b then (0,x) else (x,0)

def Aligned (F : Plane ≃ₜ Plane) :=
  F 0 = 0 ∧ ∀ b, ∀ᶠ t : ℝ in 𝓝 0, ∃ s, F (line b t) = line b s ∧ (t ≠ 0 → 0 < t*s)

theorem avoids_vertical (a : Aligned F) (b : Aligned F.symm) :
    ∀ᶠ z in 𝓝 (0:Plane), (F z).1 = 0 → z.1 = 0 := by
  have t : Tendsto (fun z => (F z).2) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,a.1,Prod.snd_zero] using F.continuous.snd.continuousAt (x := 0)
  filter_upwards [t.eventually (b.2 true)] with z k
  intro h
  obtain ⟨s,r,_⟩ := k
  have j : line true (F z).2 = F z := Prod.ext h.symm rfl
  rw [j,F.symm_apply_apply] at r
  exact congrArg Prod.fst r

theorem preserves (a : Aligned F) (b : Aligned F.symm) : reverses F = false := by
  obtain ⟨r,p,k⟩ := Metric.eventually_nhds_iff.mp (avoids_vertical a b)
  apply local_test
  have v := (continuousAt_fst (p := (0:Plane))).eventually (a.2 false)
  have w := (continuousAt_snd (p := (0:Plane))).eventually (a.2 true)
  filter_upwards [v,w,Metric.ball_mem_nhds (0:Plane) p] with z u h q
  intro j
  rw [a.1,sub_zero]
  apply mix_off j
  intro s l e
  by_cases d : z.1 = 0
  · obtain ⟨y,c,g⟩ := h
    have m : line true z.2 = z := Prod.ext d.symm rfl
    have n : z.2 ≠ 0 := fun f => j (Prod.ext d f)
    rw [m,e] at c
    have t : -s*z.2 = y := congrArg Prod.snd c
    have g := g n
    rw [← t] at g
    nlinarith [mul_nonneg l (sq_nonneg z.2)]
  obtain ⟨y,c,g⟩ := u
  let f (t : I) := z.1*(F (z.1,(t:ℝ)*z.2)).1
  have cf : Continuous f := by unfold f;fun_prop
  have z0 : 0 < f 0 := by
    have o : F (z.1,0) = (y,0) := c
    simpa [f,o] using g d
  have z1 : f 1 ≤ 0 := by
    simp only [f,show ((1:I):ℝ) = 1 from rfl,one_mul,Prod.mk.eta,e,Prod.smul_fst,smul_eq_mul]
    nlinarith [mul_nonneg l (sq_nonneg z.1)]
  obtain ⟨t,tv⟩ := intermediate_value_univ 1 0 cf (show 0 ∈ Icc _ _ from ⟨z1,z0.le⟩)
  apply d
  refine k (y := (z.1,(t:ℝ)*z.2)) ?_ ((mul_eq_zero.mp tv).resolve_left d)
  have m := Metric.mem_ball.mp q
  simp only [Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_0_eq_abs,max_lt_iff] at m ⊢
  rw [abs_mul,abs_of_nonneg t.prop.1]
  exact ⟨m.1,(mul_le_of_le_one_left (abs_nonneg _) t.prop.2).trans_lt m.2⟩

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
