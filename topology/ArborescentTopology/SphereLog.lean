import ArborescentTopology.PointDegree

/-!
# Real lifts on a punctured sphere and local degree
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

variable {p q x : Boundary} {U A B : Set Boundary}

open Periods

def phaseMap : ℝ →+ Angle := ⟨⟨phase,rfl⟩,fun _ _ => rfl⟩

theorem plane_log {f : Plane → Angle} (a : Continuous f) :
    ∃ g : Plane → ℝ, Continuous g ∧ ∀ x, phase (g x) = f x := by
  let H : C(I × Plane,Angle) :=
    ⟨fun z => f ((z.1:ℝ) • z.2),a.comp (continuous_fst.subtype_val.smul continuous_snd)⟩
  obtain ⟨u,h⟩ := phase_quotient.surjective (f 0)
  have b (x) : H (0,x) = phase ((ContinuousMap.const Plane u) x) := by simp [H,h]
  let L := circle_cover.liftHomotopy H _ b
  refine ⟨fun x => L (1,x),L.continuous.comp (continuous_const.prodMk continuous_id),?_⟩
  intro x
  have e : phase (L (1,x)) = H (1,x) := congrFun (circle_cover.liftHomotopy_lifts H _ b) (1,x)
  rw [e];simp [H]

theorem puncture_log {f : Boundary → Angle} (a : ContinuousOn f {p}ᶜ) :
    ∃ g : Boundary → ℝ, ContinuousOn g {p}ᶜ ∧ ∀ x, x ≠ p → phase (g x) = f x := by
  obtain ⟨g,b,c⟩ := plane_log (a.comp_continuous (point_open p).continuous
    (fun u => (plane p u).prop))
  refine ⟨g ∘ coords p,fun x k => (b.continuousAt.comp (coords_cont k)).continuousWithinAt,?_⟩
  intro x e
  rw [Function.comp_apply,c,Function.comp_apply,point_coords e]

theorem zero_degree {g : Angle → ℝ} (a : Continuous g) {n : ℤ}
    (b : ∀ t, phase (g t) = n • t) : n = 0 := by
  let f (t : ℝ) := g (phase 0) + n • t
  have k : Continuous f := continuous_const.add (continuous_id.zsmul n)
  have m : phase ∘ (g ∘ phase) = phase ∘ f := by
    funext t
    change phase (g (phase t)) = phaseMap (g (phase 0) + n • t)
    rw [b,map_add,map_zsmul]
    change _ = phase (g (phase 0)) + n • phase t
    rw [b,show phase 0 = 0 from rfl,smul_zero,zero_add]
  have w := circle_cover.eq_of_comp_eq (a.comp phase_quotient.continuous) k m 0
    (by simp [f])
  have v := congrFun w 2
  have t : phase 2 = phase 0 := phase_iff.mpr ⟨1,by norm_num⟩
  simp [t,f,zsmul_eq_mul] at v
  exact v

theorem log_near {f : Boundary → Angle} (a : ∀ᶠ x in 𝓝 p, ContinuousAt f x) :
    ∃ g : Boundary → ℝ, ∀ᶠ x in 𝓝 p, ContinuousAt g x ∧ phase (g x) = f x := by
  obtain ⟨u,h⟩ := phase_quotient.surjective (f p)
  let v := circle_cover.isLocalHomeomorph.localInverseAt u
  have m : f p ∈ v.source := h ▸ circle_cover.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  refine ⟨v ∘ f,?_⟩
  filter_upwards [a.self_of_nhds (v.open_source.mem_nhds m),a] with x k j
  exact ⟨(v.continuousAt k).comp j,
    circle_cover.isLocalHomeomorph.apply_localInverseAt_of_mem k⟩

/-- A nonzero multiple of the local winding coordinate has no
continuous real lift, even after adding a term regular at the centre. -/
theorem local_degree {f : Boundary → Angle} {n : ℤ} (a : p ≠ q)
    (b : ∀ᶠ x in 𝓝 p, ContinuousAt f x) {g : Boundary → ℝ}
    (c : ContinuousOn g {p}ᶜ)
    (e : ∀ᶠ x in 𝓝 p, x ≠ p → phase (g x) = n • wind q p x + f x) : n = 0 := by
  obtain ⟨l,d⟩ := log_near b
  obtain ⟨γ,h,w⟩ := small_loop a (e.and d)
  let u := fun z => g (γ z) - l (γ z)
  have k : Continuous u := by
    refine (c.comp_continuous h (fun z => (w z).2.1)).sub ?_
    exact continuous_iff_continuousAt.mpr fun z =>
      (w z).1.2.1.comp h.continuousAt
  apply zero_degree k
  intro t
  change phaseMap (g (γ t) - l (γ t)) = _
  rw [map_sub]
  change phase (g (γ t)) - phase (l (γ t)) = _
  rw [(w t).1.1 (w t).2.1,(w t).1.2.2,(w t).2.2,add_sub_cancel_right]

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
