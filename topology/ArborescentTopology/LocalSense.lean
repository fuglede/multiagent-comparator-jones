import ArborescentTopology.PlaneParity

/-!
# Computing orientation by testing any sufficiently small circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

theorem Degree.compare (h : Degree F m) {r : ℝ} (p : 0 < r)
    {H : I × Angle → Plane} (c : Continuous H) (k : ∀ z, H z ≠ 0)
    (a : ∀ z, H (0,z) = ray r z) (b : ∀ z, H (1,z) = F (ray r z) - F 0) :
    m = 1 := by
  let L (z : I × Angle) := arg (H z) - z.2
  have v : Continuous L := (arg_of c k).sub continuous_snd
  have u : Log (fun x => L (0,x)) := by
    refine ⟨fun _ => 0,continuous_const,fun x => ?_⟩
    simp [L,a,arg_ray p,phase]
  obtain ⟨f,w,e⟩ := shift v u
  obtain ⟨g,d,j⟩ := h
  let y (x : Angle) : Pairs := ⟨(ray r x,0),Winding.ray_ne p x⟩
  have t : Continuous y := ((ray_cont.comp (continuous_const.prodMk continuous_id)).prodMk
    continuous_const).subtype_mk _
  apply sub_eq_zero.mp
  apply zero_degree (w.sub (d.comp t))
  intro x
  change phase (f x) - phase (g (y x)) = _
  simp only [e,j,L,b,polar,onPairs,delta,y,sub_zero,arg_ray p,sub_sub_sub_cancel_left,sub_smul,
    one_smul]

def mix (t : I) (x y : Plane) := (1-(t:ℝ)) • x + (t:ℝ) • y

theorem mix_zero (x y) : mix 0 x y = x := by simp [mix]
theorem mix_one (x y) : mix 1 x y = y := by simp [mix]

theorem local_test (h : ∀ᶠ x in 𝓝 (0:Plane), x ≠ 0 → ∀ t, mix t x (F x - F 0) ≠ 0) :
    reverses F = false := by
  obtain ⟨D,s,b,l⟩ := mem_nhds_iff.mp h
  obtain ⟨r,p,q⟩ := disk_inside b.isClosed_compl (not_not.mpr l)
  have w (x) : ray r x ∈ D := by
    by_contra v
    have := q _ v
    rw [Winding.size,sub_zero,ray_norm p] at this
    exact (lt_irrefl _ this)
  let H (z : I × Angle) := mix z.1 (ray r z.2) (F (ray r z.2) - F 0)
  have a : Continuous (fun z : I × Angle => ray r z.2) :=
    ray_cont.comp (continuous_const.prodMk continuous_snd)
  have c : Continuous H := ((continuous_const.sub continuous_fst.subtype_val).smul a).add
    (continuous_fst.subtype_val.smul ((F.continuous.comp a).sub continuous_const))
  obtain ⟨m,j⟩ := degree_exists F
  have t := j.compare p c (fun z => s (w z.2) (Winding.ray_ne p z.2) z.1)
    (fun z => mix_zero ..) (fun z => mix_one ..)
  exact (preserved F).mpr (t ▸ j)

theorem mirror : reverses (flipPlane true false) = true := by
  apply (reversed _).mpr
  refine ⟨fun _ => 0,continuous_const,fun z => ?_⟩
  have e : delta (onPairs (flipPlane true false) z) = (-(delta z).1,(delta z).2) := by
    apply Prod.ext
    · simp [delta,onPairs,flipPlane,reflectAxis]
      ring
    rfl
  have k : polar (onPairs (flipPlane true false) z) = -polar z := by
    apply vector_inj
    rw [polar,arg_eq (delta_ne _),e]
    have w : vector (-polar z) = (-(vector (polar z)).1,(vector (polar z)).2) := by
      unfold vector
      rw [rim_neg]
      rfl
    rw [w,polar,arg_eq (delta_ne _)]
    simp [unitVec,SumBall.norm,neg_div]
  simp [k,phase]

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
