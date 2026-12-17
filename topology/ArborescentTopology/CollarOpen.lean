import ArborescentTopology.CollarScale

/-!
# Open maps for transverse coordinates on a cylinder
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

theorem narrow_open (p : 0 < r) : IsOpenMap (narrow r) := by
  let f := Prod.map (id : ℝ → ℝ) (narrow r)
  have e : Function.Injective f := Function.injective_id.prodMap (narrow_strict p).injective
  have v := Sense.plane_open (F:=f) (continuous_id.prodMap (narrow_cont p))
    (fun _ => ⟨univ,univ_mem,e.injOn⟩)
  exact IsOpenMap.of_comp (continuous_snd (X:=ℝ)) Prod.snd_surjective
    (isOpenMap_snd.comp v)

theorem cylinder_open (a : Continuous F)
    (b : ∀ z, ∃ U ∈ 𝓝 z, InjOn F U) : IsOpenMap F := by
  let π := Prod.map phase (id : ℝ → ℝ)
  have c : Continuous π := phase_quotient.continuous.prodMap continuous_id
  have v : Function.Surjective π :=
    phase_quotient.surjective.prodMap Function.surjective_id
  refine IsOpenMap.of_comp c v (Sense.plane_open (a.comp c) ?_)
  intro x
  obtain ⟨U,h,e⟩ := b (π x)
  obtain ⟨V,l,k,m⟩ := circle_cover.isLocalHomeomorph.isLocallyInjective x.1
  have j : InjOn π (V ×ˢ univ) := m.prodMap (injOn_id _)
  exact ⟨(V ×ˢ univ) ∩ π ⁻¹' U,inter_mem
    ((l.prod isOpen_univ).mem_nhds ⟨k,trivial⟩) (c.continuousAt h),
    e.comp (j.mono inter_subset_left) inter_subset_right⟩

def narrowPlane (r : ℝ) := Prod.map (narrow r) (narrow r)

theorem small (p : 0 < r) (v) : dist (narrowPlane r v) 0 < 2*r := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,sub_zero]
  exact max_lt (narrow_small p v.1) (narrow_small p v.2)

theorem fixes (p : 0 < r) {v : Plane} (t : dist v 0 ≤ r) : narrowPlane r v = v := by
  simp only [Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] at t
  exact Prod.ext (narrow_fix p t.1) (narrow_fix p t.2)

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
