import ArborescentTopology.ExitSite

/-!
# Extending a Euclidean isotopy across the point at infinity
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open Brown Sampling

local instance : CompactSpace RoundThree := round.surjective.compactSpace round.continuous

def extend (e : Space ≃ₜ Space) (x : RoundThree) :=
  if x = Brown.north then Brown.north else Brown.embedPt (e (Brown.projectPt x))

theorem at_north (e) : extend e Brown.north = Brown.north := by simp [extend]

theorem at_point (e x) : extend e (Brown.embedPt x) = Brown.embedPt (e x) := by
  simp [extend,Brown.embed_ne,Brown.project_embed]

theorem extend_inverse (e x) : extend e.symm (extend e x) = x := by
  by_cases k : x = Brown.north
  · rw [k,at_north,at_north]
  rw [← Brown.embed_project x k,at_point,at_point,e.symm_apply_apply]

theorem project_cont : ContinuousOn Brown.projectPt {Brown.north}ᶜ :=
  continuousOn_iff_continuous_domRestrict.mpr Brown.chart.symm.continuous

theorem bounded_preimage (H : Isotopy Space) {U : Set RoundThree}
    (c : IsClosed U) (v : Brown.north ∉ U) :
    ∃ V : Set RoundThree, IsClosed V ∧ Brown.north ∉ V ∧
      ∀ t x, extend (H.atTime t) x ∈ U → x ∈ V := by
  have b := c.isCompact.image_of_continuousOn (project_cont.mono
    (show U ⊆ {Brown.north}ᶜ from fun _ h e => v ((show _ = Brown.north from e) ▸ h)))
  let f (z : I × Space) := Brown.embedPt ((H.atTime z.1).symm z.2)
  have l : Continuous f := north_chart.comp H.backward
  refine ⟨_,((isCompact_univ.prod b).image l).isClosed,?_,?_⟩
  · rintro ⟨_,_,e⟩
    exact Brown.embed_ne _ e
  intro t x k
  have h : x ≠ Brown.north := by intro e;rw [e,at_north] at k;exact v k
  rw [extend,ite_eq_right h] at k
  refine ⟨(t,H.atTime t (Brown.projectPt x)),⟨trivial,_,k,Brown.project_embed _⟩,?_⟩
  simp only [f,Homeomorph.symm_apply_apply,Brown.embed_project x h]

theorem extend_cont (H : Isotopy Space) :
    Continuous (fun z : I × RoundThree => extend (H.atTime z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,x⟩
  by_cases q : x = Brown.north
  · subst x
    intro W w
    simp only [at_north] at w
    obtain ⟨V,l,k,m⟩ := bounded_preimage H isOpen_interior.isClosed_compl
      (not_not.mpr (mem_interior_iff_mem_nhds.mpr w))
    change ∀ᶠ z : I × RoundThree in 𝓝 (t,Brown.north), extend (H.atTime z.1) z.2 ∈ W
    filter_upwards [(continuous_snd.tendsto (t,Brown.north)) (l.isOpen_compl.mem_nhds k)]
      with z h
    exact interior_subset (by by_contra v;exact h (m _ _ v))
  have p := project_cont.continuousAt (isOpen_compl_singleton.mem_nhds q)
  have b : Tendsto (fun z : I × RoundThree => Brown.projectPt z.2)
      (𝓝 (t,x)) (𝓝 (Brown.projectPt x)) :=
    Tendsto.comp p (continuous_snd.tendsto (t,x))
  have a : ContinuousAt (fun z : I × RoundThree =>
      Brown.embedPt (H.atTime z.1 (Brown.projectPt z.2))) (t,x) :=
    (north_chart.comp H.forward).continuousAt.comp (f := fun z : I × RoundThree =>
      (z.1,Brown.projectPt z.2)) (continuousAt_fst.prodMk_nhds b)
  apply a.congr
  filter_upwards [(continuous_snd.tendsto (t,x)) (isOpen_compl_singleton.mem_nhds q)] with z k
  simp only [extend,ite_eq_right (show z.2 ≠ Brown.north from k)]

theorem compactify {A B : Set Space} (h : Ambient A B) :
    Ambient (Brown.embedPt '' A) (Brown.embedPt '' B) := by
  obtain ⟨H,j,rfl⟩ := h
  have b (t) : Function.Bijective (extend (H.atTime t)) :=
    ⟨Function.LeftInverse.injective (extend_inverse _),
      Function.RightInverse.surjective (extend_inverse (H.atTime t).symm)⟩
  obtain ⟨L,l⟩ := Isotopy.of_compact _ (extend_cont H) b
  refine ⟨L,fun x => ?_,?_⟩
  · by_cases k : x = Brown.north
    · rw [k,l,at_north]
    rw [l,extend,ite_eq_right k,j,Brown.embed_project _ k]
  rw [image_image,image_image]
  exact image_congr (fun _ _ => by rw [l,at_point])

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
