import ArborescentTopology.TorusEnclosure

/-!
# Enclosing any compact planar lift in a single embedded open disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

theorem angle_chart : ∃ f : ℝ → Angle, IsOpenEmbedding f ∧ Dense (range f) := by
  let p := AddCircle.openPartialHomeomorphCoe (2:ℝ) (-1)
  have s : p.source = Ioo (-1 : ℝ) 1 := by
    unfold p
    rw [AddCircle.openPartialHomeomorphCoe_source,show (-1:ℝ)+2=1 by norm_num]
  let e : ℝ ≃ₜ p.source := s.symm ▸ (orderIsoIooNegOneOne ℝ).toHomeomorph
  let h := e.trans p.toHomeomorphSourceTarget
  refine ⟨Subtype.val ∘ h,p.open_target.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding,?_⟩
  rw [h.surjective.range_comp,Subtype.range_coe]
  change Dense ({phase (-1)} : Set Angle)ᶜ
  apply dense_iff_inter_open.mpr
  intro U o n
  by_contra v
  have t : U ⊆ {phase (-1)} := fun x a => by
    by_contra b
    exact v ⟨x,a,b⟩
  have w : U = {phase (-1)} := by
    obtain ⟨x,d⟩ := n
    exact Subset.antisymm t (singleton_subset_iff.mpr ((show x = _ from t d) ▸ d))
  exact singleton_ne_univ _ ((show IsClopen {phase (-1)} from
    ⟨isClosed_singleton,w ▸ o⟩).eq_univ (singleton_nonempty _))

theorem dense_chart : ∃ j : Plane → Torus, IsOpenEmbedding j ∧ Dense (range j) := by
  obtain ⟨f,o,h⟩ := angle_chart
  exact ⟨Prod.map f f,o.prodMap o,by rw [range_prodMap];exact h.prod h⟩

theorem in_unit {D : Set Plane} (c : IsCompact D) :
    ∃ e : Plane ≃ₜ Plane, D ⊆ e '' unit := by
  obtain ⟨r,k⟩ := c.bddAbove_image
    (show Continuous (fun x : Plane => x.1^2+x.2^2) by fun_prop).continuousOn
  let b := |r|+1
  have p : 0 < b := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let e : Plane ≃ₜ Plane := .smulOfNeZero b⁻¹ (inv_ne_zero p.ne')
  refine ⟨e.symm,fun x d => ⟨e x,?_,e.symm_apply_apply _⟩⟩
  change (b⁻¹*x.1)^2+(b⁻¹*x.2)^2 < 1
  rw [mul_pow,mul_pow,← mul_add,inv_pow,← div_eq_inv_mul,div_lt_one (sq_pos_of_pos p)]
  have l : x.1^2+x.2^2 ≤ r := k ⟨x,d,rfl⟩
  unfold b
  nlinarith [le_abs_self r,abs_nonneg r]

theorem in_disk (K : Set Torus) (t : Planar K) : InDisk K := by
  obtain ⟨j,o,q⟩ := dense_chart
  obtain ⟨f,m⟩ := move_planar t o.isOpen_range q
  have c : IsCompact K := by
    obtain ⟨D,k,_,rfl⟩ := t
    exact k.image wrap_quotient.continuous
  let h := f.symm ∘ j
  have u := f.symm.isOpenEmbedding.comp o
  have d : K ⊆ range h := by
    intro x e
    obtain ⟨w,b⟩ := m e
    exact ⟨_,f.symm_apply_eq.mpr b⟩
  have g : IsCompact (h ⁻¹' K) := u.toIsEmbedding.isCompact_iff.mpr (by
    rwa [image_preimage_eq_of_subset d])
  obtain ⟨e,v⟩ := in_unit g
  refine ⟨h ∘ e,u.comp e.isOpenEmbedding,?_⟩
  rw [image_comp]
  exact (image_preimage_eq_of_subset d).symm.subset.trans (image_mono v)

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
