import ArborescentTopology.PantsPorts

/-!
# Separating off a closed product neighborhood of a torus port
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X : Type} [TopologicalSpace X] {i : Torus → X}

structure Strip (i : Torus → X) where
  place : Band → X
  embed : IsEmbedding place
  wall : ∀ t, place (atWall t) = i t
  inner : IsOpen (place '' {z | 0 < z.1})

theorem near_end (F : Charts.Collar i) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ z : Band, b < z.1.val →
      Set.range F.put ∈ 𝓝 (F.put z) := by
  let U := F.put ⁻¹' interior (Set.range F.put)
  have a : ({1} : Set I) ×ˢ (Set.univ : Set Torus) ⊆ U := by
    rintro ⟨s,t⟩ ⟨e,_⟩
    rw [show s = 1 from e]
    apply mem_interior_iff_mem_nhds.mpr
    rw [F.wall]
    exact F.near _
  obtain ⟨V,W,v,_,b,c,d⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (isOpen_interior.preimage F.embed.continuous) a
  obtain ⟨u,t,k⟩ := exists_Ioc_subset_of_mem_nhds (v.mem_nhds (b rfl)) ⟨0,zero_lt_one⟩
  exact ⟨u,u.prop.1,t,fun z p => mem_interior_iff_mem_nhds.mp
    (d (show z ∈ V ×ˢ W from ⟨k ⟨p,z.1.prop.2⟩,c trivial⟩))⟩

theorem strip (F : Charts.Collar i) : Nonempty (Strip i) := by
  obtain ⟨b,h,k,p⟩ := near_end F
  have t := sub_pos.mpr k
  let g (s : I) : I := ⟨b+(1-b)*s,by
    constructor
    · exact add_nonneg h (mul_nonneg t.le s.prop.1)
    linarith [mul_le_of_le_one_right t.le s.prop.2]⟩
  have c : Continuous g := by unfold g;fun_prop
  have a : IsEmbedding g :=
    (c.isClosedEmbedding fun _ _ e =>
      Subtype.ext (mul_left_cancel₀ t.ne' (add_left_cancel (congrArg Subtype.val e)))).isEmbedding
  let f : Band → Band := Prod.map g id
  refine ⟨⟨F.put ∘ f,F.embed.comp (a.prodMap IsEmbedding.id),?_,?_⟩⟩
  · intro z
    have e : g 1 = 1 := Subtype.ext (by simp [g])
    simp [f,atWall,e,F.wall]
  let S := {z : Band | b < z.1.val}
  have j : IsOpen S := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
  have e : f '' {z | 0 < z.1} = S := by
    ext z
    constructor
    · rintro ⟨⟨s,y⟩,l,rfl⟩
      change b < b+(1-b)*s
      exact lt_add_of_pos_right _ (mul_pos t l)
    intro l
    change b < z.1.val at l
    let s : I := ⟨(z.1.val-b)/(1-b),div_nonneg (by linarith) t.le,
      (div_le_one t).mpr (by linarith [z.1.prop.2])⟩
    refine ⟨(s,z.2),div_pos (sub_pos.mpr l) t,Prod.ext (Subtype.ext ?_) rfl⟩
    change b+(1-b)*((z.1.val-b)/(1-b)) = z.1.val
    rw [mul_div_cancel₀ _ t.ne'];ring
  rw [Set.image_comp,e]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,l,rfl⟩
  exact near_image F.embed (p z l) (j.mem_nhds l)

end Jones.Arborescent.Pillow.Geometry.Graph
