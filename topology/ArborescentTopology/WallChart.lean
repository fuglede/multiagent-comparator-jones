import ArborescentTopology.WallCoordinates

/-!
# An open product chart over any planar chart of a boundary torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched Charts Direct

attribute [local instance] Branched.two_pos

theorem transverse_zoom {U : Set ℝ} (m : U ∈ 𝓝 0) :
    ∃ f : ℝ → ℝ, IsOpenEmbedding f ∧ StrictMono f ∧ f 0 = 0 ∧ ∀ x, f x ∈ U := by
  obtain ⟨e,a,t⟩ := Metric.mem_nhds_iff.mp m
  let f (x : ℝ) := e * (x / denom e x)
  have s : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left (denom_mono a h) a
  refine ⟨f,line_open ?_ s,s,by simp [f],?_⟩
  · have c : Continuous (denom e) := by unfold denom;fun_prop
    unfold f
    fun_prop (disch := exact fun _ => (denom_pos a _).ne')
  intro x
  apply t
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  dsimp [f]
  rw [abs_mul,abs_of_pos a,abs_div,abs_of_pos (denom_pos a _)]
  exact mul_lt_of_lt_one_right a ((div_lt_one (denom_pos a _)).mpr
    (lt_add_of_pos_of_le a (le_max_right ..)))

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    {i : Torus → X} {g : Torus ≃ₜ Torus} {j : Plane → Torus}

theorem wall_chart (F : Charts.Collar i) (E : Realization i g) (k : IsOpenEmbedding j) :
    ∃ e : Space → RoundThree, IsOpenEmbedding e ∧ (∀ p, e (p,0) = E.outside (i (j p))) ∧
      ∀ z, e z ∈ Set.range E.outside ↔ z.2 ≤ 0 := by
  obtain ⟨w,c,d,n,u⟩ := transverse F E
  let V := w ⁻¹' interior (Set.range w)
  have z (t) : cylinder (Charts.full.bands.left (Charts.atWall t)) = (t,0) :=
    Prod.ext rfl (sub_self (1:ℝ))
  have a : (Set.univ : Set Torus) ×ˢ ({0} : Set ℝ) ⊆ interior (cylinder '' V) := by
    rintro ⟨t,r⟩ ⟨_,m⟩
    rw [show r = 0 from m,← z]
    apply mem_interior_iff_mem_nhds.mpr
    apply near_image cylinder_embedding (by rw [z];exact cylinder_near t)
    apply (isOpen_interior.preimage c.continuous).mem_nhds
    rw [Set.mem_preimage,d]
    exact mem_interior_iff_mem_nhds.mpr (n t)
  obtain ⟨_,_,_,o,b,h,m⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior a
  obtain ⟨f,l,s,p,q⟩ := transverse_zoom (o.mem_nhds (h rfl))
  have t (x : Space) : Prod.map j f x ∈ cylinder '' V :=
    interior_subset (m ⟨b trivial,q x.2⟩)
  choose r v y using t
  have B : IsOpenEmbedding (cylinder ∘ r) := by
    rw [show cylinder ∘ r = Prod.map j f from funext y]
    exact k.prodMap l
  have L := cylinder_embedding.of_comp_iff.mp B.toIsEmbedding
  refine ⟨w ∘ r,⟨c.comp L,isOpen_iff_mem_nhds.mpr ?_⟩,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [Set.range_comp]
    apply near_image c (mem_interior_iff_mem_nhds.mp (v x))
    filter_upwards [cylinder_embedding.continuous.continuousAt.preimage_mem_nhds
      (B.isOpen_range.mem_nhds (Set.mem_range_self x))] with b h
    obtain ⟨a,e⟩ := h
    exact ⟨a,cylinder_embedding.injective e⟩
  · intro x
    rw [Function.comp_apply,← d]
    apply congrArg w
    apply cylinder_embedding.injective
    rw [y,z]
    exact Prod.ext rfl p
  intro x
  rw [Function.comp_apply,u,y]
  exact (show f x.2 ≤ 0 ↔ x.2 ≤ 0 by rw [← s.le_iff_le (a := x.2) (b := 0),p])

theorem exterior_contact (F : Charts.Collar i) (E : Realization i g) (k : IsOpenEmbedding j) :
    ∃ f, Contact j i f := by
  obtain ⟨_,c,d,h⟩ := wall_chart F E k
  apply face_contact E.joint.left c d h
  intro x t
  have n : E.outside x ∉ Set.range E.tube := by
    rintro ⟨y,e⟩
    obtain ⟨z,a,_⟩ := (E.joint.meet _ _).mp e.symm
    exact t ⟨z,a.symm⟩
  filter_upwards [(isCompact_range E.joint.right.continuous).isClosed.isOpen_compl.mem_nhds n]
    with y a
  exact (E.covers y).resolve_right a

end Jones.Arborescent.Pillow.Geometry.Brown
