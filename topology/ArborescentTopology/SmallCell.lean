import ArborescentTopology.PillowTiles

/-!
# Compressing a connected compact set into one small open square
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set Metric

variable {A U : Set Plane} {r : ℝ}

theorem core_dense (d : 0 < r) : Dense (⋃ i, core r i) := by
  intro x
  obtain ⟨i,a⟩ := tile_at d x
  rw [← closure_core d] at a
  exact closure_mono (subset_iUnion _ i) a

theorem single_core (d : 0 < r) (c : IsConnected A) (s : A ⊆ ⋃ i, core r i) :
    ∃ i, A ⊆ core r i := by
  obtain ⟨x,h⟩ := c.nonempty
  obtain ⟨i,b⟩ := mem_iUnion.mp (s h)
  let V := ⋃ j ∈ ({i} : Set Index)ᶜ, core r j
  have v : IsOpen V := isOpen_biUnion (fun j _ => core_open r j)
  refine ⟨i,c.isPreconnected.subset_left_of_subset_union (core_open r i) v ?_ ?_ ⟨x,h,b⟩⟩
  · apply disjoint_left.mpr
    intro x h g
    obtain ⟨j,l,n⟩ := mem_iUnion₂.mp g
    exact l (tile_unique d n (by rw [← closure_core d];exact subset_closure h))
  intro y m
  obtain ⟨j,e⟩ := mem_iUnion.mp (s m)
  by_cases a : j = i
  · exact .inl (a ▸ e)
  exact .inr (mem_iUnion₂.mpr ⟨j,a,e⟩)

theorem one_square (k : IsCompact A) (c : IsConnected A) (h : Shrinkable A)
    (o : IsOpen U) (s : A ⊆ U) :
    ∃ (f : Plane ≃ₜ Plane) (r : ℝ) (i : Index), 0 < r ∧ f '' A ⊆ core r i ∧
      f ⁻¹' core r i ⊆ U := by
  obtain ⟨a,p,q⟩ := k.exists_thickening_subset_open o s
  let r := a/4
  have d : 0 < r := by unfold r;positivity
  let V := thickening r A
  obtain ⟨f,w,g⟩ := h V isOpen_thickening (self_subset_thickening d A) _
    (isOpen_iUnion (core_open r)) (core_dense d)
  obtain ⟨i,b⟩ := single_core d (c.image _ f.continuous.continuousOn) g.image_subset
  have t : core r i ⊆ U := by
    obtain ⟨x,m⟩ := c.nonempty
    have e : f x ∈ V := by
      by_contra v
      apply v
      rw [f.injective (w _ v)]
      exact self_subset_thickening d A m
    have j : core r i ⊆ tile r i := by rw [← closure_core d];exact subset_closure
    intro y l
    obtain ⟨z,u,h⟩ := mem_thickening_iff.mp e
    apply q
    refine mem_thickening_iff.mpr ⟨z,u,?_⟩
    have v := tile_dist (j l) (j (b ⟨x,m,rfl⟩))
    linarith [dist_triangle y (f x) z,show r = a/4 from rfl]
  refine ⟨f,r,i,d,b,fun y l => ?_⟩
  by_cases v : y ∈ V
  · obtain ⟨z,u,hr⟩ := mem_thickening_iff.mp v
    exact q (mem_thickening_iff.mpr ⟨z,u,by linarith [show r = a/4 from rfl]⟩)
  exact t ((w _ v) ▸ (show f y ∈ core r i from l))

theorem open_interval {a b : ℝ} (h : a < b) :
    ∃ f : ℝ → ℝ, IsOpenEmbedding f ∧ range f = Ioo a b := by
  let e := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let u := (b-a)/2
  let v := (a+b)/2
  have p : 0 < u := half_pos (sub_pos.mpr h)
  let g : ℝ ≃ₜ ℝ := (Homeomorph.smulOfNeZero u p.ne').trans (Homeomorph.addRight v)
  have l (x : ℝ) : g x ∈ Ioo a b ↔ x ∈ Ioo (-1 : ℝ) 1 := by
    change a < u*x+v ∧ u*x+v < b ↔ -1 < x ∧ x < 1
    rw [← mul_lt_mul_iff_right₀ p (b := -1),← mul_lt_mul_iff_right₀ p (b := x) (c := 1)]
    constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith [show u = (b-a)/2 from rfl,
      show v = (a+b)/2 from rfl]
  refine ⟨g ∘ Subtype.val ∘ e,g.isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding),?_⟩
  rw [range_comp,e.surjective.range_comp,Subtype.range_coe]
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  rw [Screen.in_image,g.symm_apply_apply,l]

theorem square_chart (d : 0 < r) (i : Index) :
    ∃ g : Plane → Plane, IsOpenEmbedding g ∧ range g = core r i := by
  obtain ⟨f,s,e⟩ := open_interval (strip_lt d i.1)
  obtain ⟨g,t,h⟩ := open_interval (strip_lt d i.2)
  exact ⟨Prod.map f g,s.prodMap t,by rw [range_prodMap,e,h];rfl⟩

theorem shrink_chart (k : IsCompact A) (c : IsConnected A) (h : Shrinkable A)
    (o : IsOpen U) (s : A ⊆ U) :
    ∃ j : Plane → Plane, IsOpenEmbedding j ∧ A ⊆ range j ∧ range j ⊆ U := by
  obtain ⟨f,r,i,d,b,t⟩ := one_square k c h o s
  obtain ⟨g,u,e⟩ := square_chart d i
  refine ⟨f.symm ∘ g,f.symm.isOpenEmbedding.comp u,?_,?_⟩ <;> rw [range_comp,e]
  · exact fun x m => ⟨f x,b ⟨x,m,rfl⟩,f.symm_apply_apply _⟩
  rintro _ ⟨x,m,rfl⟩
  exact t (show f (f.symm x) ∈ core r i by rwa [f.apply_symm_apply])

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
