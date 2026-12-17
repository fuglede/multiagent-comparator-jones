import ArborescentTopology.CapCollar

/-!
# Pulling the closed branched cover back to a hemisphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Extremal
attribute [local irreducible] Ball.pt hem

variable {A : Set Ball}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {s : Y → RoundThree} {ρ : Y → Y}

theorem extend_chart {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (h : LocalExtension Z) {i : X → Z} (k : IsEmbedding i) {x : X}
    (j : Set.range i ∈ 𝓝 (i x)) {V : Set X} (v : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, Extends U V := by
  obtain ⟨S,s,t⟩ := h _ _ (near_image k j v)
  refine ⟨i ⁻¹' S,k.continuous.continuousAt s,?_⟩
  intro T _ _ L l f a b
  obtain ⟨g,u,m,e⟩ := t l (i ∘ f) (k.continuous.comp_continuousOn a) (fun _ q => b q)
  choose r z w using m
  have d : i ∘ r = g := funext w
  exact ⟨r,k.continuous_iff.mpr (d.symm ▸ u),z,fun x p => k.injective ((w x).trans (e p))⟩

theorem band_extension : LocalExtension Band := interval_extension.prod torus_extension

theorem band_near {X : Type} [TopologicalSpace X] {i : Band → X} (k : IsEmbedding i)
    {x : X} (a : Set.range i ∈ 𝓝 x) {V : Set X} (t : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, Extends U V := by
  obtain ⟨U,u,b⟩ := band_extension.embedded k (mem_of_mem_nhds a) t
  exact ⟨_,inter_mem u a,b.enlarge Set.inter_subset_left⟩

theorem restrict_cap {K : Set RoundThree} (a : ∀ x, hemi false x ∈ K ↔ x ∈ A) (d : BranchMap s ρ K) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (p : X → Ball) (τ : X → X) (i : X → Y),
      BranchMap p τ A ∧ IsEmbedding i ∧ (∀ x, s (i x) = hemi false (p x)) ∧
      (∀ x, i (τ x) = ρ (i x)) ∧ Set.range i = s ⁻¹' Set.range (hemi false) := by
  let U := s ⁻¹' Set.range (hemi false)
  have : CompactSpace U := isCompact_iff_compactSpace.mp
    (((isCompact_range (hemi_embed false).continuous).isClosed.preimage
      d.quotient.continuous).isCompact)
  let i : U → Y := Subtype.val
  have k : IsEmbedding i := IsEmbedding.subtypeVal
  have u (x : U) : ∃ b, hemi false b = s (i x) := x.prop
  choose p h using u
  let τ : U → U := fun x => ⟨ρ (i x),p x,(h x).trans (d.over _).symm⟩
  have H : hemi false ∘ p = s ∘ i := funext h
  have c := (hemi_embed false).continuous_iff.mpr (H.symm ▸
    (d.quotient.continuous.comp k.continuous) : Continuous (hemi false ∘ p))
  have b : Function.Surjective p := by
    intro z
    obtain ⟨y,e⟩ := d.quotient.surjective (hemi false z)
    exact ⟨⟨y,z,e.symm⟩,(hemi_embed false).injective ((h _).trans e)⟩
  refine ⟨U,_,this,inferInstance,p,τ,i,?_,k,fun x => (h x).symm,fun _ => rfl,Subtype.range_coe⟩
  refine ⟨c.isClosedMap.isQuotientMap c b,k.continuous_iff.mpr (d.continuous.comp k.continuous),
    fun x => Subtype.ext (d.invol _),?_,?_⟩
  · intro x y
    rw [← (hemi_embed false).injective.eq_iff,h,h,d.orbit,
      ← k.injective.eq_iff (a := x) (b := y),← k.injective.eq_iff (a := x) (b := τ y)]
  intro x
  rw [← a,h,d.fixed,← k.injective.eq_iff]

end Jones.Arborescent.Pillow.Geometry.Comparison
