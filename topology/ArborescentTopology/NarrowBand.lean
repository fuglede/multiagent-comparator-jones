import ArborescentTopology.PairedBands

/-!
# Shrinking and transporting marked boundary collars
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem near_image {f : X → Y} (h : IsEmbedding f) {x : X}
    (j : Set.range f ∈ 𝓝 (f x)) {U : Set X} (k : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  have t := image_mem_map (m := f) k
  rwa [h.map_nhds_eq,nhdsWithin_eq_nhds.mpr j] at t

omit [TopologicalSpace X] in
theorem near_comp {Z : Type} [TopologicalSpace Z] {f : X → Y} {g : Y → Z}
    (h : IsEmbedding g) {x : Y} (j : Set.range g ∈ 𝓝 (g x))
    (k : Set.range f ∈ 𝓝 x) : Set.range (g ∘ f) ∈ 𝓝 (g x) :=
  Set.range_comp g f ▸ near_image h j k

theorem compress {U : Set I} (u : U ∈ 𝓝 (1:I)) :
    ∃ f : I → I, IsEmbedding f ∧ f 1 = 1 ∧ Set.range f ∈ 𝓝 (1:I) ∧ Set.range f ⊆ U := by
  obtain ⟨a,t,k⟩ := exists_Ioc_subset_of_mem_nhds u ⟨0,zero_lt_one⟩
  let b := ((a:ℝ)+1)/2
  have p : (a:ℝ) < 1 := t
  have d : 0 < 1-b := by unfold b;linarith
  have v : (a:ℝ) < b := by unfold b;linarith
  let f (z : I) : I := ⟨b + (1-b)*z,by
    constructor
    · linarith [a.prop.1,mul_nonneg d.le z.prop.1]
    linarith [mul_le_of_le_one_right d.le z.prop.2]⟩
  have j : IsEmbedding f := by
    have c : Continuous f := by unfold f;fun_prop
    apply IsClosedEmbedding.isEmbedding
    apply c.isClosedEmbedding
    intro x y e
    exact Subtype.ext (mul_left_cancel₀ d.ne' (add_left_cancel (congrArg Subtype.val e)))
  refine ⟨f,j,Subtype.ext (by simp [f]),?_,?_⟩
  · have w : b < ((1:I):ℝ) := by simp;linarith
    filter_upwards [continuous_subtype_val.continuousAt.eventually (lt_mem_nhds w)] with z h
    change b < z.val at h
    let y : I := ⟨(z.val-b)/(1-b),div_nonneg (sub_nonneg.mpr h.le) d.le,
      (div_le_one d).mpr (by linarith [z.prop.2])⟩
    exact ⟨y,Subtype.ext (by simp [f,y,mul_div_cancel₀ _ d.ne'])⟩
  rintro _ ⟨z,rfl⟩
  apply k
  exact ⟨show a.val < b + (1-b)*z by linarith [mul_nonneg d.le z.prop.1],(f z).prop.2⟩

theorem subband_param {U : Set Band} (h : ∀ t, U ∈ 𝓝 (atWall t)) :
    ∃ f : Band → Band, (∃ h : I → I, f = Prod.map h id) ∧ IsEmbedding f ∧ (∀ t, f (atWall t) = atWall t) ∧
      (∀ t, Set.range f ∈ 𝓝 (atWall t)) ∧ ∀ x, f x ∈ U := by
  have a : ({1} : Set I) ×ˢ (Set.univ : Set Torus) ⊆ interior U := by
    rintro ⟨s,t⟩ ⟨e,_⟩
    rw [show s = 1 from e]
    exact mem_interior_iff_mem_nhds.mpr (h t)
  obtain ⟨V,W,v,_,b,c,d⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior a
  obtain ⟨f,p,e,k,l⟩ := compress (v.mem_nhds (b rfl))
  refine ⟨Prod.map f id,⟨_,rfl⟩,p.prodMap IsEmbedding.id,fun t => Prod.ext e rfl,?_,?_⟩
  · intro t
    filter_upwards [continuous_fst.continuousAt.eventually (show ∀ᶠ s in 𝓝 (atWall t).1,
      s ∈ Set.range f from k)] with z j
    obtain ⟨y,g⟩ := j
    exact ⟨(y,z.2),Prod.ext g rfl⟩
  intro x
  exact interior_subset (d ⟨l ⟨_,rfl⟩,c trivial⟩)

theorem subband {U : Set Band} (h : ∀ t, U ∈ 𝓝 (atWall t)) :
    ∃ f : Band → Band, IsEmbedding f ∧ (∀ t, f (atWall t) = atWall t) ∧
      (∀ t, Set.range f ∈ 𝓝 (atWall t)) ∧ ∀ x, f x ∈ U := by
  obtain ⟨f,_,k⟩ := subband_param h
  exact ⟨f,k⟩

namespace Collar

variable {i : Torus → X} {j : Torus → Y}

theorem push (p : Collar i) {f : X → Y} (h : IsEmbedding f) (a : ∀ t, f (i t) = j t)
    (b : ∀ t, Set.range f ∈ 𝓝 (j t)) : Nonempty (Collar j) := by
  refine ⟨⟨f ∘ p.put,h.comp p.embed,fun t => ?_,fun t => ?_⟩⟩
  · rw [Function.comp_apply,p.wall,a]
  rw [← a]
  exact near_comp h (by rw [a];exact b t) (p.near _)

theorem pull_param (p : Collar j) {f : X → Y} (h : IsEmbedding f) (a : ∀ t, f (i t) = j t)
    (b : ∀ t, Set.range f ∈ 𝓝 (j t)) :
    ∃ (q : Collar i) (g : I → I), ∀ z, f (q.put z) = p.put (Prod.map g id z) := by
  have k (t) : p.put ⁻¹' Set.range f ∈ 𝓝 (atWall t) := by
    apply p.embed.continuous.continuousAt
    rw [atWall,p.wall];exact b t
  obtain ⟨g,⟨g₀,hg⟩,u,e,t,w⟩ := subband_param k
  choose v r using w
  have m : f ∘ v = p.put ∘ g := funext r
  have l : IsEmbedding (f ∘ v) := m.symm ▸ p.embed.comp u
  refine ⟨⟨v,IsEmbedding.of_comp (h.continuous_iff.mpr l.continuous) h.continuous l,?_,?_⟩,g₀,fun z => (r z).trans (by rw [hg])⟩
  · intro z
    apply h.injective
    rw [a,show f (v (1,z)) = _ from r (atWall z),e,atWall,p.wall]
  intro z
  have n : Set.range (f ∘ v) ∈ 𝓝 (f (i z)) := by
    rw [m,a,← p.wall z]
    exact near_comp p.embed (by rw [p.wall];exact p.near z) (t z)
  filter_upwards [h.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 (f (i z)),
    y ∈ Set.range (f ∘ v) from n)] with x k
  obtain ⟨y,d⟩ := k
  exact ⟨y,h.injective d⟩

theorem pull (p : Collar j) {f : X → Y} (h : IsEmbedding f) (a : ∀ t, f (i t) = j t)
    (b : ∀ t, Set.range f ∈ 𝓝 (j t)) : Nonempty (Collar i) := by
  obtain ⟨q,_⟩ := p.pull_param h a b
  exact ⟨q⟩

end Collar

end Jones.Arborescent.Pillow.Geometry.Charts
