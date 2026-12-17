import ArborescentTopology.ProjectionCollapse

/-!
# Collapsing the complementary components of a fibred region to points
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X W B D : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace B]
variable {p : X → W} {q : X → B} {E : D → Set W} {b : D → B}

/-- Embedded central piece and its attached components. Boundary values
of the projection are constant on the intersection with each component. -/
structure Region (p : X → W) (E : D → Set W) (q : X → B) (b : D → B) : Prop where
  center : IsEmbedding p
  closed : ∀ i, IsClosed (E i)
  connected : ∀ i, IsPreconnected (E i)
  apart : ∀ i j, i ≠ j → Disjoint (E i) (E j)
  covers : ∀ w, (∃ x, p x = w) ∨ ∃ i, w ∈ E i
  meets : ∀ i, ∃ x, p x ∈ E i
  seam : ∀ i x, p x ∈ E i → q x = b i

omit [TopologicalSpace B] in
theorem Region.function (h : Region p E q b) :
    ∃ g : W → B, (∀ x, g (p x) = q x) ∧ ∀ i w, w ∈ E i → g w = b i := by
  have t (w : W) : ∃ z, (∀ x, p x = w → z = q x) ∧ ∀ i, w ∈ E i → z = b i := by
    rcases h.covers w with ⟨x,rfl⟩|⟨i,u⟩
    · exact ⟨q x,fun _ e => congrArg q (h.center.injective e.symm),fun j => h.seam j x⟩
    refine ⟨b i,fun x e => (h.seam i x (e.symm ▸ u)).symm,?_⟩
    intro j v
    by_cases e : i = j
    · rw [e]
    exact (Set.disjoint_left.mp (h.apart i j e) u v).elim
  choose g a c using t
  exact ⟨g,fun x => a _ x rfl,fun i w => c w i⟩

theorem Region.continuous [CompactSpace X] [T2Space W] [Finite D]
    (h : Region p E q b) (t : Continuous q)
    {g : W → B} (a : ∀ x, g (p x) = q x) (c : ∀ i w, w ∈ E i → g w = b i) :
    Continuous g := by
  apply continuous_iff_isClosed.mpr
  intro U k
  have e : g ⁻¹' U = p '' (q ⁻¹' U) ∪ ⋃ i : {i // b i ∈ U}, E i.val := by
    ext w
    constructor
    · intro l
      change g w ∈ U at l
      rcases h.covers w with ⟨x,rfl⟩|⟨i,u⟩
      · rw [a] at l
        exact .inl ⟨_,l,rfl⟩
      rw [c i w u] at l
      exact .inr (Set.mem_iUnion.mpr ⟨⟨i,l⟩,u⟩)
    rintro (⟨x,l,rfl⟩|v)
    · exact show g (p x) ∈ U by rw [a];exact l
    obtain ⟨i,u⟩ := Set.mem_iUnion.mp v
    exact show g w ∈ U by rw [c i.val w u];exact i.prop
  rw [e]
  exact (h.center.continuous.isClosedMap _ (k.preimage t)).union
    (isClosed_iUnion_of_finite fun i => h.closed _)

theorem Region.extend [CompactSpace X] [T2Space W] [Finite D]
    (h : Region p E q b) (u : Projection q) :
    ∃ g : W → B, Projection g ∧ (∀ x, g (p x) = q x) ∧ ∀ i w, w ∈ E i → g w = b i := by
  obtain ⟨g,a,c⟩ := h.function
  refine ⟨g,⟨h.continuous u.continuous a c,?_,?_⟩,a,c⟩
  · intro y
    obtain ⟨x,rfl⟩ := u.onto y
    exact ⟨p x,a x⟩
  intro y
  let S := p '' (q ⁻¹' {y})
  have m : IsPreconnected S := (u.fibers _).image _ h.center.continuous.continuousOn
  have r : S ⊆ g ⁻¹' {y} := by
    rintro _ ⟨x,d,rfl⟩
    exact (a x).trans d
  have t (w : W) (d : w ∈ g ⁻¹' {y}) :
      ∃ V, V ⊆ g ⁻¹' {y} ∧ w ∈ V ∧ S ⊆ V ∧ IsPreconnected V := by
    rcases h.covers w with ⟨x,rfl⟩|⟨i,l⟩
    · exact ⟨S,r,⟨x,(a x).symm.trans d,rfl⟩,Set.Subset.rfl,m⟩
    obtain ⟨x,k⟩ := h.meets i
    have j := (c i w l).symm.trans (show g w = y from d)
    have z : E i ⊆ g ⁻¹' {y} := fun w n => (c i w n).trans j
    exact ⟨S ∪ E i,Set.union_subset r z,.inr l,Set.subset_union_left,
      m.union (p x) ⟨x,(h.seam i x k).trans j,rfl⟩ k (h.connected i)⟩
  apply isPreconnected_of_forall_pair
  intro x l z k
  obtain ⟨U,j,e,o,p'⟩ := t x l
  obtain ⟨V,b',v,r',q'⟩ := t z k
  obtain ⟨w,d⟩ := u.onto y
  have n : p w ∈ S := ⟨w,d,rfl⟩
  exact ⟨U ∪ V,Set.union_subset j b',.inl e,.inr v,p'.union _ (o n) (r' n) q'⟩

end Jones.Arborescent.Pillow.Geometry.Graph
