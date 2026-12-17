import ArborescentTopology.SurfaceForms

/-!
# Connected fibres under composition and collapsing boundary circles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X B Y D : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
variable {p : X → B} {q : B → Y}

theorem Projection.preimage [CompactSpace X] [T2Space B] (h : Projection p)
    {A : Set B} (a : IsPreconnected A) : IsPreconnected (p ⁻¹' A) := by
  apply isPreconnected_closed_iff.mpr
  rintro U V u v w ⟨x,b,c⟩ ⟨y,d,e⟩
  have r : A ⊆ p '' U ∪ p '' V := by
    intro z l
    obtain ⟨t,rfl⟩ := h.onto z
    rcases w (show t ∈ p ⁻¹' A from l) with i|i
    · exact .inl ⟨_,i,rfl⟩
    exact .inr ⟨_,i,rfl⟩
  obtain ⟨z,l,⟨s,m,k⟩,⟨t,n,j⟩⟩ := isPreconnected_closed_iff.mp a _ _
    (h.continuous.isClosedMap U u) (h.continuous.isClosedMap V v) r
    ⟨p x,b,x,c,rfl⟩ ⟨p y,d,y,e,rfl⟩
  have o : p ⁻¹' {z} ⊆ p ⁻¹' A := Set.preimage_mono (Set.singleton_subset_iff.mpr l)
  obtain ⟨r,g,i⟩ := isPreconnected_closed_iff.mp (h.fibers z) _ _ u v
    (o.trans w) ⟨s,k,m⟩ ⟨t,j,n⟩
  exact ⟨r,o g,i⟩

theorem Projection.comp [CompactSpace X] [T2Space B] (h : Projection q) (k : Projection p) :
    Projection (q ∘ p) :=
  ⟨h.continuous.comp k.continuous,h.onto.comp k.onto,fun y => k.preimage (h.fibers y)⟩

/-- Collapse each specified boundary circle to a point, leaving every
other point alone. No smooth structure for the target is needed. -/
structure CapBase (r : D → Angle → B) (q : B → Y) : Prop where
  continuous : Continuous q
  onto : Function.Surjective q
  circles : ∀ i, Continuous (r i)
  fibers : ∀ x y, q x = q y ↔ x = y ∨
    ∃ i, x ∈ Set.range (r i) ∧ y ∈ Set.range (r i)
  disjoint : ∀ i j, i ≠ j → Disjoint (Set.range (r i)) (Set.range (r j))

variable {r : D → Angle → B}

theorem CapBase.point (h : CapBase r q) (i : D) (t : Angle) : q (r i t) = q (r i 0) :=
  (h.fibers _ _).mpr (.inr ⟨i,⟨t,rfl⟩,⟨0,rfl⟩⟩)

theorem CapBase.projection (h : CapBase r q) : Projection q := by
  refine ⟨h.continuous,h.onto,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := h.onto y
  by_cases e : ∃ i, x ∈ Set.range (r i)
  · obtain ⟨i,b⟩ := e
    have d : q ⁻¹' {q x} = Set.range (r i) := by
      ext z
      change q z = q x ↔ _
      rw [h.fibers]
      constructor
      · rintro (rfl|⟨j,l,k⟩)
        · exact b
        by_cases f : i = j
        · rwa [f]
        exact (Set.disjoint_left.mp (h.disjoint i j f) b k).elim
      exact fun m => .inr ⟨i,m,b⟩
    rw [d]
    exact (isConnected_range (h.circles i)).isPreconnected
  have d : q ⁻¹' {q x} = {x} := by
    ext z
    change q z = q x ↔ z = x
    rw [h.fibers]
    exact ⟨fun m => m.resolve_right (fun ⟨i,_,w⟩ => e ⟨i,w⟩),Or.inl⟩
  rw [d]
  exact isPreconnected_singleton

end Jones.Arborescent.Pillow.Geometry.Graph
