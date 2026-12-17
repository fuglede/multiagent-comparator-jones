import ArborescentTopology.ProjectionExtension

/-!
# The capped base of every separated fibred region has genus zero
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X W B Y D : Type} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace B]
  [TopologicalSpace Y]
variable {p : X → W} {q : X → B} {E : D → Set W} {r : D → Angle → B}

/-- Each complementary piece is attached to one boundary torus of the
central piece. The projection maps that torus to a boundary circle. -/
structure Fibred (p : X → W) (E : D → Set W) (q : X → B) (r : D → Angle → B) : Prop where
  center : IsEmbedding p
  projection : Projection q
  closed : ∀ i, IsClosed (E i)
  connected : ∀ i, IsPreconnected (E i)
  apart : ∀ i j, i ≠ j → Disjoint (E i) (E j)
  covers : ∀ w, (∃ x, p x = w) ∨ ∃ i, w ∈ E i
  tori : ∀ i, ∃ t : Torus → X, IsEmbedding t ∧
    (∀ x, p x ∈ E i ↔ x ∈ Set.range t) ∧ ∀ z, q (t z) ∈ Set.range (r i)

theorem Fibred.collapsed (h : Fibred p E q r) {v : B → Y} (k : CapBase r v) :
    Region p E (v ∘ q) (fun i => v (r i 0)) := by
  refine ⟨h.center,h.closed,h.connected,h.apart,h.covers,?_,?_⟩
  · intro i
    obtain ⟨t,_,e,_⟩ := h.tori i
    exact ⟨t 0,(e _).mpr ⟨_,rfl⟩⟩
  intro i x a
  obtain ⟨t,_,e,d⟩ := h.tori i
  obtain ⟨z,rfl⟩ := (e _).mp a
  obtain ⟨s,u⟩ := d z
  rw [Function.comp_apply,← u,k.point]

variable [CompactSpace X] [T2Space B] [Finite D]

theorem Fibred.global [T2Space W] (h : Fibred p E q r) {v : B → Y} (k : CapBase r v) :
    ∃ g : W → Y, Projection g ∧ (∀ x, g (p x) = v (q x)) ∧
      ∀ i w, w ∈ E i → g w = v (r i 0) :=
  (h.collapsed k).extend (k.projection.comp h.projection)

theorem Fibred.spherical [T2Space Y] (h : Fibred p E q r)
    {v : B → Y} (k : CapBase r v) (b : Polygonal Y) (m : ClosedThree W) (w : W)
    (u : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    Nonempty (Y ≃ₜ Round) := by
  have := m.separated
  have := m.compact
  obtain ⟨_,g,_⟩ := h.global k
  exact closed_base g b m w u

end Jones.Arborescent.Pillow.Geometry.Graph
