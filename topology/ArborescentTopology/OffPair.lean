import ArborescentTopology.OffDisk

/-!
# Transport on the complement of a pair glued by embeddings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

variable {l : Z → X} {r : Z → Y} {i : X → W} {j : Y → W} {K : Set W}
    {a : Cochain X G} {b : Cochain Y G} {p : W}

variable {A : Set X} {B : Set Y}

omit [TopologicalSpace Z] in
theorem sides_away (h : Joint l r i j) (p : ∀ z, l z ∈ A ↔ r z ∈ B) :
    i ⁻¹' (i '' A ∪ j '' B) = A ∧ j ⁻¹' (i '' A ∪ j '' B) = B := by
  constructor
  · ext x
    refine ⟨?_,fun u => .inl ⟨_,u,rfl⟩⟩
    rintro (⟨y,k,e⟩|⟨y,k,e⟩)
    · exact h.left.injective e ▸ k
    obtain ⟨z,rfl,rfl⟩ := (h.meet _ _).mp e.symm
    exact (p z).mpr k
  ext y
  refine ⟨?_,fun u => .inr ⟨_,u,rfl⟩⟩
  rintro (⟨x,k,e⟩|⟨x,k,e⟩)
  · obtain ⟨z,rfl,rfl⟩ := (h.meet _ _).mp e
    exact (p z).mp k
  exact h.right.injective e ▸ k

variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space Y] [T2Space W]

theorem sew_pair (h : Joint l r i j) (s : Spans i j)
    (d : Continuous l) (e : Continuous r) (u : Function.Injective r)
    (k : IsClosed A) (t : IsClosed B) (o : ∀ z, l z ∈ A ↔ r z ∈ B)
    (v : Away A a) (w : Away B b)
    (m : Match (r ⁻¹' B) (pull a l) (pull b r)) :
    ∃ c : Cochain W G, Away (i '' A ∪ j '' B) c ∧ Match A a (pull c i) ∧ Match B b (pull c j) := by
  obtain ⟨x,y⟩ := sides_away h o
  have g : IsClosed (i '' A ∪ j '' B) :=
    (h.left.continuous.isClosedMap _ k).union (h.right.continuous.isClosedMap _ t)
  have f := sew (a := a) (b := b) h s d e u g
  rw [Set.preimage_comp,x,y] at f
  exact f v w m

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
