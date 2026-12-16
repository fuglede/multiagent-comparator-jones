import ArborescentTopology.Knot

/-!
# An internal cycle stays separated through every subsequent operation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

open Resolution (Inside mapped_disjoint)

attribute [local irreducible] Ball.pt embed

theorem Segment.compact {X : Type} [TopologicalSpace X] {A : Set X} {a b} (h : Segment A a b) :
    IsCompact A := by
  obtain ⟨p, _, rfl⟩ := h
  exact isCompact_range p.continuous

theorem Wired.compact {A p} (h : Wired A p) : IsCompact A := by
  cases p <;> unfold Wired WiredAt at h
  · obtain ⟨_,_,a,b,_,rfl⟩ := h; exact a.compact.union b.compact
  · obtain ⟨_,_,a,b,_,rfl⟩ := h; exact a.compact.union b.compact
  · obtain ⟨_,_,a,b,_,rfl⟩ := h; exact a.compact.union b.compact
  · exact h.elim

def Detached (A : Set Ball) :=
  ∃ B C, IsCompact B ∧ IsCompact C ∧ C.Nonempty ∧ Disjoint B C ∧ Inside C ∧ B ∪ C = A

namespace Detached

variable {A B C : Set Ball}

theorem compact (h : Detached A) : IsCompact A := by
  obtain ⟨_,_,x,y,_,_,_,rfl⟩ := h
  exact x.union y

theorem cone (h : Detached A) (f : Boundary ≃ₜ Boundary) : Detached (coneMap f '' A) := by
  obtain ⟨_,_,x,y,w,d,k,rfl⟩ := h
  exact ⟨_,_,x.image (coneMap f).continuous, y.image (coneMap f).continuous, w.image _,
    mapped_disjoint (coneMap f).injective d, k.cone_image _, (Set.image_union ..).symm⟩

theorem marked (h : Detached A) (g : M) (l : V) (k : g.det = 1) : Detached (action g l A) := by
  obtain ⟨H, _, r⟩ := marking_path ⟨g, l⟩ k
  have b : ⇑(H.atTime 1) = onSphere ⟨g, l⟩ := funext r
  rw [action, ← b, applyMap_homeo]
  exact h.cone _

theorem left (a : Detached A) (b : IsCompact B) : Detached (join A B) := by
  obtain ⟨U, V, x, y, w, d, k, rfl⟩ := a
  refine ⟨join U B, embed false '' V,
    (x.image (embed_embedding false).continuous).union (b.image (embed_embedding true).continuous),
    y.image (embed_embedding false).continuous, w.image _, ?_, k.embed_image false, ?_⟩
  · apply Set.disjoint_union_left.mpr
    refine ⟨mapped_disjoint (embed_embedding false).injective d, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨s,_,rfl⟩ ⟨t,c,e⟩
    obtain ⟨_,rfl,_⟩ := (embed_meet t s).mp e
    exact k _ c
  · simp only [join, Set.image_union]
    ac_rfl

theorem right (a : IsCompact A) (b : Detached B) : Detached (join A B) := by
  have t := ((b.cone reflect).left (a.image mirror.continuous)).cone reflect
  have k (S) : mirror '' (mirror '' S) = S := by
    rw [Set.image_image]
    simp [Resolution.mirror_twice]
  rw [Resolution.mirror_join, k, k] at t
  exact t

end Detached

theorem vertical_detached (d e : Diagram) (a : Wired d.realize .v) (b : Wired e.realize .v) :
    Detached (join d.realize e.realize) := by
  have l := WiredAt.image a (embed_embedding false).continuous (embed_embedding false).injective
  have r := WiredAt.image b (embed_embedding true).continuous (embed_embedding true).injective
  rw [left_ports] at l
  rw [right_ports] at r
  obtain ⟨A,B,x,y,i,g⟩ := l
  obtain ⟨C,D,z,w,j,t⟩ := r
  have m := sum_intersection d e
  rw [← g, ← t] at m
  have u : Disjoint (A ∪ D) (B ∪ C) := by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨i, ?_⟩, ⟨?_, j.symm⟩⟩
    · rw [Set.disjoint_left]
      intro q f h
      rcases m q (Or.inl f) (Or.inl h) with rfl | rfl
      · exact Set.disjoint_left.mp i f y.endpoints.1
      · exact Set.disjoint_left.mp i f y.endpoints.2
    · rw [Set.disjoint_left]
      intro q f h
      rcases m q (Or.inr h) (Or.inr f) with rfl | rfl
      · exact Set.disjoint_left.mp j z.endpoints.1 f
      · exact Set.disjoint_left.mp j z.endpoints.2 f
  have eq : A ∪ D ∪ (B ∪ C) = join d.realize e.realize := by
    rw [join, ← g, ← t]
    ac_rfl
  refine ⟨_, _, x.compact.union w.compact, y.compact.union z.compact,
    ⟨_,Or.inl y.endpoints.1⟩, u, ?_, eq⟩
  intro p h
  have k : pt 1 p ∈ (d.sum e).realize := by
    rw [realize, ← eq]
    exact Or.inr h
  obtain ⟨⟨s,v⟩,rfl⟩ := (boundary_endpoints _ _).mp k
  apply Set.disjoint_left.mp u _ h
  cases s <;> cases v
  · exact Or.inl x.endpoints.1
  · exact Or.inl x.endpoints.2
  · exact Or.inr w.endpoints.1
  · exact Or.inr w.endpoints.2

theorem detached (d : Diagram) (h : d.wires = .ring) : Detached d.realize := by
  induction d with
  | horizontal | vertical | tile => cases h
  | turn d i =>
    have e : d.wires = .ring := by rw [wires] at h; cases m : d.wires <;> rw [m] at h <;> trivial
    exact (i e).marked _ _ (by decide)
  | translate k d i => exact (i h).marked _ _ (by decide)
  | sum d e i j =>
    by_cases p : d.wires = .ring
    · have c : IsCompact e.realize := by
        by_cases q : e.wires = .ring
        · exact (j q).compact
        · exact (wired _ q).compact
      exact (i p).left c
    by_cases q : e.wires = .ring
    · exact Detached.right (wired _ p).compact (j q)
    have a := wired d p
    have b := wired e q
    rw [wires] at h
    revert a b
    generalize d.wires = s, e.wires = t at *
    cases s <;> cases t <;> first | exact vertical_detached d e | contradiction

end Jones.Arborescent.Pillow.Geometry.Diagram
