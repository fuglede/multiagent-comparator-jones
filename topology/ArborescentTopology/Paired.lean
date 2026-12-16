import ArborescentTopology.Circuits

/-!
# Two disjoint arcs with prescribed endpoints and their gluings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Paired (S : Set X) (a b c d : X) :=
  ∃ A B, Segment A a b ∧ Segment B c d ∧ Disjoint A B ∧ A ∪ B = S

def OnlyTwo (S T : Set X) (u v : X) := ∀ x ∈ S, x ∈ T → x = u ∨ x = v

namespace Paired

variable {S T : Set X} {a b c d u v : X}

theorem image (h : Paired S a b c d) {f : X → Y} (k : Continuous f) (j : Function.Injective f) :
    Paired (f '' S) (f a) (f b) (f c) (f d) := by
  obtain ⟨A, B, l, r, e, rfl⟩ := h
  exact ⟨_, _, l.image k j, r.image k j, Resolution.mapped_disjoint j e, (Set.image_union ..).symm⟩

theorem swap (h : Paired S a b c d) : Paired S c d a b := by
  obtain ⟨A, B, l, r, e, rfl⟩ := h
  exact ⟨_, _, r, l, e.symm, Set.union_comm ..⟩

theorem first (h : Paired S a b c d) : Paired S b a c d := by
  obtain ⟨A, B, l, r, e, rfl⟩ := h
  exact ⟨_, _, l.reverse, r, e, rfl⟩

theorem last (h : Paired S a b c d) : Paired S a b d c := h.swap.first.swap

theorem reverse (h : Paired S a b c d) : Paired S b a d c := h.first.last

theorem through (l : Paired S a u b v) (r : Paired T u c v d) (m : OnlyTwo S T u v) :
    Paired (S ∪ T) a c b d := by
  obtain ⟨A, B, p, q, i, rfl⟩ := l
  obtain ⟨C, D, s, t, j, rfl⟩ := r
  have x : ∀ z ∈ A, z ∈ C ∪ D → z = u := by
    intro z f g
    exact (m z (Or.inl f) g).resolve_right fun e =>
      Set.disjoint_left.mp i (e ▸ f) q.endpoints.2
  have y : ∀ z ∈ B, z ∈ C ∪ D → z = v := by
    intro z f g
    exact (m z (Or.inr f) g).resolve_left fun e =>
      Set.disjoint_left.mp i p.endpoints.2 (e ▸ f)
  refine ⟨_, _, p.append s (fun z f g => x z f (Or.inl g)),
    q.append t (fun z f g => y z f (Or.inr g)), ?_, by ac_rfl⟩
  apply Set.disjoint_union_left.mpr
  refine ⟨Set.disjoint_union_right.mpr ⟨i, ?_⟩, Set.disjoint_union_right.mpr ⟨?_, j⟩⟩
  · rw [Set.disjoint_left]
    intro z f g
    exact Set.disjoint_left.mp j s.endpoints.1 (x z f (Or.inr g) ▸ g)
  · rw [Set.disjoint_left]
    intro z f g
    exact Set.disjoint_left.mp j (y z g (Or.inl f) ▸ f) t.endpoints.1

theorem capped (l : Paired S a u b v) (r : Paired T u v c d) (m : OnlyTwo S T u v) :
    Paired (S ∪ T) a b c d := by
  obtain ⟨A, B, p, q, i, rfl⟩ := l
  obtain ⟨C, D, s, t, j, rfl⟩ := r
  have x : MeetOnly A C u := by
    intro z f g
    exact (m z (Or.inl f) (Or.inl g)).resolve_right fun e =>
      Set.disjoint_left.mp i (e ▸ f) q.endpoints.2
  have y : MeetOnly (A ∪ C) B v := by
    rintro z (f | f) g
    · exact (Set.disjoint_left.mp i f g).elim
    · exact (m z (Or.inr g) (Or.inl f)).resolve_left fun e =>
        Set.disjoint_left.mp i p.endpoints.2 (e ▸ g)
  refine ⟨_, _, (p.append s x).append q.reverse y, t, ?_, by ac_rfl⟩
  rw [Set.disjoint_left]
  rintro z ((f | f) | f) g
  · rcases m z (Or.inl f) (Or.inr g) with rfl | rfl
    · exact Set.disjoint_left.mp j s.endpoints.1 g
    · exact Set.disjoint_left.mp j s.endpoints.2 g
  · exact Set.disjoint_left.mp j f g
  · rcases m z (Or.inr f) (Or.inr g) with rfl | rfl
    · exact Set.disjoint_left.mp j s.endpoints.1 g
    · exact Set.disjoint_left.mp j s.endpoints.2 g

theorem circle [T2Space X] (l : Paired S a b c d) (r : Paired T b c d a)
    (m : ∀ x ∈ S, x ∈ T → x = a ∨ x = b ∨ x = c ∨ x = d) : IsCircle (S ∪ T) := by
  obtain ⟨A, B, p, q, i, rfl⟩ := l
  obtain ⟨C, D, s, t, j, rfl⟩ := r
  have x : ∀ z ∈ A, z ∈ C ∪ D → z = a ∨ z = b := by
    intro z f g
    rcases m z (Or.inl f) g with e | e | rfl | rfl
    · exact Or.inl e
    · exact Or.inr e
    · exact (Set.disjoint_left.mp i f q.endpoints.1).elim
    · exact (Set.disjoint_left.mp i f q.endpoints.2).elim
  have y : ∀ z ∈ B, z ∈ C ∪ D → z = c ∨ z = d := by
    intro z f g
    rcases m z (Or.inr f) g with rfl | rfl | e
    · exact (Set.disjoint_left.mp i p.endpoints.1 f).elim
    · exact (Set.disjoint_left.mp i p.endpoints.2 f).elim
    · exact e
  have ac : MeetOnly A C b := fun z f g =>
    (x z f (Or.inl g)).resolve_left fun e => Set.disjoint_left.mp j (e ▸ g) t.endpoints.2
  have bd : MeetOnly B D d := fun z f g =>
    (y z f (Or.inr g)).resolve_left fun e => Set.disjoint_left.mp j s.endpoints.2 (e ▸ g)
  rw [show A ∪ B ∪ (C ∪ D) = (A ∪ C) ∪ (B ∪ D) by ac_rfl]
  apply (p.append s ac).circuit (q.append t bd).reverse
  rintro z (f | f) (g | g)
  · exact (Set.disjoint_left.mp i f g).elim
  · exact Or.inl ((x z f (Or.inr g)).resolve_right fun e =>
      Set.disjoint_left.mp j s.endpoints.1 (e ▸ g))
  · exact Or.inr ((y z g (Or.inl f)).resolve_right fun e =>
      Set.disjoint_left.mp j (e ▸ f) t.endpoints.1)
  · exact (Set.disjoint_left.mp j f g).elim

end Paired

end Jones.Arborescent.Pillow.Geometry.Diagram
