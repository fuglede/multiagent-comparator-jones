import ArborescentTopology.Detached

/-!
# Topology detects the wiring test for a single cycle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

open Three

variable {X : Type} [TopologicalSpace X] {S T : Set X}

theorem IsCircle.connected (h : IsCircle S) : IsConnected S := by
  obtain ⟨f, j, rfl⟩ := h.embedding
  exact isConnected_range j.continuous

theorem IsCircle.motion (h : IsCircle S) (m : Ambient S T) : IsCircle T := by
  obtain ⟨H, _, rfl⟩ := m
  exact h.image _

theorem disconnected [T2Space X] (a : IsCompact S) (b : IsCompact T)
    (u : S.Nonempty) (v : T.Nonempty) (d : Disjoint S T) : ¬ IsConnected (S ∪ T) := by
  intro h
  obtain ⟨x, i⟩ := u
  obtain ⟨y, j⟩ := v
  obtain ⟨_, _, m, n⟩ := isPreconnected_closed_iff.mp h.isPreconnected S T a.isClosed b.isClosed
    Set.Subset.rfl ⟨x, Or.inl i, i⟩ ⟨y, Or.inr j, j⟩
  exact Set.disjoint_left.mp d m n

theorem Paired.separated [T2Space X] {a b c d : X}
    (p : Paired S a b c d) (q : Paired T a b c d)
    (m : ∀ x ∈ S, x ∈ T → x = a ∨ x = b ∨ x = c ∨ x = d) : ¬ IsConnected (S ∪ T) := by
  obtain ⟨A, B, l, r, i, rfl⟩ := p
  obtain ⟨C, D, s, t, j, rfl⟩ := q
  rw [show A ∪ B ∪ (C ∪ D) = (A ∪ C) ∪ (B ∪ D) by ac_rfl]
  refine disconnected (l.compact.union s.compact) (r.compact.union t.compact)
    ⟨a, Or.inl l.endpoints.1⟩ ⟨c, Or.inl r.endpoints.1⟩ ?_
  rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
  refine ⟨⟨i, ?_⟩, ⟨?_, j⟩⟩
  · rw [Set.disjoint_left]
    intro x h k
    rcases m x (Or.inl h) (Or.inr k) with rfl | rfl | rfl | rfl
    · exact Set.disjoint_left.mp j s.endpoints.1 k
    · exact Set.disjoint_left.mp j s.endpoints.2 k
    · exact Set.disjoint_left.mp i h r.endpoints.1
    · exact Set.disjoint_left.mp i h r.endpoints.2
  · rw [Set.disjoint_left]
    intro x h k
    rcases m x (Or.inr k) (Or.inl h) with rfl | rfl | rfl | rfl
    · exact Set.disjoint_left.mp i l.endpoints.1 k
    · exact Set.disjoint_left.mp i l.endpoints.2 k
    · exact Set.disjoint_left.mp j h t.endpoints.1
    · exact Set.disjoint_left.mp j h t.endpoints.2

theorem WiredAt.separated [T2Space X] {p : Wiring} {f : Port → X}
    (l : WiredAt S p f) (r : WiredAt T p f) (j : ∀ x ∈ S, x ∈ T → x ∈ Set.range f) :
    ¬ IsConnected (S ∪ T) := by
  cases p <;> unfold WiredAt at l r
  all_goals first | exact l.elim | apply l.separated r
  all_goals
    intro x a b
    obtain ⟨⟨(_|_),(_|_)⟩,rfl⟩ := j x a b <;> simp

theorem compact_realization (d : Diagram) : IsCompact d.realize := by
  by_cases a : d.wires = .ring
  · exact (d.detached a).compact
  · exact (d.wired a).compact

attribute [local irreducible] Ball.pt hem

theorem detached_closure (d e : Diagram) (a : Detached d.realize) :
    ¬ IsConnected (numerator d.realize e.realize) := by
  obtain ⟨A,B,x,y,w,j,k,t⟩ := a
  have v : pt 1 (mark (false,false)) ∈ d.realize :=
    (d.boundary_endpoints _).mpr ⟨_, rfl⟩
  rw [← t] at v ⊢
  have u := v.resolve_right (k _)
  rw [show numerator (A ∪ B) e.realize = numerator A e.realize ∪ hem false '' B by
    simp only [numerator, link, Set.image_union]; ac_rfl]
  have z := (e.compact_realization.image mirror.continuous).image (hem_continuous true)
  refine disconnected ((x.image (hem_continuous false)).union z)
    (y.image (hem_continuous false)) ⟨_,Or.inl ⟨_,u,rfl⟩⟩ (w.image _) ?_
  apply Set.disjoint_union_left.mpr
  refine ⟨Resolution.mapped_disjoint (hem_embedding false).injective j, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_,_,rfl⟩ ⟨_,h,m⟩
  obtain ⟨_,u | ⟨p,rfl⟩⟩ := hem_eq.mp m
  · cases u
  · exact k p h

theorem single_of_connected (d e : Diagram) (a : IsConnected (d.close e)) :
    SingleCycle d e := by
  have c := a.image _ Three.round.symm.continuous.continuousOn
  rw [close, Set.image_image] at c
  simp only [Homeomorph.symm_apply_apply, Set.image_id'] at c
  have l : d.wires ≠ .ring := fun h => d.detached_closure e (d.detached h) c
  have r : e.wires ≠ .ring := by
    obtain ⟨H, _, t⟩ := numerator_swap d.realize e.realize
    intro h
    apply e.detached_closure d (e.detached h)
    rw [← t]
    exact c.image _ (H.atTime 1).continuous.continuousOn
  refine ⟨l,r,?_⟩
  intro m
  have i := WiredAt.image (d.wired l) (hem_continuous false) (hem_embedding false).injective
  have j := WiredAt.image (e.wired r).mirror (hem_continuous true) (hem_embedding true).injective
  have u : hem true ∘ corner = hem false ∘ corner :=
    funext fun _ => hem_eq.mpr ⟨rfl, Or.inr ⟨_,rfl⟩⟩
  rw [u, ← m] at j
  refine i.separated j ?_ c
  rintro _ ⟨x,b,rfl⟩ ⟨y,_,g⟩
  obtain ⟨_, v | ⟨p,rfl⟩⟩ := hem_eq.mp g.symm
  · cases v
  obtain ⟨z,rfl⟩ := (d.boundary_endpoints p).mp b
  exact ⟨z,rfl⟩

theorem circle_iff (d e : Diagram) : IsCircle (d.close e) ↔ SingleCycle d e :=
  ⟨fun a => single_of_connected _ _ a.connected, single_circle _ _⟩

theorem connected_iff (d e : Diagram) : IsConnected (d.close e) ↔ SingleCycle d e :=
  ⟨single_of_connected _ _, fun h => (single_circle _ _ h).connected⟩

end Jones.Arborescent.Pillow.Geometry.Diagram
