import ArborescentTopology.OutsideBalls

/-!
# Extension from the upper cap to the entire branched double
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph Patch
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] {K : Set RoundThree}
    {r : W → RoundThree} {τ : W → W}
    {E : Type} [TopologicalSpace E] {p : E → W} {f g : W → E} {A B : Set W}

namespace Layer.Caps

variable {L : Layer K} (C : Caps L) [CompactSpace W] [T2Space W]

theorem finish (h : BranchMap r τ K) (c : IsCoveringMap p)
    (s : SectionOn p f (C.side r false)) :
    ∃ g, Continuous g ∧ (∀ x, p (g x) = x) ∧ Set.EqOn g f (C.side r false) := by
  let D := C.side r false ∪ L.zone r
  have v : IsClosed D := (C.side_closed h false).union (L.zone_closed h)
  have e : C.side r false ∩ L.zone r = L.face r 0 := C.side_face r false
  obtain ⟨g,b,j⟩ := L.extend h c (s.restrict (show L.face r 0 ⊆ _ by rw [← e];exact Set.inter_subset_left))
  obtain ⟨k,d,l,_⟩ := s.combine b (C.side_closed h false) (L.zone_closed h) (e ▸ j.symm)
  obtain ⟨S⟩ := C.sheets h true
  have m {q : Ball → W} (o : ∀ x, r (q x) = C.cap true x) (x : Ball) :
      q x ∈ D ↔ ∃ y, x = pt 1 y := by
    constructor
    · intro a
      apply C.inside true x
      rw [← o]
      rcases a with ⟨y,w⟩|w
      · rw [← w]
        exact C.meet _ _ (w.trans (o x))
      exact w
    rintro ⟨y,rfl⟩
    exact .inr ⟨(_,y),(C.wall true y).symm.trans (o _).symm⟩
  obtain ⟨k',d',l'⟩ := section_extend_ball c S.l d v (m S.over_l)
  have t (x : Ball) : S.right x ∈ D ∪ Set.range S.left ↔ ∃ y, x = pt 1 y := by
    constructor
    · rintro (a|⟨y,w⟩)
      · exact (m S.over_u _).mp a
      obtain ⟨rfl,z⟩ := (S.seam _ _).mp w
      exact C.clear true z
    exact fun a => Or.inl ((m S.over_u _).mpr a)
  obtain ⟨u,n,y⟩ := section_extend_ball c S.u d' (v.union (isCompact_range S.l.continuous).isClosed) t
  have all : D ∪ Set.range S.left ∪ Set.range S.right = Set.univ := by
    rw [Set.union_assoc,← S.union]
    apply Set.eq_univ_of_forall
    intro w
    rcases C.fill (r w) with a|a|a
    · exact .inl (.inl a)
    · exact .inl (.inr a)
    exact .inr a
  change SectionOn p u (D ∪ Set.range S.left ∪ Set.range S.right) at n
  rw [all] at n
  refine ⟨u,continuousOn_univ.mp n.cont,fun x => n.over x (Set.mem_univ _),?_⟩
  intro w a
  exact (y (.inl (.inl a))).trans ((l' (.inl a)).trans (l a))

end Layer.Caps

end Jones.Arborescent.Pillow.Geometry.Comparison
