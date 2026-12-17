import ArborescentTopology.TraceCounts

/-!
# Maximal subgroups with the fixed factor property persist under adjoining arbitrary free factors
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H α β : Type} [Group A] [Group B] [Group C] [Group G] [Group H]

def MaximalFactor {G : Type} [Group G] (P : Factor G) :=
  ∀ {H : Type} [Group H] {f : H →* G}, Function.Injective f → FixesFactor H →
    ∀ p : Inclusion P.incl f, Function.Surjective p.map

theorem Family.maximal (D : Family G α) (i : α) : MaximalFactor (D.part i) := by
  intro H _ f k h p
  have n : Nontrivial H := (p.injective (D.part i).inj).nontrivial
  obtain ⟨j,⟨q⟩⟩ := D.contains f k n h
  obtain rfl := (D.separate (p.trans q)).1
  intro y
  obtain ⟨x,e⟩ := D.exhaust (p.trans q) (q.map y)
  exact ⟨x,q.injective k e⟩

theorem MaximalFactor.move {P : Factor G} (m : MaximalFactor P) (e : G ≃* H) :
    MaximalFactor (P.map (f := e.toMonoidHom) e.injective) := by
  intro A _ f k h p
  let g := e.symm.toMonoidHom.comp f
  let q : Inclusion P.incl g := {
    map := p.map
    byElt := e.symm p.byElt
    eq := by
      intro a
      have t := congrArg e.symm.toMonoidHom (p.eq a)
      rw [conjugate_map] at t
      change MulAut.conj (e.symm p.byElt) (e.symm (e (P.incl a))) = _ at t
      rw [MulEquiv.symm_apply_apply] at t
      exact t }
  exact m (e.symm.injective.comp k) h q

theorem MaximalFactor.letter {P : Factor (F i)} (m : MaximalFactor P) :
    MaximalFactor (P.map (f := of (M := F)) (of_injective i)) := by
  intro A _ f k h p
  obtain ⟨j,c,t⟩ := h f k
  obtain ⟨q⟩ := Inclusion.exists_of_range (f := f) (of_injective j) c (by
    intro a
    obtain ⟨b,e⟩ := t a
    exact ⟨b,e.symm⟩)
  obtain ⟨x,n⟩ := exists_ne (1 : P.carrier)
  have w := (map_ne_one_iff _ P.inj).mpr n
  have l := Reduced.separate (F := F) (i := i) (j := j) (b := q.map (p.map x))
    (x := q.byElt * p.byElt) w ((p.trans q).eq x)
  subst j
  obtain ⟨a,u⟩ := isolated (b := q.map (p.map x)) (x := q.byElt * p.byElt) w ((p.trans q).eq x)
  let r : Inclusion P.incl q.map := {
    map := p.map
    byElt := a
    eq := by
      intro y
      apply of_injective (M := F) i
      rw [of_move,← u]
      exact (p.trans q).eq y }
  exact m (q.injective k) h r

theorem MaximalFactor.member {P : Factor G} (m : MaximalFactor P) (D : Family G α) :
    ∃ i, Nonempty (P.carrier ≃* (D.part i).carrier) := by
  obtain ⟨i,⟨p⟩⟩ := D.contains P.incl P.inj inferInstance P.fixed
  exact ⟨i,⟨MulEquiv.ofBijective p.map ⟨p.injective P.inj,m (D.part i).inj (D.part i).fixed p⟩⟩⟩

end Jones.Arborescent.Pillow.Geometry.Reduced
