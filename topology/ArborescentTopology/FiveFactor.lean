import ArborescentTopology.MaximalFactor

/-!
# Recognizing an SL(2,5) factor through any sequence of free products
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H α β : Type} [Group A] [Group B] [Group C] [Group G] [Group H]

open Holonomy Five

theorem finite_fixed (G : Type) [Group G] [Finite G] : FixesFactor G := by
  intro F inst f j
  have t (x : G) : IsOfFinOrder (f x) := (finite_conj f j x).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card G,Nat.card_pos,pow_card_eq_one'⟩)
  rcases subsingleton_or_nontrivial G with u|u
  · exact ⟨false,1,fun x => by rw [u.elim x 1,map_one];exact one_in _ _⟩
  obtain ⟨x,n⟩ := exists_ne (1 : G)
  obtain ⟨i,c,h⟩ := finite_in (t x)
  refine ⟨i,c,fun y => ?_⟩
  obtain ⟨k,d,p,q⟩ := finite_pair (t x) (t y) (by rw [← map_mul];exact t _)
  exact common_image ((map_ne_one_iff _ j).mpr n) h p q

def HasFive (G : Type) [Group G] :=
  ∃ P : Factor G, MaximalFactor P ∧ Nonempty (P.carrier ≃* Group5)

theorem HasFive.of_iso (e : G ≃* Group5) : HasFive G := by
  have a : Finite G := Finite.of_injective _ e.injective
  have n : Nontrivial G := by
    apply not_subsingleton_iff_nontrivial.mp
    intro k
    have := e.surjective.subsingleton
    have d : Nat.card Group5 = 1 := Nat.card_unique
    rw [Five.order] at d
    contradiction
  let D := Family.single n (finite_fixed G)
  exact ⟨_,D.maximal (),⟨e⟩⟩

theorem HasFive.move (h : HasFive G) (e : G ≃* H) : HasFive H := by
  obtain ⟨p,m,k⟩ := h
  exact ⟨_,m.move e,k⟩

theorem HasFive.adjoin (J : FreeJoin A B G) (p : HasFive A ∨ HasFive B) : HasFive G := by
  obtain ⟨e⟩ := J.equivalence
  apply HasFive.move _ e.symm
  rcases p with ⟨P,m,k⟩|⟨P,m,k⟩
  · exact ⟨_,MaximalFactor.letter (F := pairGroup A B) (i := false) (P := P) m,k⟩
  exact ⟨_,MaximalFactor.letter (F := pairGroup A B) (i := true) (P := P) m,k⟩

theorem HasFive.listed (D : Family G α) : HasFive G ↔
    ∃ i, Nonempty ((D.part i).carrier ≃* Group5) := by
  constructor
  · rintro ⟨P,m,⟨e⟩⟩
    obtain ⟨i,⟨u⟩⟩ := m.member D
    exact ⟨i,⟨u.symm.trans e⟩⟩
  rintro ⟨i,k⟩
  exact ⟨_,D.maximal i,k⟩

end Jones.Arborescent.Pillow.Geometry.Reduced
