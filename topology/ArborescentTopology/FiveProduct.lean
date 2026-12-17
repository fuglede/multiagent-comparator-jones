import ArborescentTopology.Uncap

/-!
# Free products of copies of SL(2,5) and uniqueness of their factor count
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Reduced Five

/-- A free product of n copies of SL(2,5), allowing arbitrary
parenthesizations, the empty product and group isomorphisms. -/
inductive FiveProduct : (G : Type) → [Group G] → ℤ → Prop
  | empty {G : Type} [Group G] (h : Subsingleton G) : FiveProduct G 0
  | single {G : Type} [Group G] (e : G ≃* Group5) : FiveProduct G 1
  | join {A B G : Type} [Group A] [Group B] [Group G] {m n : ℤ}
      (j : FreeJoin A B G) (l : FiveProduct A m) (r : FiveProduct B n) : FiveProduct G (m+n)
  | iso {G H : Type} [Group G] [Group H] {n : ℤ}
      (e : G ≃* H) (h : FiveProduct H n) : FiveProduct G n

variable {G H : Type} [Group G] [Group H] {n m : ℤ}

theorem perfect_map (h : Subsingleton (Group.Abelianization G)) {A : Type}
    [CommGroup A] (f : G →* A) (a : G) : f a = 1 := by
  rw [← Group.Abelianization.lift_apply_of f a,h.elim (Group.Abelianization.of a) 1,map_one]

theorem perfect_of_maps (k : ∀ {A : Type} [CommGroup A] (f : G →* A) (a : G), f a = 1) :
    Subsingleton (Group.Abelianization G) := by
  have t (u : Group.Abelianization G) : u = 1 := by
    obtain ⟨a,rfl⟩ := Group.Abelianization.surjective_of _ u
    exact k _ a
  exact ⟨fun a b => (t a).trans (t b).symm⟩

namespace FiveProduct

theorem perfect (v : FiveProduct G n) : Subsingleton (Group.Abelianization G) := by
  induction v with
  | empty h => exact (Group.Abelianization.surjective_of _).subsingleton
  | single e => exact five_perfect e
  | iso e _ ih =>
    apply perfect_of_maps
    intro A _ f a
    simpa using perfect_map ih (f.comp e.symm.toMonoidHom) (e a)
  | join j _ _ l r =>
    apply perfect_of_maps
    intro A _ f a
    apply (MonoidHom.mem_ker.mp (j.generate f.ker ?_ ?_ a))
    · rintro _ ⟨x,rfl⟩
      exact MonoidHom.mem_ker.mpr (perfect_map l (f.comp j.left) x)
    rintro _ ⟨x,rfl⟩
    exact MonoidHom.mem_ker.mpr (perfect_map r (f.comp j.right) x)

theorem restrictions (v : FiveProduct G n) : Restrictions G := by
  induction v with
  | empty h => exact finite_restrictions _
  | single e => exact (finite_restrictions _).sub e.toMonoidHom e.injective
  | iso e _ ih => exact ih.sub e.toMonoidHom e.injective
  | join j _ _ l r => exact j.restrictions.mpr ⟨l,r⟩

theorem count (v : FiveProduct G n) :
    0 ≤ n ∧ Nat.card (G →* Group5) = multiplicity ^ n.toNat := by
  induction v with
  | @empty G _ h =>
    have : Subsingleton (G →* Group5) :=
      ⟨fun f g => MonoidHom.ext fun x => by rw [h.elim x 1,map_one,map_one]⟩
    exact ⟨le_rfl,by rw [Nat.card_unique];simp⟩
  | single e => exact ⟨by decide,by rw [hom_count e,Int.toNat_one,pow_one];rfl⟩
  | iso e _ ih => exact ⟨ih.1,(hom_count e).trans ih.2⟩
  | join j _ _ l r =>
    exact ⟨add_nonneg l.1 r.1,by rw [j.count,l.2,r.2,Int.toNat_add l.1 r.1,pow_add]⟩

theorem unique (v : FiveProduct G n) (w : FiveProduct G m) : n = m := by
  have a : n.toNat = m.toNat := Nat.pow_right_injective multiple (v.count.2.symm.trans w.count.2)
  have := v.count.1
  have := w.count.1
  omega

end FiveProduct

end Jones.Arborescent.Pillow.Geometry.Holonomy
