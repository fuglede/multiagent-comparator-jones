import ArborescentTopology.GroupCounts

/-!
# Counting the maximal factors of the spherical groups
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Reduced

open Monoid CoprodI

variable {F : Bool → Type} [∀ i, Group (F i)] {i j k l : Bool}
    {x y z : CoprodI F}

variable {A B C G H α β : Type} [Group A] [Group B] [Group C] [Group G] [Group H]

open Holonomy

open Five

variable {m n i j l k : ℤ}

theorem GroupCounts.empty (h : Subsingleton G) : GroupCounts G 0 0 := by
  let D := Family.empty h
  have : IsEmpty (FiveIndex D) := ⟨fun i => Empty.elim i.val⟩
  have k := D.counts
  simpa [Nat.card_eq_zero.mpr (.inl this)] using k

theorem GroupCounts.single (e : G ≃* Group5) : GroupCounts G 1 1 := by
  have a : Finite G := Finite.of_injective _ e.injective
  have n : Nontrivial G := by
    refine not_subsingleton_iff_nontrivial.mp fun v => ?_
    have m : Nat.card G = 1 := Nat.card_unique
    rw [Nat.card_congr e.toEquiv,Five.order] at m
    contradiction
  let D := Family.single n (finite_fixed _)
  have : Nonempty (FiveIndex D) := ⟨⟨(),⟨e⟩⟩⟩
  simpa [Nat.card_unique] using D.counts

theorem count_products (s : FiveProduct G n) : GroupCounts G n n := by
  induction s with
  | empty h => exact .empty h
  | single e => exact .single e
  | join J _ _ a b => exact .add J a b
  | iso e _ h => exact h.move e.symm

theorem count_join (a : GroupCounts G n m) (J : FreeJoin A B G) (s : FiveProduct A i) :
    GroupCounts B (n-i) (m-i) ∧ i ≤ m := by
  obtain ⟨_,_,_,_,b,c,p,q⟩ := a.split J
  obtain ⟨f,g⟩ := b.unique (count_products s)
  have := c.bounds
  exact ⟨by convert c using 1 <;> omega,by omega⟩

theorem nonzero_fixed (a : GroupCounts G n m) (f : FixesFactor G) (t : Nontrivial G) :
    n = 1 := by
  have b := (Family.single t f).counts
  simpa using (a.unique b).1

end Jones.Arborescent.Pillow.Geometry.Reduced
