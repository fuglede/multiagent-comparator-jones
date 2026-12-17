import ArborescentTopology.SplitFamily

/-!
# Intrinsic counts and their additivity across arbitrary free product decompositions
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

abbrev FiveIndex (D : Family G α) :=
  {a : α // Nonempty ((D.part a).carrier ≃* Group5)}

def GroupCounts (G : Type) [Group G] (n m : ℤ) :=
  ∃ (α : Type) (_ : Finite α) (D : Family G α),
    n = Nat.card α ∧ m = Nat.card (FiveIndex D)

theorem Family.counts (D : Family G α) [Finite α] :
    GroupCounts G (Nat.card α) (Nat.card (FiveIndex D)) := ⟨α,inferInstance,D,rfl,rfl⟩

theorem GroupCounts.bounds (a : GroupCounts G n m) : 0 ≤ m ∧ m ≤ n := by
  obtain ⟨α,_,D,rfl,rfl⟩ := a
  exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)⟩

theorem GroupCounts.equiv (a : GroupCounts G n m) (b : GroupCounts H i j)
    (e : G ≃* H) : n = i ∧ m = j := by
  obtain ⟨α,_,D,rfl,rfl⟩ := a
  obtain ⟨β,_,E,rfl,rfl⟩ := b
  obtain ⟨u,k⟩ := D.invariant E e
  have v (x) : Nonempty ((D.part x).carrier ≃* Group5) ↔
      Nonempty ((E.part (u x)).carrier ≃* Group5) :=
    ⟨fun ⟨f⟩ => ⟨(k x).some.symm.trans f⟩,fun ⟨f⟩ => ⟨(k x).some.trans f⟩⟩
  exact ⟨congrArg Int.ofNat (Nat.card_congr u),
    congrArg Int.ofNat (Nat.card_congr (Equiv.subtypeEquiv u v))⟩

theorem GroupCounts.unique (a : GroupCounts G n m) (b : GroupCounts G i j) :
    n = i ∧ m = j := a.equiv b (.refl _)

theorem GroupCounts.move (a : GroupCounts G n m) (e : G ≃* H) : GroupCounts H n m := by
  obtain ⟨_,_,D,rfl,rfl⟩ := a
  exact (D.move e).counts

theorem GroupCounts.detect (a : GroupCounts G n m) : HasFive G ↔ 0 < m := by
  obtain ⟨α,_,D,rfl,rfl⟩ := a
  rw [HasFive.listed D,Int.natCast_pos,Nat.card_pos_iff]
  exact ⟨fun ⟨i,x⟩ => ⟨⟨⟨i,x⟩⟩,inferInstance⟩,fun ⟨⟨x⟩,_⟩ => ⟨_,x.prop⟩⟩

theorem GroupCounts.add (J : FreeJoin A B G) (a : GroupCounts A n m) (b : GroupCounts B i j) :
    GroupCounts G (n+i) (m+j) := by
  obtain ⟨α,_,D,rfl,rfl⟩ := a
  obtain ⟨β,_,E,rfl,rfl⟩ := b
  let f : FiveIndex (D.join E J) ≃ FiveIndex D ⊕ FiveIndex E := {
    toFun := by
      rintro ⟨(i|j),h⟩
      · exact .inl ⟨i,h⟩
      exact .inr ⟨j,h⟩
    invFun := Sum.elim (fun i => ⟨.inl i.val,i.prop⟩) (fun j => ⟨.inr j.val,j.prop⟩)
    left_inv := by rintro ⟨(i|j),h⟩ <;> rfl
    right_inv := by rintro (⟨i,h⟩|⟨j,h⟩) <;> rfl }
  exact ⟨_,inferInstance,D.join E J,by rw [Nat.card_sum,Int.natCast_add],
    by rw [Nat.card_congr f,Nat.card_sum,Int.natCast_add]⟩

theorem GroupCounts.split (a : GroupCounts G n m) (J : FreeJoin A B G) :
    ∃ i j k l, GroupCounts A i j ∧ GroupCounts B k l ∧ n = i+k ∧ m = j+l := by
  obtain ⟨α,_,D,_⟩ := id a
  let E := D.move J.equivalence.some
  have p := (E.side false).counts
  have q := (E.side true).counts
  exact ⟨_,_,_,_,p,q,a.unique (GroupCounts.add J p q)⟩

end Jones.Arborescent.Pillow.Geometry.Reduced
