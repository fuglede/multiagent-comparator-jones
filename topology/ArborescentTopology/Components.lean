module

public import ArborescentTopology.Foundations
public import Mathlib.Data.Set.Card

/-!
# Counting the actual connected components of a smoothing

A finite partition by compact connected pieces in a Hausdorff space
calculates the cardinal of Mathlib's connected components in the subset.
-/

@[expose] public section

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Resolution

open Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def parts (A : Set X) := connectedComponentIn A '' A

def count (A : Set X) : ℕ := (parts A).ncard

structure Piece (A : Set X) : Prop where
  compact : IsCompact A
  connected : IsConnected A

inductive Partition : Set X → ℕ → Prop
  | empty : Partition ∅ 0
  | add {A B : Set X} {n : ℕ} : Partition A n → Piece B → Disjoint A B → Partition (A ∪ B) (n+1)

variable {A B : Set X} {n : ℕ}

theorem Piece.image (h : Piece A) {f : X → Y} (c : Continuous f) : Piece (f '' A) :=
  ⟨h.compact.image c, h.connected.image _ c.continuousOn⟩

theorem Piece.union (a : Piece A) (b : Piece B) (k : (A ∩ B).Nonempty) : Piece (A ∪ B) :=
  ⟨a.compact.union b.compact, a.connected.union k b.connected⟩

theorem Piece.single (a : Piece A) : Partition A 1 := by
  simpa only [Set.empty_union] using Partition.add .empty a disjoint_bot_left

theorem Partition.compact (h : Partition A n) : IsCompact A := by
  induction h with
  | empty => exact isCompact_empty
  | add _ k _ i => exact i.union k.compact

theorem Partition.image (h : Partition A n) {f : X → Y} (c : Continuous f)
    (j : Function.Injective f) : Partition (f '' A) n := by
  induction h with
  | empty => rw [Set.image_empty]; exact .empty
  | add _ k d i =>
    rw [Set.image_union]
    apply Partition.add i (k.image c)
    rw [Set.disjoint_left]
    rintro _ ⟨x, a, rfl⟩ ⟨y, b, e⟩
    exact Set.disjoint_left.mp d a (j e ▸ b)

theorem Partition.union (a : Partition A n) {m : ℕ} (b : Partition B m)
    (d : Disjoint A B) : Partition (A ∪ B) (n+m) := by
  induction b with
  | empty => simpa using a
  | add h k j i =>
    obtain ⟨l, r⟩ := Set.disjoint_union_right.mp d
    rw [← Set.union_assoc, ← Nat.add_assoc]
    exact .add (i l) k (Set.disjoint_union_left.mpr ⟨r, j⟩)

private theorem component_union (a : IsClosed A) (b : IsClosed B) (d : Disjoint A B)
    {x : X} (h : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  have t := mem_connectedComponentIn (show x ∈ A ∪ B from Or.inl h)
  refine Set.Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn t ?_)
    (connectedComponentIn_mono x Set.subset_union_left)
  intro y u
  rcases connectedComponentIn_subset _ _ u with k | k
  · exact k
  obtain ⟨z, _, l, r⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_connectedComponentIn (F := A ∪ B) (x := x)) A B a b
      (connectedComponentIn_subset _ _) ⟨x, t, h⟩ ⟨y, u, k⟩
  exact False.elim (Set.disjoint_left.mp d l r)

theorem parts_add [T2Space X] (a : IsCompact A) (b : Piece B) (d : Disjoint A B) :
    parts (A ∪ B) = insert B (parts A) := by
  have l (x) (h : x ∈ A) := component_union a.isClosed b.compact.isClosed d h
  have r (x) (h : x ∈ B) : connectedComponentIn (A ∪ B) x = B := by
    rw [Set.union_comm, component_union b.compact.isClosed a.isClosed d.symm h,
      b.connected.isPreconnected.connectedComponentIn h]
  ext C
  constructor
  · rintro ⟨x, h | h, rfl⟩
    · exact Or.inr ⟨x, h, (l x h).symm⟩
    exact Or.inl (r x h)
  rintro (rfl | ⟨x, h, rfl⟩)
  · obtain ⟨y, j⟩ := b.connected.nonempty
    exact ⟨y, Or.inr j, r y j⟩
  exact ⟨x, Or.inl h, l x h⟩

theorem Partition.components [T2Space X] (h : Partition A n) :
    (parts A).Finite ∧ count A = n := by
  unfold count
  induction h with
  | empty => simp [parts]
  | @add A B n u k d i =>
    have l : B ∉ parts A := by
      rintro ⟨x, a, e⟩
      exact Set.disjoint_left.mp d a (e ▸ mem_connectedComponentIn a)
    rw [parts_add u.compact k d, Set.ncard_insert_of_notMem l i.1, i.2]
    exact ⟨i.1.insert _, rfl⟩

end Jones.Arborescent.Pillow.Geometry.Resolution
