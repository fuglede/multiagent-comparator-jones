import ArborescentTopology.Smooth

/-!
# Counting components after identifying the closing spheres
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Resolution

open Topology unitInterval Ball SumBall

open Three

attribute [local irreducible] Ball.pt slice hem

private theorem shared {A B : Set Ball} {p} (a : pt 1 p ∈ A) (b : pt 1 p ∈ B) :
    (hem false '' A ∩ hem true '' B).Nonempty :=
  ⟨_, ⟨_, a, rfl⟩, ⟨_, b, hem_eq.mpr ⟨rfl, Or.inr ⟨p, rfl⟩⟩⟩⟩

theorem mixed : Piece (link (basic false) (basic true)) := by
  change Piece (link flat (slope ⟨0, 1⟩))
  rw [link, horizontal_strands, vertical_caps, Set.image_union, Set.image_union]
  let L (b) := hem false '' strand b
  let R (i) := hem true '' physical i
  have meet (i b) : (L b ∩ R i).Nonempty := shared (strand_end i b) (physical_end i b)
  have pair (b) : Piece (L b ∪ R b) :=
    ((strand_piece b).image (hem_continuous false)).union
      ((physical_piece b).image (hem_continuous true)) (meet b b)
  have e : L false ∪ L true ∪ (R false ∪ R true) = L false ∪ R false ∪ (L true ∪ R true) := by
    ac_rfl
  change Piece (L false ∪ L true ∪ (R false ∪ R true))
  rw [e]
  obtain ⟨x, a, b⟩ := meet true false
  exact (pair false).union (pair true) ⟨x, Or.inl a, Or.inr b⟩

theorem doubled : Partition (link (basic true) (basic true)) 2 := by
  have both (i) : Piece (link (physical i) (physical i)) :=
    ((physical_piece i).image (hem_continuous false)).union
      ((physical_piece i).image (hem_continuous true))
      (shared (physical_end i false) (physical_end i false))
  have apart (i j) : Disjoint (hem i '' physical false) (hem j '' physical true) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, a, rfl⟩ ⟨y, b, e⟩
    exact Set.disjoint_left.mp caps_apart a ((hem_eq.mp e).1 ▸ b)
  have e : link (basic true) (basic true) = link (physical false) (physical false) ∪
      link (physical true) (physical true) := by
    change link (slope ⟨0, 1⟩) (slope ⟨0, 1⟩) = _
    simp only [link, vertical_caps, Set.image_union]
    ac_rfl
  rw [e]
  apply (both false).single.add (both true)
  exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨apart _ _, apart _ _⟩,
    Set.disjoint_union_right.mpr ⟨apart _ _, apart _ _⟩⟩

def closing (i j : Bool) : ℕ := if i == j then 2 else 1

theorem base_closure (i j) :
    Partition (numerator (basic i) (basic j)) (closing i j) := by
  have e (b c) : numerator (basic b) (basic c) = link (basic b) (basic c) := by
    rw [numerator, mirror_basic]
  cases i <;> cases j
  · rw [e]
    exact doubled.motion (link_linear ⟨0,1⟩ ⟨0,1⟩ M.turn (by decide))
  · rw [e]
    exact mixed.single
  · apply Partition.motion _ (numerator_swap (basic false) (basic true))
    rw [e]
    exact mixed.single
  · rw [e]
    exact doubled

variable {A B C : Set Ball} {n m : ℕ} {i j : Bool}

theorem left_piece (a : Partition (numerator A B) n) (p : Piece C)
    (d : Disjoint A C) (k : Inside C) : Partition (numerator (A ∪ C) B) (n+1) := by
  have e : numerator (A ∪ C) B = numerator A B ∪ hem false '' C := by
    simp only [numerator, link, Set.image_union]
    ac_rfl
  rw [e]
  apply a.add (p.image (hem_continuous false))
  apply Set.disjoint_union_left.mpr
  refine ⟨mapped_disjoint (hem_embedding false).injective d, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, _, rfl⟩ ⟨x, b, h⟩
  obtain ⟨_, e | ⟨q, rfl⟩⟩ := hem_eq.mp h
  · cases e
  · exact k q b

theorem right_piece (a : Partition (numerator A B) n) (p : Piece C)
    (d : Disjoint B C) (k : Inside C) : Partition (numerator A (B ∪ C)) (n+1) :=
  (left_piece (a.motion (numerator_swap _ _)) p d k).motion (numerator_swap _ _)

theorem Smooth.close (a : Smooth A i n) (b : Smooth B j m) :
    Partition (numerator A B) (n+m+closing i j) := by
  induction a with
  | start i =>
    induction b with
    | start j => simpa only [Nat.zero_add] using base_closure i j
    | move _ h ih => exact ih.motion (numerator_relative (.refl _) h)
    | @extra _ _ j m _ h d k ih =>
      rw [show 0 + (m+1) + closing i j = (0 + m + closing i j) + 1 by omega]
      exact right_piece ih h d k
  | move _ h ih => exact ih.motion (numerator_relative h (.refl _))
  | @extra _ _ i n _ h d k ih =>
    rw [show (n+1) + m + closing i j = (n + m + closing i j) + 1 by omega]
    exact left_piece ih h d k

theorem Smooth.components (a : Smooth A i n) (b : Smooth B j m) :
    (parts (Three.round '' numerator A B)).Finite ∧
    count (Three.round '' numerator A B) = n+m+closing i j :=
  ((a.close b).image Three.round.continuous Three.round.injective).components

end Jones.Arborescent.Pillow.Geometry.Resolution
