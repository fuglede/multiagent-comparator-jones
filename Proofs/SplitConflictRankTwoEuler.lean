import Proofs.SplitConflictRankTwo
import Proofs.SplitConflictRankEuler

/-! Evaluate rank-two Euler sums using the four binary pairs on each side. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

/-- The determinant of the binary matrix with the two given rows. -/
def binaryPairDet (a b : Bool × Bool) : Bool := (a.1 && b.2) ^^ (a.2 && b.1)

private theorem binaryPairDet_dot (a b c d : Bool × Bool) :
    binaryPairDet (binaryPairDot a c, binaryPairDot a d) (binaryPairDot b c, binaryPairDot b d) =
      (binaryPairDet a b && binaryPairDet c d) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨d₁, d₂⟩ := d
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;> rfl

private def binaryPairsSpanTwo (xs : List (Bool × Bool)) : Bool :=
  xs.any fun a => xs.any fun b => binaryPairDet a b

private theorem binaryPairsSpanTwo_eq_true (xs : List (Bool × Bool)) :
    binaryPairsSpanTwo xs = true ↔ ∃ a ∈ xs, ∃ b ∈ xs, binaryPairDet a b = true := by
  simp [binaryPairsSpanTwo, List.any_eq_true]

/-- The rank of the matrix formed by the binary dot products. The
rank is two when both sides span the binary plane. Otherwise a single
nonzero dot product gives rank one. -/
def binaryPairConflictRank (left right : List (Bool × Bool)) : Nat :=
  if binaryPairsSpanTwo left && binaryPairsSpanTwo right then 2
  else if left.any (fun a => right.any (binaryPairDot a)) then 1
  else 0

theorem binaryPairConflictRank_perm {left left' right right' : List (Bool × Bool)}
    (l : left.Perm left') (r : right.Perm right') :
    binaryPairConflictRank left right = binaryPairConflictRank left' right' := by
  have edge : left.any (fun x => right.any (binaryPairDot x)) = left'.any (fun x => right'.any (binaryPairDot x)) := by
    rw [l.any_eq]
    exact List.any_congr rfl fun x => r.any_eq
  have spans {xs ys : List (Bool × Bool)} (p : xs.Perm ys) : binaryPairsSpanTwo xs = binaryPairsSpanTwo ys := by
    unfold binaryPairsSpanTwo
    rw [p.any_eq]
    exact List.any_congr rfl fun x => p.any_eq
  unfold binaryPairConflictRank
  rw [edge, spans l, spans r]

theorem cornerConflictRank_eq_binaryPairConflictRank (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = binaryPairDot (row i) (column j))
    (upper : cornerConflictRank b base left right ≤ 2) :
    cornerConflictRank b base left right = binaryPairConflictRank (left.map row) (right.map column) := by
  let ls := left.map row
  let rs := right.map column
  have minor {i k j l} (hi : i ∈ left) (hk : k ∈ left) (hj : j ∈ right) (hl : l ∈ right) :
      cornerConflictMinor b base i k j l = (binaryPairDet (row i) (row k) && binaryPairDet (column j) (column l)) := by
    change binaryPairDet (cornerConflictEntry b base i j, cornerConflictEntry b base i l)
      (cornerConflictEntry b base k j, cornerConflictEntry b base k l) = _
    rw [entries i hi j hj, entries i hi l hl, entries k hk j hj, entries k hk l hl, binaryPairDet_dot]
  have two : 2 ≤ cornerConflictRank b base left right ↔
      (binaryPairsSpanTwo ls && binaryPairsSpanTwo rs) = true := by
    rw [Bool.and_eq_true, binaryPairsSpanTwo_eq_true, binaryPairsSpanTwo_eq_true]
    constructor
    · intro lower
      obtain ⟨i, hi, k, hk, j, hj, l, hl, pivot⟩ :=
        exists_cornerConflictMinor_of_rank_ge_two b base side left right nd leftSide rightSide lower
      rw [minor hi hk hj hl, Bool.and_eq_true] at pivot
      exact ⟨⟨row i, List.mem_map_of_mem hi, row k, List.mem_map_of_mem hk, pivot.1⟩,
        ⟨column j, List.mem_map_of_mem hj, column l, List.mem_map_of_mem hl, pivot.2⟩⟩
    · rintro ⟨⟨a, ha, c, hc, ra⟩, ⟨d, hd, e, he, cb⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
      exact cornerConflictRank_ge_two_of_pivot b base side left right nd leftSide rightSide hi hk hj hl
        (by rw [minor hi hk hj hl, ra, cb]; rfl)
  have positive : 0 < cornerConflictRank b base left right ↔ ls.any (fun a => rs.any (binaryPairDot a)) = true := by
    rw [cornerConflictRank_pos_iff_true_entry b base side left right nd leftSide rightSide]
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨i, hi, j, hj, edge⟩
      exact ⟨row i, List.mem_map_of_mem hi, column j, List.mem_map_of_mem hj, (entries i hi j hj).symm.trans edge⟩
    · rintro ⟨a, ha, c, hc, dot⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      exact ⟨i, hi, j, hj, (entries i hi j hj).trans dot⟩
  change _ = binaryPairConflictRank ls rs
  unfold binaryPairConflictRank
  by_cases span : (binaryPairsSpanTwo ls && binaryPairsSpanTwo rs) = true
  · rw [ite_eq_left span]
    have lower := two.mpr span
    omega
  · rw [ite_eq_right span]
    have lower : ¬ 2 ≤ cornerConflictRank b base left right := fun h => span (two.mp h)
    by_cases dot : ls.any (fun a => rs.any (binaryPairDot a)) = true
    · rw [ite_eq_left dot]
      have pos := positive.mpr dot
      omega
    · rw [ite_eq_right dot]
      have pos : ¬ 0 < cornerConflictRank b base left right := fun h => dot (positive.mp h)
      omega

private theorem subsetSum_map (xs : List α) (g : α → β) (f : List β → Int) :
    sumOverSubsets f (xs.map g) = sumOverSubsets (fun ys => f (ys.map g)) xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumOverSubsets]
    rw [ih f, ih (fun ys => f (g x :: ys))]

/-- Euler contribution of a selection expressed entirely in binary pairs. -/
def binaryPairEulerWeight (b : Braid) (base : Bool) (q : Int) (left right : List (Bool × Bool)) : Int :=
  let count := (left ++ right).length
  let height := if base then b.word.length - count else count
  let freeCircles := count - 2 * binaryPairConflictRank left right
  paritySign (homologicalDegree b.word height) * labelCoefficient freeCircles (q - quantumShift b.word height)

/-- For a rank-two all-loop corner, the lists of two-bit types on each
side determine every reduced Euler coefficient. -/
theorem euler_eq_binaryPair_rank_sum_of_rank_two (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2) :
    ∃ row column : Fin b.word.length → Bool × Bool, ∀ q : Int,
      reducedChainEulerCoefficient b q = sumOverSubsets (fun a => sumOverSubsets
        (binaryPairEulerWeight b base q a) ((cornerLoopSide b base (!side)).map column))
        ((cornerLoopSide b base side).map row) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have nd := (all_loops_side_partition b base side allLoops).nodup_iff.mpr (List.nodup_finRange _)
  have lSide (i) (hi : i ∈ left) := mem_cornerLoopSide.mp hi
  have rSide (j) (hj : j ∈ right) := mem_cornerLoopSide.mp hj
  obtain ⟨i, _, j, _, u, _, v, _, _, entries⟩ :=
    cornerConflictRank_two_has_binary_pairs b base side left right nd lSide rSide rank
  let row := cornerConflictRowPair b base u v
  let column := cornerConflictColumnPair b base i j u v
  refine ⟨row, column, fun q => ?_⟩
  rw [euler_eq_corner_conflict_rank_sum_of_knot b knot base side q allLoops, subsetSum_map]
  apply subsetSum_congr_sublist left
  intro selectedLeft subLeft
  rw [subsetSum_map]
  apply subsetSum_congr_sublist right
  intro selectedRight subRight
  have bound : cornerConflictRank b base selectedLeft selectedRight ≤ 2 := by
    rw [← rank]
    exact cornerConflictRank_mono b base side nd lSide rSide subLeft subRight
  have selectedRank := cornerConflictRank_eq_binaryPairConflictRank b base side selectedLeft selectedRight
    ((subLeft.append subRight).nodup nd)
    (fun k h => lSide k (subLeft.subset h)) (fun k h => rSide k (subRight.subset h)) row column
    (fun k hk x hx => entries k (subLeft.subset hk) x (subRight.subset hx)) bound
  simp only [cornerConflictRankWeight, binaryPairEulerWeight, List.length_append, List.length_map, selectedRank]
  rw [show 1 + (selectedLeft.length + selectedRight.length) -
      2 * binaryPairConflictRank (selectedLeft.map row) (selectedRight.map column) - 1 =
      selectedLeft.length + selectedRight.length -
        2 * binaryPairConflictRank (selectedLeft.map row) (selectedRight.map column) by omega]

end Jones.Khovanov.Adequacy
