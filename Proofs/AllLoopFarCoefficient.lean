import Proofs.SplitConflictRankTwoEuler
import Proofs.AllLoopCapRank

/-! Express a coefficient near the opposite endpoint of a one-circle
corner in terms of omitted crossings and the selected rank. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube

private theorem labelCoefficient_neg (m : Nat) (q : Int) :
    labelCoefficient m (-q) = labelCoefficient m q := by
  induction m generalizing q with
  | zero => simp [labelCoefficient, oneCoefficient]
  | succ m ih =>
    rw [labelCoefficient, labelCoefficient, show -q - 1 = -(q+1) by omega,
      show -q + 1 = -(q-1) by omega, ih, ih, Int.add_comm]

/-- At the inward offset three short of the full size, a selection's
weight depends on its size and conflict rank. The full-word and corner
signs have been factored out. -/
def farSelectionWeight (total size rank : Nat) : Int :=
  paritySign ((total-size : Nat) : Int) *
    labelCoefficient (size-2*rank) (2*((total : Int)-3)-size)

/-- A selection whose omitted count plus rank exceeds three cannot
contribute to this coefficient. -/
theorem farSelectionWeight_zero (total size rank : Nat)
    (leTotal : size ≤ total) (valid : 2*rank ≤ size)
    (large : 3 < total-size+rank) :
    farSelectionWeight total size rank = 0 := by
  have above : ((size-2*rank : Nat) : Int) < 2*((total : Int)-3)-size := by omega
  simp [farSelectionWeight, labelCoefficient_outside _ _ (.inr above)]

/-- Within three omissions or merges, the contributing cases are the
endpoint and one step inward from it. -/
theorem farSelectionWeight_near_end (total size rank : Nat)
    (leTotal : size ≤ total) (valid : 2*rank ≤ size)
    (near : 2 ≤ total-size+rank) :
    farSelectionWeight total size rank = paritySign ((total-size : Nat) : Int) *
      (if total-size+rank = 3 then 1 else if total-size+rank = 2 then ((size-2*rank : Nat) : Int) else 0) := by
  by_cases three : total-size+rank = 3
  · have degree : 2*((total : Int)-3)-size = ((size-2*rank : Nat) : Int) := by omega
    rw [farSelectionWeight, degree, (labelCoefficient_endpoints _).2, ite_eq_left three]
  · by_cases two : total-size+rank = 2
    · have degree : 2*((total : Int)-3)-size = ((size-2*rank : Nat) : Int)-2 := by omega
      rw [farSelectionWeight, degree, (labelCoefficient_second_endpoints _).2, ite_eq_right three, ite_eq_left two]
    · rw [farSelectionWeight_zero total size rank leTotal valid (by omega), ite_eq_right three, ite_eq_right two, Int.mul_zero]

/-- Sum the far inward coefficient over the binary types of the selected
crossings. -/
def binaryFarSum (left right : List (Bool × Bool)) : Int :=
  sumOverSubsets (fun ls => sumOverSubsets (fun rs => farSelectionWeight (left.length + right.length)
    (ls.length + rs.length) (binaryPairConflictRank ls rs)) right) left

theorem binaryFarSum_perm {left left' right right' : List (Bool × Bool)}
    (l : left.Perm left') (r : right.Perm right') :
    binaryFarSum left right = binaryFarSum left' right' := by
  unfold binaryFarSum
  rw [l.length_eq, r.length_eq]
  have changeLeft := subsetSum_perm l
    (fun ls => sumOverSubsets (fun rs => farSelectionWeight (left'.length + right'.length)
      (ls.length + rs.length) (binaryPairConflictRank ls rs)) right) (by
      intro xs ys p
      apply subsetSum_congr right
      intro picked _
      rw [p.length_eq, binaryPairConflictRank_perm p (List.Perm.refl _)])
  rw [changeLeft]
  apply subsetSum_congr left'
  intro picked _
  apply subsetSum_perm r
  intro xs ys p
  rw [p.length_eq, binaryPairConflictRank_perm (List.Perm.refl _) p]

/-- A binary pair assignment determines the far inward coefficient.
Only the type lists and the common Euler sign remain. -/
theorem far_coefficient_eq_binaryFarSum (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (column j)) :
    reducedChainEulerCoefficient b
      (cornerQuantum b base + (if base then -(2*((b.word.length : Int)-3)) else 2*((b.word.length : Int)-3))) =
    (cornerSign b base * paritySign (b.word.length : Int)) *
      binaryFarSum ((cornerLoopSide b base side).map row) ((cornerLoopSide b base (!side)).map column) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  let q := cornerQuantum b base + (if base then -(2*((b.word.length : Int)-3)) else 2*((b.word.length : Int)-3))
  change reducedChainEulerCoefficient b q = _ * binaryFarSum (left.map row) (right.map column)
  have part := all_loops_side_partition b base side allLoops
  have whole : left.length + right.length = b.word.length := by
    simpa only [List.length_append, List.length_finRange] using part.length_eq
  have nd := part.nodup_iff.mpr (List.nodup_finRange _)
  have one := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  unfold binaryFarSum
  rw [List.length_map, List.length_map, whole, euler_eq_corner_conflict_rank_sum_of_knot b knot base side q allLoops,
    subsetSum_map, ← subsetSum_mul]
  apply subsetSum_congr_sublist left
  intro a la
  rw [subsetSum_map, ← subsetSum_mul]
  apply subsetSum_congr_sublist right
  intro c rc
  let size := a.length + c.length
  have sa := la.length_le
  have sc := rc.length_le
  have bound : size ≤ b.word.length := by dsimp [size]; omega
  have localNd := (la.append rc).nodup nd
  have aSide (i) (hi : i ∈ a) := mem_cornerLoopSide.mp (la.subset hi)
  have cSide (j) (hj : j ∈ c) := mem_cornerLoopSide.mp (rc.subset hj)
  have dots (i) (hi : i ∈ a) (j) (hj : j ∈ c) := entries i (la.subset hi) j (rc.subset hj)
  have upper := cornerConflictRank_le_two_of_binary_pair_factorization b base side a c localNd aSide cSide row column dots
  have exactRank := cornerConflictRank_eq_binaryPairConflictRank b base side a c localNd aSide cSide row column dots upper
  let r := binaryPairConflictRank (a.map row) (c.map column)
  have commonSign : paritySign (homologicalDegree b.word (if base then b.word.length - size else size)) =
      (cornerSign b base * paritySign (b.word.length : Int)) * paritySign ((b.word.length-size : Nat) : Int) := by
    rw [cornerSign, ← paritySign_add, ← paritySign_add]
    have parity : homologicalDegree b.word (if base then b.word.length - size else size) % 2 =
        (homologicalDegree b.word (if base then b.word.length else 0) + b.word.length +
          ((b.word.length-size : Nat) : Int)) % 2 := by
      cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true, homologicalDegree] <;> omega
    simp only [paritySign, parity]
  have degree : q - quantumShift b.word (if base then b.word.length - size else size) =
      if base then -(2*((b.word.length : Int)-3)-size) else 2*((b.word.length : Int)-3)-size := by
    cases base <;> simp only [q, cornerRows] at one ⊢ <;>
      simp only [cornerQuantum, Bool.false_eq_true, ite_false, ite_true, lowerDegree, upperDegree,
        freeCircles_const_code, one, Nat.sub_self, Int.natCast_zero, quantumShift, homologicalDegree] <;> omega
  have free : 1 + size - 2*r - 1 = size - 2*r := by omega
  simp only [cornerConflictRankWeight, farSelectionWeight, List.length_append, List.length_map, exactRank]
  change paritySign (homologicalDegree b.word (if base then b.word.length-size else size)) *
    labelCoefficient (1+size-2*r-1) (q - quantumShift b.word (if base then b.word.length-size else size)) = _
  rw [commonSign, Int.mul_assoc, free, degree]
  cases base <;> simp [labelCoefficient_neg, r, size]

end Jones.Khovanov.Adequacy
