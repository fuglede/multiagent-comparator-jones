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

/-- At the inward offset `total - loss`, the selection weight depends on
its size and conflict rank. The full-word and corner signs are factored out. -/
def inwardSelectionWeight (total loss size rank : Nat) : Int :=
  paritySign ((total-size : Nat) : Int) *
    labelCoefficient (size-2*rank) (2*((total : Int)-loss)-size)

/-- The weight vanishes if the omitted count plus the rank exceeds the
loss of the target coefficient. -/
theorem inwardSelectionWeight_zero (total loss size rank : Nat)
    (leTotal : size ≤ total) (valid : 2*rank ≤ size)
    (large : loss < total-size+rank) :
    inwardSelectionWeight total loss size rank = 0 := by
  have above : ((size-2*rank : Nat) : Int) < 2*((total : Int)-loss)-size := by omega
  simp [inwardSelectionWeight, labelCoefficient_outside _ _ (.inr above)]

/-- Selection weight for the inward offset three short of the full size. -/
def farSelectionWeight (total size rank : Nat) : Int :=
  inwardSelectionWeight total 3 size rank

/-- The number of unordered pairs of distinct objects. -/
def countPairs : Nat → Int
  | 0 => 0
  | n+1 => countPairs n + n

private theorem labelCoefficient_third_from_top (n : Nat) :
    labelCoefficient n ((n : Int)-4) = countPairs n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [labelCoefficient,
      show ((n+1 : Nat) : Int)-4-1 = (n : Int)-4 by omega,
      show ((n+1 : Nat) : Int)-4+1 = (n : Int)-2 by omega,
      ih, (labelCoefficient_second_endpoints n).2, countPairs]

/-- At the first three degrees of a selection, the label coefficients
count zero, one, or two free circles with the smaller label shift. -/
def nearInwardSelectionWeight (total loss size rank : Nat) : Int :=
  let cost := total-size+rank
  let free := size-2*rank
  paritySign ((total-size : Nat) : Int) *
    (if cost = loss then 1 else if cost+1 = loss then (free : Int)
      else if cost+2 = loss then countPairs free else 0)

/-- At these degrees, a selection with more omissions than the target
loss contributes zero irrespective of its rank. -/
theorem nearInwardSelectionWeight_zero_of_omitted (total loss size rank : Nat)
    (large : loss < total-size) : nearInwardSelectionWeight total loss size rank = 0 := by
  have first : total-size+rank ≠ loss := by omega
  have second : total-size+rank+1 ≠ loss := by omega
  have third : total-size+rank+2 ≠ loss := by omega
  simp [nearInwardSelectionWeight, first, second, third]

/-- The first three inward weights are the constant, linear, and pair
counts of the free circles, multiplied by the omission sign. -/
theorem inwardSelectionWeight_first_three (total loss size rank : Nat)
    (leTotal : size ≤ total) (valid : 2*rank ≤ size)
    (near : loss ≤ total-size+rank+2) :
    inwardSelectionWeight total loss size rank = nearInwardSelectionWeight total loss size rank := by
  let cost := total-size+rank
  let free := size-2*rank
  change loss ≤ cost+2 at near
  change inwardSelectionWeight total loss size rank = paritySign ((total-size : Nat) : Int) *
    (if cost = loss then 1 else if cost+1 = loss then (free : Int)
      else if cost+2 = loss then countPairs free else 0)
  by_cases zero : cost = loss
  · have degree : 2*((total : Int)-loss)-size = (free : Int) := by dsimp [cost,free] at *; omega
    rw [inwardSelectionWeight, degree, (labelCoefficient_endpoints free).2, ite_eq_left zero]
  by_cases one : cost+1 = loss
  · have degree : 2*((total : Int)-loss)-size = (free : Int)-2 := by dsimp [cost,free] at *; omega
    rw [inwardSelectionWeight, degree, (labelCoefficient_second_endpoints free).2,
      ite_eq_right zero, ite_eq_left one]
  by_cases two : cost+2 = loss
  · have degree : 2*((total : Int)-loss)-size = (free : Int)-4 := by dsimp [cost,free] at *; omega
    rw [inwardSelectionWeight, degree, labelCoefficient_third_from_top,
      ite_eq_right zero, ite_eq_right one, ite_eq_left two]
  have high : loss < total-size+rank := by dsimp [cost] at *; omega
  rw [inwardSelectionWeight_zero total loss size rank leTotal valid high,
    ite_eq_right zero, ite_eq_right one, ite_eq_right two, Int.mul_zero]

/-- A selection whose omitted count plus rank exceeds three cannot
contribute to this coefficient. -/
theorem farSelectionWeight_zero (total size rank : Nat)
    (leTotal : size ≤ total) (valid : 2*rank ≤ size)
    (large : 3 < total-size+rank) :
    farSelectionWeight total size rank = 0 :=
  inwardSelectionWeight_zero total 3 size rank leTotal valid large

/-- Within three omissions or merges, the contributing cases are the
endpoint and one step inward from it. -/
theorem farSelectionWeight_near_end (total size rank : Nat)
    (leTotal : size ≤ total) (valid : 2*rank ≤ size)
    (near : 2 ≤ total-size+rank) :
    farSelectionWeight total size rank = paritySign ((total-size : Nat) : Int) *
      (if total-size+rank = 3 then 1 else if total-size+rank = 2 then ((size-2*rank : Nat) : Int) else 0) := by
  rw [farSelectionWeight, inwardSelectionWeight_first_three total 3 size rank leTotal valid (by omega)]
  unfold nearInwardSelectionWeight
  have second : total-size+rank+1 = 3 ↔ total-size+rank = 2 := by omega
  have third : total-size+rank+2 ≠ 3 := by omega
  simp only [second, third, ite_false]

private theorem all_loop_inward_selection (b : Braid) (base : Bool) (loss : Nat)
    (one : componentCount (cornerRows b.word base) = 1)
    (a c : List (Fin b.word.length)) (bound : a.length + c.length ≤ b.word.length) :
    let q := cornerQuantum b base +
      (if base then -(2*((b.word.length : Int)-loss)) else 2*((b.word.length : Int)-loss))
    cornerConflictRankWeight b base q 1 a c =
      (cornerSign b base * paritySign (b.word.length : Int)) *
        inwardSelectionWeight b.word.length loss (a.length + c.length) (cornerConflictRank b base a c) := by
  let q := cornerQuantum b base +
    (if base then -(2*((b.word.length : Int)-loss)) else 2*((b.word.length : Int)-loss))
  let size := a.length + c.length
  let r := cornerConflictRank b base a c
  change size ≤ b.word.length at bound
  change cornerConflictRankWeight b base q 1 a c = _
  have commonSign : paritySign (homologicalDegree b.word (if base then b.word.length - size else size)) =
      (cornerSign b base * paritySign (b.word.length : Int)) * paritySign ((b.word.length-size : Nat) : Int) := by
    rw [cornerSign, ← paritySign_add, ← paritySign_add]
    have parity : homologicalDegree b.word (if base then b.word.length - size else size) % 2 =
        (homologicalDegree b.word (if base then b.word.length else 0) + b.word.length +
          ((b.word.length-size : Nat) : Int)) % 2 := by
      cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true, homologicalDegree] <;> omega
    simp only [paritySign, parity]
  have degree : q - quantumShift b.word (if base then b.word.length - size else size) =
      if base then -(2*((b.word.length : Int)-loss)-size) else 2*((b.word.length : Int)-loss)-size := by
    cases base <;> simp only [q, cornerRows] at one ⊢ <;>
      simp only [cornerQuantum, Bool.false_eq_true, ite_false, ite_true, lowerDegree, upperDegree,
        freeCircles_const_code, one, Nat.sub_self, Int.natCast_zero, quantumShift, homologicalDegree] <;> omega
  have free : 1 + size - 2*r - 1 = size - 2*r := by omega
  simp only [cornerConflictRankWeight, inwardSelectionWeight, List.length_append]
  change paritySign (homologicalDegree b.word (if base then b.word.length-size else size)) *
    labelCoefficient (1+size-2*r-1) (q - quantumShift b.word (if base then b.word.length-size else size)) = _
  rw [commonSign, Int.mul_assoc, free, degree]
  cases base <;> simp [size, r, labelCoefficient_neg]

/-- The inward coefficient at any loss is a signed sum of the selection
weights. All terms with omitted count plus rank larger than the loss vanish. -/
theorem all_loop_inward_coefficient_eq_sum (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) (loss : Nat) :
    reducedChainEulerCoefficient b
      (cornerQuantum b base +
        (if base then -(2*((b.word.length : Int)-loss)) else 2*((b.word.length : Int)-loss))) =
    (cornerSign b base * paritySign (b.word.length : Int)) *
      sumOverSubsets (fun a => sumOverSubsets (fun c =>
        inwardSelectionWeight b.word.length loss (a.length+c.length) (cornerConflictRank b base a c))
        (cornerLoopSide b base (!side))) (cornerLoopSide b base side) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have whole : left.length + right.length = b.word.length := by
    simpa only [List.length_append, List.length_finRange] using
      (all_loops_side_partition b base side allLoops).length_eq
  have one := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  rw [euler_eq_corner_conflict_rank_sum_of_knot b knot base side _ allLoops, ← subsetSum_mul]
  apply subsetSum_congr_sublist left
  intro a la
  rw [← subsetSum_mul]
  apply subsetSum_congr_sublist right
  intro c rc
  have sa := la.length_le
  have sc := rc.length_le
  exact all_loop_inward_selection b base loss one a c (by omega)

/-- The three degrees starting at the opposite raw endpoint use only
selection weights at the first three degrees of those selections. -/
theorem all_loop_inward_coefficient_eq_near_sum (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) (loss : Nat)
    (near : loss ≤ cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) + 2) :
    reducedChainEulerCoefficient b
      (cornerQuantum b base +
        (if base then -(2*((b.word.length : Int)-loss)) else 2*((b.word.length : Int)-loss))) =
    (cornerSign b base * paritySign (b.word.length : Int)) *
      sumOverSubsets (fun a => sumOverSubsets (fun c =>
        nearInwardSelectionWeight b.word.length loss (a.length+c.length) (cornerConflictRank b base a c))
        (cornerLoopSide b base (!side))) (cornerLoopSide b base side) := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have part := all_loops_side_partition b base side allLoops
  have whole : left.length + right.length = b.word.length := by
    simpa only [List.length_append, List.length_finRange] using part.length_eq
  have nd := part.nodup_iff.mpr (List.nodup_finRange _)
  have one := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  rw [all_loop_inward_coefficient_eq_sum b knot base side allLoops loss]
  congr 1
  apply subsetSum_congr_sublist left
  intro a la
  apply subsetSum_congr_sublist right
  intro c rc
  have rankBound := (cornerConflictRank_sublist_bounds b base side nd
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp) la rc).2
  rw [whole] at rankBound
  have count := corner_loop_switch_count_eq_conflict_rank b base side a c ((la.append rc).nodup nd)
    (fun _ h => mem_cornerLoopSide.mp (la.subset h)) (fun _ h => mem_cornerLoopSide.mp (rc.subset h))
  rw [one, List.length_append] at count
  have positive := componentCount_positive (rows b.word (switchedCode base (a ++ c)))
  have sa := la.length_le
  have sc := rc.length_le
  exact inwardSelectionWeight_first_three b.word.length loss (a.length+c.length)
    (cornerConflictRank b base a c) (by omega) (by omega) (by omega)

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
  have part := all_loops_side_partition b base side allLoops
  have whole : left.length + right.length = b.word.length := by
    simpa only [List.length_append, List.length_finRange] using part.length_eq
  have nd := part.nodup_iff.mpr (List.nodup_finRange _)
  rw [show (3 : Int) = ((3 : Nat) : Int) from rfl,
    all_loop_inward_coefficient_eq_sum b knot base side allLoops 3]
  unfold binaryFarSum
  rw [List.length_map, List.length_map, whole, subsetSum_map]
  congr 1
  apply subsetSum_congr_sublist left
  intro a la
  rw [subsetSum_map]
  apply subsetSum_congr_sublist right
  intro c rc
  have localNd := (la.append rc).nodup nd
  have aSide (i) (hi : i ∈ a) := mem_cornerLoopSide.mp (la.subset hi)
  have cSide (j) (hj : j ∈ c) := mem_cornerLoopSide.mp (rc.subset hj)
  have dots (i) (hi : i ∈ a) (j) (hj : j ∈ c) := entries i (la.subset hi) j (rc.subset hj)
  have upper := cornerConflictRank_le_two_of_binary_pair_factorization b base side a c localNd aSide cSide row column dots
  rw [cornerConflictRank_eq_binaryPairConflictRank b base side a c localNd aSide cSide row column dots upper]
  simp only [farSelectionWeight, List.length_map]

end Jones.Khovanov.Adequacy
