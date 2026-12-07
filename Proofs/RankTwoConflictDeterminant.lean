import Proofs.AllLoopDeterminant
import Proofs.SplitConflictRankTwoEuler
import Init.Grind

/-! Edges and independent pairs determine the rank-two determinant. -/

namespace Jones.Khovanov.Adequacy

private def bitWeight (flag : Bool) : Int := if flag then 1 else 0

private def emptyWeight (t : Int) : List α → Int
  | [] => t
  | _ :: _ => 0

private def oneWeight (f : α → Int) : List α → Int
  | [a] => f a
  | _ => 0

private def twoWeight (f : α → α → Int) : List α → Int
  | [a,b] => f a b
  | _ => 0

private def unorderedPairSum (f : α → α → Int) : List α → Int
  | [] => 0
  | a :: xs => (xs.map (f a)).sum + unorderedPairSum f xs

private theorem sum_emptyWeight (t : Int) (xs : List α) :
    sumOverSubsets (emptyWeight t) xs = t := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sumOverSubsets, emptyWeight, subsetSum_zero, Int.add_zero, ih]

private theorem sum_oneWeight (f : α → Int) (xs : List α) :
    sumOverSubsets (oneWeight f) xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have shape : (fun ys => oneWeight f (a :: ys)) = emptyWeight (f a) := by
      funext ys
      cases ys <;> rfl
    rw [sumOverSubsets, shape, ih, sum_emptyWeight, List.map_cons, List.sum_cons, Int.add_comm]

private theorem sum_twoWeight (f : α → α → Int) (xs : List α) :
    sumOverSubsets (twoWeight f) xs = unorderedPairSum f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have shape : (fun ys => twoWeight f (a :: ys)) = oneWeight (f a) := by
      funext ys
      rcases ys with _ | ⟨x, _ | tail⟩ <;> rfl
    rw [sumOverSubsets, shape, ih, sum_oneWeight, unorderedPairSum, Int.add_comm]

private def binaryDeterminantWeight (left right : List (Bool × Bool)) : Int :=
  let rank := binaryPairConflictRank left right
  if left.length + right.length = 2 * rank then paritySign (rank : Int) else 0

private theorem binaryDeterminantWeight_cases (left right : List (Bool × Bool)) :
    binaryDeterminantWeight left right =
      emptyWeight (emptyWeight 1 right) left +
      oneWeight (fun a => oneWeight (fun c => -bitWeight (binaryPairDot a c)) right) left +
      twoWeight (fun a b => twoWeight (fun c d =>
        bitWeight (binaryPairDet a b) * bitWeight (binaryPairDet c d)) right) left := by
  obtain ⟨boundL, boundR⟩ := binaryPairConflictRank_le_length left right
  have two := binaryPairConflictRank_le_two left right
  rcases left with _ | ⟨a, _ | ⟨b, _ | ⟨e, ls⟩⟩⟩ <;>
    rcases right with _ | ⟨c, _ | ⟨d, _ | ⟨f, rs⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at boundL boundR two
  all_goals
    simp only [binaryDeterminantWeight, emptyWeight, oneWeight, twoWeight,
      Int.zero_add, Int.add_zero, List.length_nil, List.length_cons]
  all_goals
    try (solve | split <;> first | rfl | (exfalso; omega))
  · rw [binaryPairConflictRank_singletons]
    cases binaryPairDot a c <;> simp [bitWeight, paritySign]
  · have rankTwo := binaryPairConflictRank_two_iff_pairs a b c d
    by_cases independent : (binaryPairDet a b && binaryPairDet c d) = true
    · have both := independent
      rw [Bool.and_eq_true] at both
      obtain ⟨ab, cd⟩ := both
      simp [rankTwo.mpr independent, bitWeight, ab, cd, paritySign]
    · have off : binaryPairConflictRank [a,b] [c,d] ≠ 2 := fun h => independent (rankTwo.mp h)
      rw [ite_eq_right (show 4 ≠ 2 * binaryPairConflictRank [a,b] [c,d] by omega)]
      cases detL : binaryPairDet a b <;> cases detR : binaryPairDet c d <;>
        simp_all [bitWeight]

/-- Count unordered pairs of crossings whose binary types are independent. -/
def binaryBasisCount (xs : List (Bool × Bool)) : Int :=
  unorderedPairSum (fun a b => bitWeight (binaryPairDet a b)) xs

/-- The rank-two determinant is one minus the number of conflict edges,
plus the product of the counts of independent pairs on the two sides. -/
def binaryConflictDeterminant (left right : List (Bool × Bool)) : Int :=
  1 - (left.map fun a => (right.map fun c => bitWeight (binaryPairDot a c)).sum).sum +
    binaryBasisCount left * binaryBasisCount right

private theorem binaryConflictDeterminant_eq_sum (left right : List (Bool × Bool)) :
    sumOverSubsets (fun ls => sumOverSubsets (binaryDeterminantWeight ls) right) left =
      binaryConflictDeterminant left right := by
  have inner (ls : List (Bool × Bool)) :
      sumOverSubsets (binaryDeterminantWeight ls) right =
        emptyWeight 1 ls +
        oneWeight (fun a => -(right.map fun c => bitWeight (binaryPairDot a c)).sum) ls +
        twoWeight (fun a b => bitWeight (binaryPairDet a b) * binaryBasisCount right) ls := by
    have shape (rs : List (Bool × Bool)) :
        binaryDeterminantWeight ls rs =
          emptyWeight (emptyWeight 1 rs) ls +
          oneWeight (fun a => oneWeight (fun c => -bitWeight (binaryPairDot a c)) rs) ls +
          twoWeight (fun a b => twoWeight (fun c d =>
            bitWeight (binaryPairDet a b) * bitWeight (binaryPairDet c d)) rs) ls :=
      binaryDeterminantWeight_cases ls rs
    rw [subsetSum_congr right (fun rs _ => shape rs)]
    rcases ls with _ | ⟨a, _ | ⟨b, _ | ⟨e, tail⟩⟩⟩
    · simp only [emptyWeight, oneWeight, twoWeight, Int.add_zero]
      exact sum_emptyWeight 1 right
    · simp only [emptyWeight, oneWeight, twoWeight, Int.zero_add, Int.add_zero]
      change sumOverSubsets (oneWeight (fun c => -bitWeight (binaryPairDot a c))) right = _
      rw [sum_oneWeight]
      induction right with
      | nil => rfl
      | cons c right ih => simp [ih, Int.neg_add]
    · simp only [emptyWeight, oneWeight, twoWeight, Int.zero_add]
      unfold binaryBasisCount
      rw [← sum_twoWeight, ← subsetSum_mul]
      apply subsetSum_congr right
      intro rs _
      rcases rs with _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩ <;> simp [twoWeight]
    · simp [emptyWeight, oneWeight, twoWeight]
  rw [subsetSum_congr left (fun ls _ => inner ls), subsetSum_add, subsetSum_add,
    sum_emptyWeight, sum_oneWeight, sum_twoWeight]
  unfold binaryConflictDeterminant binaryBasisCount
  have minus (f : (Bool × Bool) → Int) (xs : List (Bool × Bool)) :
      (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.neg_add]
  have pull (f : (Bool × Bool) → (Bool × Bool) → Int) (xs : List (Bool × Bool)) (k : Int) :
      unorderedPairSum (fun a b => f a b * k) xs = unorderedPairSum f xs * k := by
    induction xs with
    | nil => simp [unorderedPairSum]
    | cons a xs ih =>
      rw [unorderedPairSum, unorderedPairSum, ih, Int.add_mul]
      congr 1
      clear ih
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Int.add_mul, ih]
  rw [minus, pull]
  omega

/-- Permuting the crossings within either side leaves the determinant unchanged. -/
theorem binaryConflictDeterminant_perm {left left' right right' : List (Bool × Bool)}
    (l : left.Perm left') (r : right.Perm right') :
    binaryConflictDeterminant left right = binaryConflictDeterminant left' right' := by
  rw [← binaryConflictDeterminant_eq_sum, ← binaryConflictDeterminant_eq_sum]
  have byLeft := subsetSum_perm l
    (fun ls => sumOverSubsets (binaryDeterminantWeight ls) right) (by
      intro xs ys p
      apply subsetSum_congr right
      intro picked _
      simp only [binaryDeterminantWeight, p.length_eq, binaryPairConflictRank_perm p (List.Perm.refl _)])
  rw [byLeft]
  apply subsetSum_congr left'
  intro picked _
  apply subsetSum_perm r
  intro xs ys p
  simp only [binaryDeterminantWeight, p.length_eq, binaryPairConflictRank_perm (List.Perm.refl _) p]

/-- A binary pair representation of an all-loop conflict matrix for a
unit-Jones knot has determinant one or minus one. -/
theorem unit_binaryConflictDeterminant (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (column j)) :
    let value := binaryConflictDeterminant ((cornerLoopSide b base side).map row)
      ((cornerLoopSide b base (!side)).map column)
    value = 1 ∨ value = -1 := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have scalar := unit_conflict_determinant b knot base side allLoops unit
  dsimp only at scalar ⊢
  have same :
      sumOverSubsets (fun a => sumOverSubsets (conflictDeterminantWeight b base a) right) left =
        binaryConflictDeterminant (left.map row) (right.map column) := by
    rw [← binaryConflictDeterminant_eq_sum, subsetSum_map]
    apply subsetSum_congr_sublist left
    intro a la
    rw [subsetSum_map]
    apply subsetSum_congr_sublist right
    intro c rc
    have nd := ((la.append rc).nodup ((all_loops_side_partition b base side allLoops).nodup_iff.mpr (List.nodup_finRange _)))
    have leftSide (i) (hi : i ∈ a) := mem_cornerLoopSide.mp (la.subset hi)
    have rightSide (j) (hj : j ∈ c) := mem_cornerLoopSide.mp (rc.subset hj)
    have dots (i) (hi : i ∈ a) (j) (hj : j ∈ c) := entries i (la.subset hi) j (rc.subset hj)
    have upper := cornerConflictRank_le_two_of_binary_pair_factorization b base side a c nd leftSide rightSide row column dots
    have ranks := cornerConflictRank_eq_binaryPairConflictRank b base side a c nd leftSide rightSide row column dots upper
    simp only [conflictDeterminantWeight, binaryDeterminantWeight, ranks, List.length_map]
  rw [same] at scalar
  exact scalar

private theorem unorderedPairSum_append (f : α → α → Int) (xs ys : List α) :
    unorderedPairSum f (xs ++ ys) = unorderedPairSum f xs + unorderedPairSum f ys +
      (xs.map fun a => (ys.map (f a)).sum).sum := by
  induction xs with
  | nil => simp [unorderedPairSum]
  | cons a xs ih =>
    simp only [List.cons_append, unorderedPairSum, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]
    omega

private theorem unorderedPairSum_replicate (f : α → α → Int) (a : α) (m : Nat) (zero : f a a = 0) :
    unorderedPairSum f (List.replicate m a) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, unorderedPairSum, List.map_replicate, List.sum_replicate_int, zero, ih]
    simp

private theorem binaryPairDet_self (a : Bool × Bool) : binaryPairDet a a = false := by
  rcases a with ⟨x,y⟩
  cases x <;> cases y <;> rfl

private theorem binaryBasisCount_two_types (a b : Bool × Bool) (m n : Nat) :
    binaryBasisCount (List.replicate m a ++ List.replicate n b) =
      (m : Int) * n * bitWeight (binaryPairDet a b) := by
  unfold binaryBasisCount
  rw [unorderedPairSum_append, unorderedPairSum_replicate, unorderedPairSum_replicate]
  · simp [List.map_replicate, List.sum_replicate_int, Int.mul_assoc]
  · simp [binaryPairDet_self, bitWeight]
  · simp [binaryPairDet_self, bitWeight]

private theorem binaryConflictDeterminant_two_types (a b c d : Bool × Bool) (m n r s : Nat) :
    binaryConflictDeterminant (List.replicate m a ++ List.replicate n b)
      (List.replicate r c ++ List.replicate s d) =
      1 - ((m : Int) * ((r : Int) * bitWeight (binaryPairDot a c) + (s : Int) * bitWeight (binaryPairDot a d)) +
        (n : Int) * ((r : Int) * bitWeight (binaryPairDot b c) + (s : Int) * bitWeight (binaryPairDot b d))) +
      ((m : Int) * n * bitWeight (binaryPairDet a b)) * ((r : Int) * s * bitWeight (binaryPairDet c d)) := by
  unfold binaryConflictDeterminant
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate_int,
    binaryBasisCount_two_types]

/-- With two disjoint complete bipartite components, the determinant
factors into one integer factor from each component. -/
theorem binaryConflictDeterminant_disjoint (a b c d : Nat) :
    binaryConflictDeterminant (List.replicate a (true,false) ++ List.replicate b (false,true))
      (List.replicate c (true,false) ++ List.replicate d (false,true)) =
        ((a : Int) * c - 1) * ((b : Int) * d - 1) := by
  rw [binaryConflictDeterminant_two_types]
  simp [bitWeight, binaryPairDot, binaryPairDet, Int.sub_mul, Int.mul_sub]
  rw [show (a : Int) * b * (c * d) = a * c * (b * d) by ac_rfl]
  omega

/-- The determinant of the four-type path, with endpoint multiplicities
a and c and interior multiplicities b and d. -/
theorem binaryConflictDeterminant_four_type_path (a b c d : Nat) :
    binaryConflictDeterminant (List.replicate a (true,false) ++ List.replicate b (false,true))
      (List.replicate c (false,true) ++ List.replicate d (true,true)) =
        ((a : Int) * d - 1) * ((b : Int) * c - 1) - (b : Int) * d := by
  rw [binaryConflictDeterminant_two_types]
  simp [bitWeight, binaryPairDot, binaryPairDet, Int.sub_mul, Int.mul_sub, Int.mul_add]
  rw [show (a : Int) * b * (c * d) = a * d * (b * c) by ac_rfl]
  omega

private theorem binaryBasisCount_three_types (a b c : Bool × Bool) (m n r : Nat) :
    binaryBasisCount ((List.replicate m a ++ List.replicate n b) ++ List.replicate r c) =
      (m : Int) * n * bitWeight (binaryPairDet a b) +
        ((m : Int) * r * bitWeight (binaryPairDet a c) + (n : Int) * r * bitWeight (binaryPairDet b c)) := by
  unfold binaryBasisCount
  rw [unorderedPairSum_append, unorderedPairSum_replicate]
  · change binaryBasisCount (List.replicate m a ++ List.replicate n b) + 0 + _ = _
    simp [binaryBasisCount_two_types, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate_int, Int.mul_assoc]
  · simp [binaryPairDet_self, bitWeight]

/-- With two types on the left and three on the right, the determinant
has a nonnegative contribution from the type joined to both left types. -/
theorem binaryConflictDeterminant_five_types (a b c d e : Nat) :
    binaryConflictDeterminant (List.replicate a (true,false) ++ List.replicate b (false,true))
      ((List.replicate c (true,false) ++ List.replicate d (false,true)) ++ List.replicate e (true,true)) =
        ((a : Int)*c-1)*((b : Int)*d-1) +
          (e : Int)*((a : Int)*((b : Int)*c-1)+(b : Int)*((a : Int)*d-1)) := by
  unfold binaryConflictDeterminant
  rw [binaryBasisCount_two_types, binaryBasisCount_three_types]
  simp [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate_int,
    binaryPairDet, binaryPairDot, bitWeight]
  grind

end Jones.Khovanov.Adequacy
