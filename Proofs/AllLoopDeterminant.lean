import Proofs.SplitConflictRankEuler
import Proofs.CompleteLoopCorner
import Proofs.LaurentAtOne
import Proofs.LaurentConvolution

/-! The alternating evaluation of an all-loop corner counts selections
with exactly one resulting circle. -/

namespace Jones.Khovanov.Adequacy

open SparseLaurent ConcreteCube

private def labelTerms : Nat → Polynomial
  | 0 => [(0,1)]
  | m + 1 => shiftTerms (labelTerms m) 1 1 ++ shiftTerms (labelTerms m) (-1) 1

private theorem coefficient_labelTerms (m : Nat) (q : Int) :
    coefficient (labelTerms m) q = labelCoefficient m q := by
  induction m generalizing q with
  | zero => simp [labelTerms, labelCoefficient, coefficient, oneCoefficient]
  | succ m ih =>
    simp [labelTerms, labelCoefficient, coefficient_append, coefficient_shiftTerms, ih, Int.sub_eq_add_neg]

private theorem weightedSum_shift (p : Polynomial) (d a : Int) (w : Int → Int) :
    weightedSum (shiftTerms p d a) w = a * weightedSum p (fun e => w (e+d)) := by
  induction p with
  | nil => simp [weightedSum, shiftTerms]
  | cons x p ih =>
    obtain ⟨e, b⟩ := x
    change (a*b)*w (e+d) + weightedSum (shiftTerms p d a) w =
      a * (b*w (e+d) + weightedSum p (fun e => w (e+d)))
    rw [ih, Int.mul_add, Int.mul_assoc]

private theorem weightedSum_append (p q : Polynomial) (w : Int → Int) :
    weightedSum (p ++ q) w = weightedSum p w + weightedSum q w := by
  simp [weightedSum, List.map_append, List.sum_append]

private def alternatingWeight (origin q : Int) : Int := paritySign ((q - origin) / 2)

private theorem alternatingWeight_shift (origin q : Int) :
    alternatingWeight origin (q + 1) = -alternatingWeight origin (q - 1) := by
  unfold alternatingWeight
  rw [show (q + 1 - origin) / 2 = (q - 1 - origin) / 2 + 1 by omega, paritySign_add_one]

private theorem weightedSum_labelTerms (origin d : Int) (m : Nat) :
    weightedSum (labelTerms m) (fun q => alternatingWeight origin (q+d)) =
      if m = 0 then alternatingWeight origin d else 0 := by
  cases m with
  | zero => simp [labelTerms, weightedSum]
  | succ m =>
    rw [labelTerms, weightedSum_append, weightedSum_shift, weightedSum_shift]
    simp only [Int.one_mul, Nat.succ_ne_zero, ite_false]
    induction labelTerms m with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨e,a⟩ := x
      simp only [weightedSum, List.map_cons, List.sum_cons] at ih ⊢
      have flip : alternatingWeight origin (e + 1 + d) = -alternatingWeight origin (e + -1 + d) := by
        rw [show e + 1 + d = e+d+1 by omega, show e + -1 + d = e+d-1 by omega, alternatingWeight_shift]
      rw [flip, Int.mul_neg]
      omega

private def subsetTerms (f : List α → Polynomial) : List α → Polynomial
  | [] => f []
  | x :: xs => subsetTerms f xs ++ subsetTerms (fun ys => f (x :: ys)) xs

private theorem coefficient_subsetTerms (f : List α → Polynomial) (xs : List α) (q : Int) :
    coefficient (subsetTerms f xs) q = sumOverSubsets (fun ys => coefficient (f ys) q) xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [subsetTerms, sumOverSubsets, coefficient_append, ih]

private theorem weightedSum_subsetTerms (f : List α → Polynomial) (xs : List α) (w : Int → Int) :
    weightedSum (subsetTerms f xs) w = sumOverSubsets (fun ys => weightedSum (f ys) w) xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [subsetTerms, sumOverSubsets, weightedSum_append, ih]

private noncomputable def conflictTerms (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length)) : Polynomial :=
  let size := left.length + right.length
  let height := if base then b.word.length - size else size
  let free := size - 2 * cornerConflictRank b base left right
  shiftTerms (labelTerms free) (quantumShift b.word height) (paritySign (homologicalDegree b.word height))

private theorem coefficient_conflictTerms (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length)) (q : Int) :
    coefficient (conflictTerms b base left right) q = cornerConflictRankWeight b base q 1 left right := by
  simp only [conflictTerms, coefficient_shiftTerms, coefficient_labelTerms, cornerConflictRankWeight, List.length_append]
  congr 2
  omega

private theorem paritySign_neg' (i : Int) : paritySign (-i) = paritySign i := by
  unfold paritySign
  by_cases even : i % 2 = 0
  · have negEven : (-i) % 2 = 0 := by omega
    simp [even, negEven]
  · simp [even]

private theorem paritySign_double (i : Int) : paritySign (2*i) = 1 := by
  unfold paritySign
  rw [ite_eq_left (by omega)]

/-- A selection contributes to the alternating evaluation precisely
when its number of switches is twice the rank of the conflict matrix. -/
noncomputable def conflictDeterminantWeight (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length)) : Int :=
  let rank := cornerConflictRank b base left right
  if left.length + right.length = 2 * rank then paritySign (rank : Int) else 0

private theorem weightedSum_conflictTerms (b : Braid) (base : Bool)
    (left right : List (Fin b.word.length)) (short : left.length + right.length ≤ b.word.length)
    (valid : 2 * cornerConflictRank b base left right ≤ left.length + right.length) :
    weightedSum (conflictTerms b base left right)
      (alternatingWeight (quantumShift b.word (if base then b.word.length else 0))) =
      cornerSign b base * conflictDeterminantWeight b base left right := by
  let rank := cornerConflictRank b base left right
  let size := left.length + right.length
  change 2 * rank ≤ size at valid
  rw [conflictTerms, weightedSum_shift, weightedSum_labelTerms]
  change paritySign (homologicalDegree b.word (if base then b.word.length - size else size)) *
    (if size - 2*rank = 0 then alternatingWeight (quantumShift b.word (if base then b.word.length else 0))
      (quantumShift b.word (if base then b.word.length - size else size)) else 0) =
    cornerSign b base * (if size = 2*rank then paritySign (rank : Int) else 0)
  by_cases exactSize : size = 2*rank
  · have hom : homologicalDegree b.word (if base then b.word.length - size else size) =
        homologicalDegree b.word (if base then b.word.length else 0) +
          (if base then -(2*(rank : Int)) else 2*(rank : Int)) := by
      cases base <;> simp only [homologicalDegree, Bool.false_eq_true, ite_false, ite_true] <;> omega
    have q : quantumShift b.word (if base then b.word.length - size else size) -
        quantumShift b.word (if base then b.word.length else 0) =
          (if base then -(2*(rank : Int)) else 2*(rank : Int)) := by
      unfold quantumShift
      rw [hom]
      omega
    rw [ite_eq_left (show size - 2*rank = 0 by omega), ite_eq_left exactSize, hom, paritySign_add,
      alternatingWeight, q, cornerSign]
    cases base <;> simp [paritySign_double, paritySign_neg',
      show -(2*(rank : Int)) / 2 = -(rank : Int) by omega]
  · have nonzero : size - 2*rank ≠ 0 := by omega
    simp [exactSize, nonzero]

/-- At a one-circle corner of a unit-Jones knot, the signed count of
switch sets returning to one circle is a unit integer. -/
theorem unit_conflict_determinant (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient) :
    let value := sumOverSubsets (fun left => sumOverSubsets (conflictDeterminantWeight b base left)
      (cornerLoopSide b base (!side))) (cornerLoopSide b base side)
    value = 1 ∨ value = -1 := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  let origin := quantumShift b.word (if base then b.word.length else 0)
  let p := subsetTerms (fun a => subsetTerms (conflictTerms b base a) right) left
  have one := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have coeff : coefficient p = coefficient [(0,1)] := by
    funext q
    rw [show coefficient [(0,1)] q = oneCoefficient q by simp [coefficient, oneCoefficient]]
    rw [← (jonesCoefficient_eq_one_iff b).mp unit, euler_eq_corner_conflict_rank_sum b base side q allLoops, one]
    unfold p
    rw [coefficient_subsetTerms]
    apply subsetSum_congr_sublist left
    intro a _
    rw [coefficient_subsetTerms]
    apply subsetSum_congr_sublist right
    intro c _
    exact coefficient_conflictTerms b base a c q
  have value := weightedSum_congr coeff (alternatingWeight origin)
  let result := sumOverSubsets (fun a => sumOverSubsets (conflictDeterminantWeight b base a) right) left
  have evaluated : weightedSum p (alternatingWeight origin) = cornerSign b base * result := by
    unfold p result
    rw [weightedSum_subsetTerms, ← subsetSum_mul]
    apply subsetSum_congr_sublist left
    intro a la
    rw [weightedSum_subsetTerms, ← subsetSum_mul]
    apply subsetSum_congr_sublist right
    intro c rc
    have part := all_loops_side_partition b base side allLoops
    have partLen := part.length_eq
    simp only [List.length_append, List.length_finRange] at partLen
    change left.length + right.length = b.word.length at partLen
    have nd := ((la.append rc).nodup (part.nodup_iff.mpr (List.nodup_finRange _)))
    have compare := corner_loop_switch_count_eq_conflict_rank b base side a c nd
      (fun i h => mem_cornerLoopSide.mp (la.subset h)) (fun i h => mem_cornerLoopSide.mp (rc.subset h))
    have positive := componentCount_positive (rows b.word (switchedCode base (a ++ c)))
    rw [one, List.length_append] at compare
    have aBound := la.length_le
    have cBound := rc.length_le
    exact weightedSum_conflictTerms b base a c (by omega) (by omega)
  rw [evaluated] at value
  simp only [weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.add_zero, Int.one_mul] at value
  change result = 1 ∨ result = -1
  unfold cornerSign alternatingWeight paritySign at value
  split at value <;> split at value <;> omega

end Jones.Khovanov.Adequacy
