import Proofs.SplitConflictRankTwoEuler

/-! Sum over type multiplicities rather than over individual crossings. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

/-- The binomial coefficient counting subsets of the indicated size. -/
def subsetChoose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => subsetChoose n (k + 1) + subsetChoose n k

private theorem subsetChoose_zero (n : Nat) : subsetChoose n 0 = 1 := by cases n <;> rfl

private theorem subsetChoose_zero_outside {n k : Nat} (outside : n < k) : subsetChoose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [subsetChoose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [subsetChoose, ih (by omega), ih (by omega)]; rfl

private theorem sum_map_pair_add (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem subsetSum_replicate (x : α) (n : Nat) (f : List α → Int) :
    sumOverSubsets f (List.replicate n x) =
      ((List.range (n + 1)).map fun k => subsetChoose n k * f (List.replicate k x)).sum := by
  induction n generalizing f with
  | zero => simp [sumOverSubsets, subsetChoose]
  | succ n ih =>
    rw [List.replicate_succ, sumOverSubsets, ih f, ih (fun xs => f (x :: xs))]
    have splitRange :
        ((List.range (n + 1)).map fun k => subsetChoose n k * f (List.replicate k x)).sum =
          f [] + ((List.range (n + 1)).map fun k => subsetChoose n (k + 1) * f (List.replicate (k + 1) x)).sum := by
      calc
        _ = ((List.range (n + 1 + 1)).map fun k => subsetChoose n k * f (List.replicate k x)).sum := by
          rw [List.range_succ (n := n + 1), List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, subsetChoose_zero_outside (show n < n + 1 by omega), Int.zero_mul, Int.add_zero, Int.add_zero]
        _ = _ := by
          rw [List.range_succ_eq_map (n := n + 1), List.map_cons, List.sum_cons, List.map_map, subsetChoose_zero, Int.one_mul]
          rfl
    rw [splitRange, List.range_succ_eq_map (n := n + 1), List.map_cons, List.sum_cons, List.map_map,
      subsetChoose_zero, Int.one_mul]
    have merge : ((List.range (n + 1)).map fun k => subsetChoose n (k + 1) * f (List.replicate (k + 1) x)).sum +
        ((List.range (n + 1)).map fun k => subsetChoose n k * f (x :: List.replicate k x)).sum =
        ((List.range (n + 1)).map fun k => subsetChoose (n + 1) (k + 1) * f (List.replicate (k + 1) x)).sum := by
      rw [← sum_map_pair_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro k _
      rw [List.replicate_succ, subsetChoose, Int.add_mul]
    rw [Int.add_assoc, merge]
    rfl

/-- For each type, retain between zero and its full multiplicity
and weight the choice by the corresponding binomial coefficient. -/
def sumOverTypeCounts (count : α → Nat) (f : List α → Int) : List α → Int
  | [] => f []
  | x :: types =>
    ((List.range (count x + 1)).map fun k => subsetChoose (count x) k *
      sumOverTypeCounts count (fun rest => f (List.replicate k x ++ rest)) types).sum

private theorem subsetSum_flatMap_replicate (types : List α) (count : α → Nat) (f : List α → Int) :
    sumOverSubsets f (types.flatMap fun x => List.replicate (count x) x) = sumOverTypeCounts count f types := by
  induction types generalizing f with
  | nil => rfl
  | cons x types ih =>
    rw [List.flatMap_cons, subsetSum_append, subsetSum_replicate, sumOverTypeCounts]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    rw [ih]

private def binaryPairTypes : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

private theorem binaryPair_grouped_perm (xs : List (Bool × Bool)) :
    (binaryPairTypes.flatMap fun p => List.replicate (xs.count p) p).Perm xs := by
  apply List.perm_iff_count.mpr
  rintro ⟨a, b⟩
  cases a <;> cases b <;>
    simp [binaryPairTypes, List.count_append, List.count_replicate]

theorem subsetSum_binaryPairs_eq_type_counts (xs : List (Bool × Bool)) (f : List (Bool × Bool) → Int)
    (invariant : ∀ {xs ys}, xs.Perm ys → f xs = f ys) :
    sumOverSubsets f xs = sumOverTypeCounts (fun p => xs.count p) f binaryPairTypes := by
  rw [← subsetSum_perm (binaryPair_grouped_perm xs) _ invariant, subsetSum_flatMap_replicate]

/-- Sum a weight over the eight multiplicities for the two lists of pairs. -/
def sumOverBinaryPairCounts (left right : (Bool × Bool) → Nat) (f : List (Bool × Bool) → List (Bool × Bool) → Int) : Int :=
  sumOverTypeCounts left (fun rows => sumOverTypeCounts right (f rows) binaryPairTypes) binaryPairTypes

/-- A rank-two all-loop corner needs just four type multiplicities on
each side to compute the Euler sum. -/
theorem euler_eq_binaryPair_counts_of_rank_two (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2) :
    ∃ row column : Fin b.word.length → Bool × Bool, ∀ q : Int,
      reducedChainEulerCoefficient b q = sumOverBinaryPairCounts
        (fun p => ((cornerLoopSide b base side).map row).count p)
        (fun p => ((cornerLoopSide b base (!side)).map column).count p) (binaryPairEulerWeight b base q) := by
  obtain ⟨row, column, euler⟩ := euler_eq_binaryPair_rank_sum_of_rank_two b knot base side allLoops rank
  refine ⟨row, column, fun q => ?_⟩
  rw [euler q, sumOverBinaryPairCounts]
  let left := (cornerLoopSide b base side).map row
  let right := (cornerLoopSide b base (!side)).map column
  let weight := binaryPairEulerWeight b base q
  have stable {a a' c c' : List (Bool × Bool)} (l : a.Perm a') (r : c.Perm c') : weight a c = weight a' c' := by
    simp only [weight, binaryPairEulerWeight, List.length_append, l.length_eq, r.length_eq, binaryPairConflictRank_perm l r]
  change sumOverSubsets (fun picked => sumOverSubsets (weight picked) right) left = _
  have leftStable {a a' : List (Bool × Bool)} (perm : a.Perm a') :
      sumOverSubsets (weight a) right = sumOverSubsets (weight a') right :=
    subsetSum_congr right fun c _ => stable perm (List.Perm.refl c)
  rw [subsetSum_binaryPairs_eq_type_counts left _ leftStable]
  congr 1
  funext picked
  exact subsetSum_binaryPairs_eq_type_counts right _ (fun h => stable (List.Perm.refl picked) h)

end Jones.Khovanov.Adequacy
