import Proofs.SignedSubsetMoments

/-! Compute the first inward coefficient using signed rank and size moments. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

private abbrev TaggedPair := Bool × (Bool × Bool)

private def leftPair (x : Bool × Bool) : TaggedPair := (false, x)
private def rightPair (x : Bool × Bool) : TaggedPair := (true, x)

private def taggedSide (side : Bool) (xs : List TaggedPair) : List (Bool × Bool) :=
  (xs.filter fun x => x.1 == side).map Prod.snd

private theorem mem_taggedSide (side : Bool) (xs : List TaggedPair) (p : Bool × Bool) :
    p ∈ taggedSide side xs ↔ (side, p) ∈ xs := by
  simp only [taggedSide, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨b, q⟩, ⟨mem, rfl⟩, rfl⟩
    exact mem
  · exact fun h => ⟨(side, p), ⟨h, rfl⟩, rfl⟩

private def taggedConflictRank (xs : List TaggedPair) : Nat :=
  binaryPairConflictRank (taggedSide false xs) (taggedSide true xs)

private theorem taggedConflictRank_eq_of_support {xs ys : List TaggedPair} (support : ∀ x, x ∈ xs ↔ x ∈ ys) :
    taggedConflictRank xs = taggedConflictRank ys := by
  apply binaryPairConflictRank_eq_of_support <;> intro p <;> simp only [mem_taggedSide, support]

private theorem taggedConflictRank_append (left right : List (Bool × Bool)) :
    taggedConflictRank (left.map leftPair ++ right.map rightPair) = binaryPairConflictRank left right := by
  have none (xs : List (Bool × Bool)) : xs.filter (fun _ => false) = [] := by simp
  have all (xs : List (Bool × Bool)) : xs.filter (fun _ => true) = xs :=
    List.filter_eq_self.mpr fun _ _ => rfl
  have leftEq : taggedSide false (left.map leftPair ++ right.map rightPair) = left := by
    simp [taggedSide, leftPair, rightPair, List.filter_append, List.filter_map, List.map_map, Function.comp_def]
    rw [all, none, List.append_nil]
  have rightEq : taggedSide true (left.map leftPair ++ right.map rightPair) = right := by
    simp [taggedSide, leftPair, rightPair, List.filter_append, List.filter_map, List.map_map, Function.comp_def]
    rw [none, all, List.nil_append]
  unfold taggedConflictRank
  rw [leftEq, rightEq]

private def oneMerge (xs : List TaggedPair) : Int := if taggedConflictRank xs = 1 then 1 else 0
private def noMerge (xs : List TaggedPair) : Int := if taggedConflictRank xs = 0 then 1 else 0

/-- The first inward coefficient of a binary-pair graph from a one-circle
corner, with the normalization sign omitted. -/
def binaryPairSecondSum (left right : List (Bool × Bool)) : Int :=
  signedSubsetMoment oneMerge noMerge (left.map leftPair ++ right.map rightPair)

private theorem cornerSecondWeight_eq_conflict_rank (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (oneCircle : componentCount (cornerRows b.word base) = 1) :
    cornerSecondWeight b base (left ++ right) = paritySign ((left ++ right).length : Int) *
      ((if cornerConflictRank b base left right = 1 then 1 else 0) +
        ((left ++ right).length : Int) * (if cornerConflictRank b base left right = 0 then 1 else 0)) := by
  have count := corner_loop_switch_count_eq_conflict_rank b base side left right nd leftSide rightSide
  have zero : CornerIndependent b base (left ++ right) ↔ cornerConflictRank b base left right = 0 := by
    rw [← maximal_switches_iff_independent nd]
    unfold MaximalSwitches
    omega
  have one : CornerSingleMerge b base (left ++ right) ↔ cornerConflictRank b base left right = 1 := by
    rw [cornerSingleMerge_iff_count b base _ nd]
    omega
  unfold cornerSecondWeight
  rw [zero, one, oneCircle]
  by_cases z : cornerConflictRank b base left right = 0 <;> by_cases o : cornerConflictRank b base left right = 1 <;>
    simp [z, o] at *

/-- After summing out isolated crossings, the second coefficient of a
rank-two core is the signed count of one-merge selections plus the signed
size moment of selections with no merges. -/
theorem shifted_second_eq_binaryPairSecondSum (b : Braid) (knot : IsKnot b) (base side : Bool)
    (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (row column : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ left, ∀ j ∈ right, cornerConflictEntry b base i j = binaryPairDot (row i) (column j)) :
    let shift : Int := (if base then 2 else -2) * removed.length
    reducedChainEulerCoefficient b (secondQuantum b base - shift) =
      (paritySign (removed.length : Int) * cornerSign b base) * binaryPairSecondSum (left.map row) (right.map column) := by
  let core := left ++ right
  let shift : Int := (if base then 2 else -2) * removed.length
  have loops (j) (hj : j ∈ core) : CornerLoop b base j :=
    (List.mem_append.mp hj).elim (fun h => (leftSide j h).1) (fun h => (rightSide j h).1)
  have allLoops (j) : CornerLoop b base j := (List.mem_append.mp (partition.mem_iff.mpr (List.mem_finRange j))).elim
    (fun h => (isolated j h).1) (loops j)
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have nd := (List.sublist_append_right removed core).nodup (partition.nodup_iff.mpr (List.nodup_finRange _))
  have second : sumOverSubsets (fun chosen => cubeEulerTerm b.word (secondQuantum b base) (switchedCode base chosen)) core =
      cornerSign b base * sumOverSubsets (cornerSecondWeight b base) core := by
    rw [← subsetSum_mul]
    apply subsetSum_congr_sublist core
    intro chosen sub
    rw [corner_second_term, cornerSecondWeight_perm b base (selectedCrossings_switched_perm base chosen (sub.nodup nd))]
  dsimp only
  rw [euler_eq_subset_sum_after_removing_isolated b base (secondQuantum b base - shift) removed core partition isolated loops]
  rw [show secondQuantum b base - shift + (if base then 2 else -2) * removed.length = secondQuantum b base from
      Int.sub_add_cancel _ shift, second, ← Int.mul_assoc]
  apply congrArg ((paritySign (removed.length : Int) * cornerSign b base) * ·)
  unfold core binaryPairSecondSum signedSubsetMoment signedSubsetSum
  rw [subsetSum_append, subsetSum_append, subsetSum_map, subsetSum_map]
  apply subsetSum_congr_sublist left
  intro selectedLeft subLeft
  rw [subsetSum_map, subsetSum_map]
  apply subsetSum_congr_sublist right
  intro selectedRight subRight
  have lSide (i) (hi : i ∈ selectedLeft) := leftSide i (subLeft.subset hi)
  have rSide (j) (hj : j ∈ selectedRight) := rightSide j (subRight.subset hj)
  have subND := (subLeft.append subRight).nodup nd
  have pickedEntries (i) (hi : i ∈ selectedLeft) (j) (hj : j ∈ selectedRight) :=
    entries i (subLeft.subset hi) j (subRight.subset hj)
  have upper := cornerConflictRank_le_two_of_binary_pair_factorization b base side selectedLeft selectedRight
    subND lSide rSide row column pickedEntries
  have rankEq := cornerConflictRank_eq_binaryPairConflictRank b base side selectedLeft selectedRight
    subND lSide rSide row column pickedEntries upper
  rw [cornerSecondWeight_eq_conflict_rank b base side _ _ subND lSide rSide oneCircle, rankEq]
  simp only [List.length_append, List.length_map, oneMerge, noMerge, taggedConflictRank_append]

private theorem canonical_path_representative_moment (a b c d : Bool) :
    representativeSubsetMoment oneMerge noMerge
      [(leftPair (true, false), a), (leftPair (false, true), b),
        (rightPair (false, true), c), (rightPair (true, true), d)] =
      (if a then 1 else 0) + (if c then 1 else 0) - 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem binaryPairSecondSum_path_types (a b c d : Nat) (aPos : a ≠ 0) (bPos : b ≠ 0)
    (cPos : c ≠ 0) (dPos : d ≠ 0) :
    binaryPairSecondSum (List.replicate a (true, false) ++ List.replicate b (false, true))
      (List.replicate c (false, true) ++ List.replicate d (true, true)) =
        (if a = 1 then 1 else 0) + (if c = 1 then 1 else 0) - 1 := by
  let groups := [(leftPair (true, false), a), (leftPair (false, true), b),
      (rightPair (false, true), c), (rightPair (true, true), d)]
  have eq := signedSubsetMoment_eq_representatives oneMerge noMerge groups
    (fun h => by rw [oneMerge, oneMerge, taggedConflictRank_eq_of_support h])
    (fun h => by rw [noMerge, noMerge, taggedConflictRank_eq_of_support h])
  simp only [groups, List.flatMap_cons, List.flatMap_nil, List.append_nil, momentRepresentatives,
    List.filterMap_cons, List.filterMap_nil, aPos, bPos, cPos, dPos, ite_false] at eq
  rw [binaryPairSecondSum]
  simp only [List.map_append, List.map_replicate, List.append_assoc]
  rw [eq, canonical_path_representative_moment]
  simp

private theorem map_path_side [DecidableEq α] (ends inner : List α) (nd : (ends ++ inner).Nodup)
    (e m : β) : (ends ++ inner).map (fun x => if x ∈ ends then e else m) =
      List.replicate ends.length e ++ List.replicate inner.length m := by
  rw [List.map_append]
  congr 1
  · calc
      _ = ends.map (fun _ => e) := List.map_congr_left (fun x hx => ite_eq_left hx)
      _ = _ := List.map_const'
  · calc
      _ = inner.map (fun _ => m) := List.map_congr_left (fun x hx => ite_eq_right
        (fun he => (List.nodup_append.mp nd).2.2 x he x hx rfl))
      _ = _ := List.map_const'

/-- For a four-type path, the first coefficient inward from the shifted
endpoint is the signed count of singleton endpoint types minus one. The
multiplicities of the two interior types do not enter this coefficient. -/
theorem shifted_second_of_four_type_path (b : Braid) (knot : IsKnot b) (base side : Bool)
    (removed leftEnd leftInner rightEnd rightInner : List (Fin b.word.length))
    (partition : (removed ++ ((leftEnd ++ leftInner) ++ (rightEnd ++ rightInner))).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ leftEnd ++ leftInner, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ rightEnd ++ rightInner, CornerLoop b base j ∧ crossingTag b base j = !side)
    (endsLeft : leftEnd ≠ []) (innerLeft : leftInner ≠ []) (endsRight : rightEnd ≠ []) (innerRight : rightInner ≠ [])
    (edges : ∀ i ∈ leftEnd ++ leftInner, ∀ j ∈ rightEnd ++ rightInner,
      CornerLoopConflict b base i j ↔ i ∉ leftEnd ∨ j ∉ rightEnd) :
    let shift : Int := (if base then 2 else -2) * removed.length
    reducedChainEulerCoefficient b (secondQuantum b base - shift) =
      (paritySign (removed.length : Int) * cornerSign b base) *
        ((if leftEnd.length = 1 then 1 else 0) + (if rightEnd.length = 1 then 1 else 0) - 1) := by
  let row (i : Fin b.word.length) := if i ∈ leftEnd then (true, false) else (false, true)
  let column (j : Fin b.word.length) := if j ∈ rightEnd then (false, true) else (true, true)
  have label (i) (hi : i ∈ leftEnd ++ leftInner) (j) (hj : j ∈ rightEnd ++ rightInner) :
      cornerConflictEntry b base i j = binaryPairDot (row i) (column j) := by
    rw [cornerConflictEntry, edges i hi j hj]
    by_cases inLeft : i ∈ leftEnd <;> by_cases inRight : j ∈ rightEnd <;>
      simp [row, column, inLeft, inRight, binaryPairDot]
  have coreND := (List.sublist_append_right removed ((leftEnd ++ leftInner) ++ (rightEnd ++ rightInner))).nodup
    (partition.nodup_iff.mpr (List.nodup_finRange _))
  have bothND := List.nodup_append.mp coreND
  have leftMap := map_path_side leftEnd leftInner bothND.1 (true, false) (false, true)
  have rightMap := map_path_side rightEnd rightInner bothND.2.1 (false, true) (true, true)
  change ((leftEnd ++ leftInner).map row) = _ at leftMap
  change ((rightEnd ++ rightInner).map column) = _ at rightMap
  have second := shifted_second_eq_binaryPairSecondSum b knot base side removed (leftEnd ++ leftInner)
    (rightEnd ++ rightInner) partition isolated leftSide rightSide row column label
  rw [leftMap, rightMap, binaryPairSecondSum_path_types _ _ _ _
    (Nat.ne_of_gt (List.length_pos_iff.mpr endsLeft)) (Nat.ne_of_gt (List.length_pos_iff.mpr innerLeft))
    (Nat.ne_of_gt (List.length_pos_iff.mpr endsRight)) (Nat.ne_of_gt (List.length_pos_iff.mpr innerRight))] at second
  exact second

/-- If both endpoint types are singletons or both are repeated, the
first inward coefficient survives. For unit Jones, a four-type path
then has core size congruent to one modulo three. Cores of size at most
four or seven force crossing excess at most four or six, respectively. -/
theorem excess_bounds_of_unit_four_type_path (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient)
    (removed leftEnd leftInner rightEnd rightInner : List (Fin b.word.length))
    (partition : (removed ++ ((leftEnd ++ leftInner) ++ (rightEnd ++ rightInner))).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ leftEnd ++ leftInner, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ rightEnd ++ rightInner, CornerLoop b base j ∧ crossingTag b base j = !side)
    (endsLeft : leftEnd ≠ []) (innerLeft : leftInner ≠ []) (endsRight : rightEnd ≠ []) (innerRight : rightInner ≠ [])
    (edges : ∀ i ∈ leftEnd ++ leftInner, ∀ j ∈ rightEnd ++ rightInner,
      CornerLoopConflict b base i j ↔ i ∉ leftEnd ∨ j ∉ rightEnd)
    (same : leftEnd.length = 1 ↔ rightEnd.length = 1) :
    (b.word.length - removed.length) % 3 = 1 ∧
      (b.word.length ≤ removed.length + 4 → b.word.length ≤ b.gaps + 4) ∧
      (b.word.length ≤ removed.length + 7 → b.word.length ≤ b.gaps + 6) := by
  have coefficient := shifted_second_of_four_type_path b knot base side removed leftEnd leftInner rightEnd rightInner
    partition isolated leftSide rightSide endsLeft innerLeft endsRight innerRight edges
  dsimp only at coefficient
  let shift : Int := (if base then 2 else -2) * removed.length
  have scalarNZ : ((if leftEnd.length = 1 then 1 else 0) + (if rightEnd.length = 1 then 1 else 0) - 1 : Int) ≠ 0 := by
    by_cases single : leftEnd.length = 1
    · rw [ite_eq_left single, ite_eq_left (same.mp single)]
      decide
    · rw [ite_eq_right single, ite_eq_right (fun h => single (same.mpr h))]
      decide
  have degree : secondQuantum b base = shift := by
    apply Classical.byContradiction
    intro different
    have qNZ : secondQuantum b base - shift ≠ 0 := by omega
    rw [(jonesCoefficient_eq_one_iff b).mp unit, oneCoefficient, ite_eq_right qNZ] at coefficient
    have signNZ (i : Int) : paritySign i ≠ 0 := by unfold paritySign; split <;> decide
    exact (Int.mul_ne_zero (Int.mul_ne_zero (signNZ _) (signNZ _)) scalarNZ) coefficient.symm
  have allLoops (i) : CornerLoop b base i := by
    rcases List.mem_append.mp (partition.mem_iff.mpr (List.mem_finRange i)) with hi | hc
    · exact (isolated i hi).1
    exact (List.mem_append.mp hc).elim (fun h => (leftSide i h).1) (fun h => (rightSide i h).1)
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have capDegree := cornerQuantum_of_one_circle b base oneCircle
  have capBalance : 3 * (cornerCapCrossings b base).length = b.word.length + 2 * removed.length + 2 := by
    cases base <;> simp only [shift, secondQuantum, cornerQuantum, Bool.false_eq_true, ite_false, ite_true] at degree capDegree <;> omega
  have shortRemoved := (List.sublist_append_left removed ((leftEnd ++ leftInner) ++ (rightEnd ++ rightInner))).nodup
    (partition.nodup_iff.mpr (List.nodup_finRange _))
  have reserved : removed ⊆ cornerCapCrossings b base :=
    fun i hi => isolated_corner_mem_caps b base allLoops (isolated i hi)
  have isoBound := shortRemoved.length_le_of_subset reserved
  have capBound (size : b.word.length ≤ removed.length + 7) : (cornerCapCrossings b base).length ≤ b.gaps + 2 :=
    cornerCaps_le_gaps_add_two_of_few_nonisolated_caps b base oneCircle allLoops removed shortRemoved isolated (by omega)
  have lengthEq := partition.length_eq
  simp only [List.length_append, List.length_finRange] at lengthEq
  refine ⟨by omega, ?_, ?_⟩
  · intro length
    have bound := capBound (by omega)
    omega
  · intro length
    have bound := capBound length
    omega

end Jones.Khovanov.Adequacy
