import Proofs.AllLoopFarCoefficient
import Proofs.AllLoopRankTwoNormalForm

/-! Calculate the far inward coefficient in the exceptional rank-two paths. -/

namespace Jones.Khovanov.Adequacy

private theorem rank_replicate_right (ls rs : List (Bool × Bool)) (t : Bool × Bool) (k : Nat) (pos : 0 < k) :
    binaryPairConflictRank ls (List.replicate k t ++ rs) = binaryPairConflictRank ls (t :: rs) := by
  apply binaryPairConflictRank_eq_of_support (fun _ => Iff.rfl)
  intro x
  simp [List.mem_append, List.mem_replicate, Nat.ne_of_gt pos]

private theorem rank_replicate_left (ls rs : List (Bool × Bool)) (t : Bool × Bool) (k : Nat) (pos : 0 < k) :
    binaryPairConflictRank (List.replicate k t ++ ls) rs = binaryPairConflictRank (t :: ls) rs := by
  apply binaryPairConflictRank_eq_of_support _ (fun _ => Iff.rfl)
  intro x
  simp [List.mem_append, List.mem_replicate, Nat.ne_of_gt pos]

private theorem fixed_selection_weight (m k fixed kept rank : Nat)
    (bound : k ≤ m) (short : kept ≤ fixed) (valid : 2*rank ≤ k+kept)
    (near : 2 ≤ m-k+(fixed-kept)+rank) :
    farSelectionWeight (m+fixed) (k+kept) rank =
      paritySign ((m-k+(fixed-kept) : Nat) : Int) *
        (if m-k+(fixed-kept)+rank = 3 then 1
          else if m-k+(fixed-kept)+rank = 2 then ((k+kept-2*rank : Nat) : Int) else 0) := by
  rw [farSelectionWeight_near_end _ _ _ (by omega) valid (by omega),
    show m + fixed - (k + kept) = m-k+(fixed-kept) by omega]

private theorem zero_when_no_repeated_type (m : Nat) (ls rs : List (Bool × Bool)) (large : 4 ≤ m) :
    sumOverSubsets (fun as => sumOverSubsets (fun cs =>
      farSelectionWeight (m+(ls.length+rs.length)) (as.length+cs.length) (binaryPairConflictRank as cs)) rs) ls = 0 := by
  rw [← subsetSum_zero ls]
  apply subsetSum_congr_sublist ls
  intro as subA
  rw [← subsetSum_zero rs]
  apply subsetSum_congr_sublist rs
  intro cs subC
  have ha := subA.length_le
  have hc := subC.length_le
  obtain ⟨leA,leC⟩ := binaryPairConflictRank_le_length as cs
  exact farSelectionWeight_zero _ _ _ (by omega) (by omega) (by omega)

private theorem full_subset_weight (xs : List α) :
    sumOverSubsets (fun picked => if picked.length = xs.length then 1 else 0) xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumOverSubsets]
    have incomplete : sumOverSubsets (fun picked => if picked.length = (x::xs).length then 1 else 0) xs = 0 := by
      calc
        _ = sumOverSubsets (fun _ => 0) xs := by
          apply subsetSum_congr_sublist xs
          intro picked sub
          have off : picked.length ≠ (x::xs).length := by have := sub.length_le; simp; omega
          exact ite_eq_right off
        _ = 0 := subsetSum_zero xs
    rw [incomplete, Int.zero_add]
    simpa only [List.length_cons, Nat.succ.injEq] using ih

private theorem subsetSum_swap (xs : List α) (ys : List β) (f : List α → List β → Int) :
    sumOverSubsets (fun a => sumOverSubsets (f a) ys) xs =
      sumOverSubsets (fun b => sumOverSubsets (fun a => f a b) xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    rw [sumOverSubsets, ih f, ih (fun al => f (a :: al)), ← subsetSum_add]
    rfl

private theorem first_path_fixed (m k : Nat) (large : 8 ≤ m) (bound : k ≤ m) :
    sumOverSubsets (fun ls => sumOverSubsets (fun rs =>
      farSelectionWeight (m+3) (k+(ls.length+rs.length))
        (binaryPairConflictRank ls (List.replicate k (false,true) ++ rs))) [(true,true)]) [(true,false),(false,true)] =
      if k = m then 1 else 0 := by
  by_cases zero : k = 0
  · subst k
    simpa only [List.replicate_zero, List.nil_append, Nat.zero_add, List.length_cons, List.length_nil, Nat.reduceAdd, ite_eq_right (show 0 ≠ m by omega)] using
      zero_when_no_repeated_type m [(true,false),(false,true)] [(true,true)] (by omega)
  have pos : 0 < k := by omega
  simp only [rank_replicate_right _ _ _ _ pos, sumOverSubsets, List.length_cons, List.length_nil]
  simp [binaryPairConflictRank, binaryPairsSpanTwo, binaryPairDot, binaryPairDet]
  have w00 := fixed_selection_weight m k 3 0 0 bound (by decide) (by omega) (by omega)
  have w10 := fixed_selection_weight m k 3 1 0 bound (by decide) (by omega) (by omega)
  have w11 := fixed_selection_weight m k 3 1 1 bound (by decide) (by omega) (by omega)
  have w21 := fixed_selection_weight m k 3 2 1 bound (by decide) (by omega) (by omega)
  have w32 := fixed_selection_weight m k 3 3 2 bound (by decide) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.add_zero] at w00 w10 w11 w21 w32
  rw [w00,w10,w11,w21,w32]
  by_cases full : k = m
  · subst m
    simp [paritySign]
    omega
  · by_cases almost : m-k = 1
    · simp [full, almost, paritySign] <;> omega
    · have off : m-k ≠ 0 := by omega
      simp (disch := omega) [full, almost, off, paritySign]

private theorem second_path_fixed (m k : Nat) (large : 8 ≤ m) (bound : k ≤ m) :
    sumOverSubsets (fun ls => sumOverSubsets (fun rs =>
      farSelectionWeight (m+5) (k+(ls.length+rs.length))
        (binaryPairConflictRank (List.replicate k (false,true) ++ ls) rs)) [(false,true),(false,true),(true,true),(true,true)]) [(true,false)] =
      if k = m then 1 else 0 := by
  by_cases zero : k = 0
  · subst k
    simpa only [List.replicate_zero, List.nil_append, Nat.zero_add, List.length_cons, List.length_nil, Nat.reduceAdd,
      ite_eq_right (show 0 ≠ m by omega)] using
      zero_when_no_repeated_type m [(true,false)] [(false,true),(false,true),(true,true),(true,true)] (by omega)
  have pos : 0 < k := by omega
  simp only [rank_replicate_left _ _ _ _ pos, sumOverSubsets, List.length_cons, List.length_nil]
  simp [binaryPairConflictRank, binaryPairsSpanTwo, binaryPairDot, binaryPairDet]
  have w00 := fixed_selection_weight m k 5 0 0 bound (by decide) (by omega) (by omega)
  have w10 := fixed_selection_weight m k 5 1 0 bound (by decide) (by omega) (by omega)
  have w11 := fixed_selection_weight m k 5 1 1 bound (by decide) (by omega) (by omega)
  have w21 := fixed_selection_weight m k 5 2 1 bound (by decide) (by omega) (by omega)
  have w31 := fixed_selection_weight m k 5 3 1 bound (by decide) (by omega) (by omega)
  have w41 := fixed_selection_weight m k 5 4 1 bound (by decide) (by omega) (by omega)
  have w32 := fixed_selection_weight m k 5 3 2 bound (by decide) (by omega) (by omega)
  have w42 := fixed_selection_weight m k 5 4 2 bound (by decide) (by omega) (by omega)
  have w52 := fixed_selection_weight m k 5 5 2 bound (by decide) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.add_zero] at w00 w10 w11 w21 w31 w41 w32 w42 w52
  rw [w00, w10, w11, w21, w31, w41, w32, w42, w52]
  by_cases full : k = m
  · subst m
    simp [paritySign]
    omega
  · by_cases almost : m-k = 1
    · simp [full, almost, paritySign] <;> omega
    · have off : m-k ≠ 0 := by omega
      simp (disch := omega) [full, almost, off, paritySign]

private theorem third_path_fixed (m k : Nat) (large : 8 ≤ m) (bound : k ≤ m) :
    sumOverSubsets (fun ls => sumOverSubsets (fun rs =>
      farSelectionWeight (m+4) (k+(ls.length+rs.length))
        (binaryPairConflictRank ls (List.replicate k (true,true) ++ rs))) [(false,true),(false,true)]) [(true,false),(false,true)] =
      if k = m then 1 else 0 := by
  by_cases zero : k = 0
  · subst k
    simpa only [List.replicate_zero, List.nil_append, Nat.zero_add, List.length_cons, List.length_nil, Nat.reduceAdd,
      ite_eq_right (show 0 ≠ m by omega)] using
      zero_when_no_repeated_type m [(true,false),(false,true)] [(false,true),(false,true)] (by omega)
  have pos : 0 < k := by omega
  simp only [rank_replicate_right _ _ _ _ pos, sumOverSubsets, List.length_cons, List.length_nil]
  simp [binaryPairConflictRank, binaryPairsSpanTwo, binaryPairDot, binaryPairDet]
  have w00 := fixed_selection_weight m k 4 0 0 bound (by decide) (by omega) (by omega)
  have w10 := fixed_selection_weight m k 4 1 0 bound (by decide) (by omega) (by omega)
  have w20 := fixed_selection_weight m k 4 2 0 bound (by decide) (by omega) (by omega)
  have w11 := fixed_selection_weight m k 4 1 1 bound (by decide) (by omega) (by omega)
  have w21 := fixed_selection_weight m k 4 2 1 bound (by decide) (by omega) (by omega)
  have w31 := fixed_selection_weight m k 4 3 1 bound (by decide) (by omega) (by omega)
  have w32 := fixed_selection_weight m k 4 3 2 bound (by decide) (by omega) (by omega)
  have w42 := fixed_selection_weight m k 4 4 2 bound (by decide) (by omega) (by omega)
  simp only [Nat.reduceSub, Nat.add_zero] at w00 w10 w20 w11 w21 w31 w32 w42
  rw [w00, w10, w20, w11, w21, w31, w32, w42]
  by_cases full : k = m
  · subst m
    simp [paritySign]
    omega
  · by_cases almost : m-k = 1
    · simp [full, almost, paritySign] <;> omega
    · have off : m-k ≠ 0 := by omega
      simp (disch := omega) [full, almost, off, paritySign]

private theorem sum_replicated_full_only (m : Nat) (type : α) (f : List α → Int)
    (value : ∀ k ≤ m, f (List.replicate k type) = if k = m then 1 else 0) :
    sumOverSubsets f (List.replicate m type) = 1 := by
  calc
    _ = sumOverSubsets (fun picked => if picked.length = (List.replicate m type).length then 1 else 0)
          (List.replicate m type) := by
      apply subsetSum_congr_sublist
      intro picked sub
      have form : picked = List.replicate picked.length type :=
        List.eq_replicate_of_mem (fun x hx => List.eq_of_mem_replicate (sub.subset hx))
      have bound := sub.length_le
      rw [List.length_replicate] at bound
      exact (congrArg f form).trans (by simpa only [List.length_replicate] using value picked.length bound)
    _ = 1 := full_subset_weight _

private theorem first_path_far_sum (m : Nat) (large : 8 ≤ m) :
    binaryFarSum [(true,false),(false,true)] (List.replicate m (false,true) ++ [(true,true)]) = 1 := by
  unfold binaryFarSum
  simp only [subsetSum_append, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  rw [subsetSum_swap]
  apply sum_replicated_full_only
  intro k bound
  simpa only [List.length_append, List.length_replicate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add] using first_path_fixed m k large bound

private theorem second_path_far_sum (m : Nat) (large : 8 ≤ m) :
    binaryFarSum (List.replicate m (false,true) ++ [(true,false)])
      [(false,true),(false,true),(true,true),(true,true)] = 1 := by
  unfold binaryFarSum
  simp only [subsetSum_append, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  apply sum_replicated_full_only
  intro k bound
  simpa only [List.length_append, List.length_replicate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add] using second_path_fixed m k large bound

private theorem third_path_far_sum (m : Nat) (large : 8 ≤ m) :
    binaryFarSum [(true,false),(false,true)] (List.replicate m (true,true) ++ [(false,true),(false,true)]) = 1 := by
  unfold binaryFarSum
  simp only [subsetSum_append, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  rw [subsetSum_swap]
  apply sum_replicated_full_only
  intro k bound
  simpa only [List.length_append, List.length_replicate, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add] using third_path_fixed m k large bound

private theorem binaryFarSum_path_family (n c d : Nat) (long : 12 < 1+n+c+d)
    (family : fourTypePathSingletonFamilies n c d) :
    binaryFarSum ((true,false) :: List.replicate n (false,true))
      (List.replicate c (false,true) ++ List.replicate d (true,true)) = 1 := by
  rcases family with first | second | third
  · obtain ⟨rfl,rfl⟩ := first
    exact first_path_far_sum c (by omega)
  · obtain ⟨rfl,rfl⟩ := second
    have move : (((true,false) :: List.replicate n (false,true)) : List (Bool × Bool)).Perm
        (List.replicate n (false,true) ++ [(true,false)]) := List.perm_append_comm (l₁ := [(true,false)])
    rw [binaryFarSum_perm move (List.Perm.refl _)]
    exact second_path_far_sum n (by omega)
  · obtain ⟨rfl,rfl⟩ := third
    have move : (List.replicate 2 (false,true) ++ List.replicate d (true,true)).Perm
        (List.replicate d (true,true) ++ List.replicate 2 (false,true)) := List.perm_append_comm
    rw [binaryFarSum_perm (List.Perm.refl _) move]
    exact third_path_far_sum d (by omega)

private theorem far_nonzero_of_left_singleton (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) (long : 12 < b.word.length)
    (row col : Fin b.word.length → Bool × Bool) (n c d : Nat)
    (left : ((cornerLoopSide b base side).map row).Perm ((true,false) :: List.replicate n (false,true)))
    (right : ((cornerLoopSide b base (!side)).map col).Perm
      (List.replicate c (false,true) ++ List.replicate d (true,true)))
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (col j))
    (family : fourTypePathSingletonFamilies n c d) :
    reducedChainEulerCoefficient b
      (cornerQuantum b base + (if base then -(2*((b.word.length : Int)-3)) else 2*((b.word.length : Int)-3))) ≠ 0 := by
  have length := (all_loops_side_partition b base side allLoops).length_eq
  have leftSize := left.length_eq
  have rightSize := right.length_eq
  simp only [List.length_map, List.length_append, List.length_finRange, List.length_cons, List.length_replicate]
    at length leftSize rightSize
  rw [far_coefficient_eq_binaryFarSum b knot base side allLoops row col entries, binaryFarSum_perm left right,
    binaryFarSum_path_family n c d (by omega) family, Int.mul_one]
  have sign (i : Int) : paritySign i ≠ 0 := by
    unfold paritySign
    split <;> decide
  exact Int.mul_ne_zero (sign _) (sign _)

/-- Each of the remaining rank-two path families has a nonzero far
inward coefficient. Reversing the path exchanges its two sides. -/
theorem far_coefficient_nonzero_of_four_type_path_family (b : Braid) (knot : IsKnot b) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) (long : 12 < b.word.length)
    (path : HasFourTypePathFamily b base) :
    reducedChainEulerCoefficient b
      (cornerQuantum b base + (if base then -(2*((b.word.length : Int)-3)) else 2*((b.word.length : Int)-3))) ≠ 0 := by
  obtain ⟨side,row,col,a,n,c,d,_,_,_,_,left,right,entries,leftFamily | rightFamily⟩ := path
  · obtain ⟨rfl, _, family⟩ := leftFamily
    exact far_nonzero_of_left_singleton b knot base side allLoops long row col n c d left right entries family
  · obtain ⟨rfl, _, family⟩ := rightFamily
    let rowTransform (x : Bool × Bool) : Bool × Bool := if x = (false,true) then (true,false) else (false,true)
    let colTransform (x : Bool × Bool) : Bool × Bool := if x = (true,false) then (false,true) else (true,true)
    let row' := rowTransform ∘ col
    let col' := colTransform ∘ row
    have left' : ((cornerLoopSide b base (!side)).map row').Perm ((true,false) :: List.replicate d (false,true)) := by
      simpa [row', rowTransform, List.map_map, List.map_append, List.map_replicate] using right.map rowTransform
    have right' : ((cornerLoopSide b base (!(!side))).map col').Perm
        (List.replicate a (false,true) ++ List.replicate n (true,true)) := by
      simpa [col', colTransform, List.map_map, List.map_append, List.map_replicate] using left.map colTransform
    have reversed (j) (hj : j ∈ cornerLoopSide b base (!side)) (i) (hi : i ∈ cornerLoopSide b base (!(!side))) :
        cornerConflictEntry b base j i = binaryPairDot (row' j) (col' i) := by
      rw [Bool.not_not] at hi
      have typesL := left.mem_iff.mp (List.mem_map_of_mem hi)
      have typesR := right.mem_iff.mp (List.mem_map_of_mem hj)
      have rp : row i = (true,false) ∨ row i = (false,true) :=
        (List.mem_append.mp typesL).imp List.eq_of_mem_replicate List.eq_of_mem_replicate
      have cp : col j = (false,true) ∨ col j = (true,true) :=
        (List.mem_append.mp typesR).imp List.eq_of_mem_replicate List.eq_of_mem_replicate
      rw [cornerConflictEntry_symm, entries i hi j hj]
      rcases rp with l | l <;> rcases cp with r | r <;>
        simp [row', col', rowTransform, colTransform, Function.comp_def, l, r, binaryPairDot]
    exact far_nonzero_of_left_singleton b knot base (!side) allLoops long row' col' d a n left' right' reversed family

/-- Jones detects the unknot in the rank-two repeated-generator
all-loop case. -/
theorem detects_of_all_loop_rank_two_repeated (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  by_cases short : b.word.length ≤ 12
  · exact TwelveCrossing.detects_for_word_length_le_twelve b short knot unit
  · apply Classical.byContradiction
    intro nontrivial
    have path := rank_two_counterexample_has_four_type_path_family b knot base side allLoops multiple rank unit nontrivial
    have far := far_coefficient_nonzero_of_four_type_path_family b knot base allLoops (Nat.lt_of_not_ge short) path
    exact nontrivial (detects_of_all_loop_rank_two_of_far_coefficient b knot base side allLoops multiple rank unit far)

end Jones.Khovanov.Adequacy
