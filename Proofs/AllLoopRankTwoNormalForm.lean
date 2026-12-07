import Proofs.AllLoopRankTwoDeterminantDetection
import Proofs.AllLoopSingletonFactors
import Proofs.SplitConflictRankTwoEndpoint

/-! Normalize a rank-two all-loop conflict matrix by choosing a basis on
the side with two occupied types. -/

namespace Jones.Khovanov.Adequacy

open scoped Classical

/-- A conflict entry is unchanged when its two crossings are exchanged. -/
theorem cornerConflictEntry_symm (b : Braid) (base : Bool) (i j : Fin b.word.length) :
    cornerConflictEntry b base i j = cornerConflictEntry b base j i := by
  simp only [cornerConflictEntry, decide_eq_decide]
  exact cornerLoopConflict_symm b base i j

private theorem dot_comm (u v : Bool × Bool) : binaryPairDot u v = binaryPairDot v u := by
  unfold binaryPairDot
  rw [Bool.and_comm u.1 v.1, Bool.and_comm u.2 v.2]

private theorem transpose_entries (b : Braid) (base side : Bool) (row col : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (col j)) :
    ∀ j ∈ cornerLoopSide b base (!side), ∀ i ∈ cornerLoopSide b base (!(!side)),
      cornerConflictEntry b base j i = binaryPairDot (col j) (row i) := by
  intro j hj i hi
  rw [Bool.not_not] at hi
  rw [cornerConflictEntry_symm, entries i hi j hj, dot_comm]

private theorem rank_flip (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    cornerConflictRank b base (cornerLoopSide b base (!side)) (cornerLoopSide b base side) =
      cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) := by
  exact cornerConflictRank_transpose b base side
    ((all_loops_side_partition b base side allLoops).nodup_iff.mpr (List.nodup_finRange _))
    (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp)

/-- Each row of the conflict matrix of a repeated-generator all-loop
corner has a nonzero entry. -/
theorem conflict_row_has_entry_of_multiple (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    {i : Fin b.word.length} (hi : i ∈ cornerLoopSide b base side) :
    ∃ j ∈ cornerLoopSide b base (!side), cornerConflictEntry b base i j = true := by
  apply Classical.byContradiction
  intro absent
  have isolated : IsolatedCornerLoop b base i := by
    refine ⟨allLoops i, fun j different loop => ?_⟩
    apply Classical.byContradiction
    intro conflict
    have edge : CornerLoopConflict b base i j :=
      ⟨allLoops i, loop, different.symm, conflict⟩
    have part := all_loops_side_partition b base side allLoops
    rcases List.mem_append.mp (part.mem_iff.mpr (List.mem_finRange j)) with same | other
    · exact cornerLoopConflict_different_tags edge ((mem_cornerLoopSide.mp hi).2.trans
        (mem_cornerLoopSide.mp same).2.symm)
    · exact absent ⟨j, other, by simp [cornerConflictEntry, edge]⟩
  have once := (isolated_corner_loop_iff_generator_count_one b base allLoops i).mp isolated
  have enough := multiple b.word[i.val].index
  omega

/-- Each column of the conflict matrix of a repeated-generator all-loop
corner has a nonzero entry. -/
theorem conflict_column_has_entry_of_multiple (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    {j : Fin b.word.length} (hj : j ∈ cornerLoopSide b base (!side)) :
    ∃ i ∈ cornerLoopSide b base side, cornerConflictEntry b base i j = true := by
  obtain ⟨i, hi, edge⟩ := conflict_row_has_entry_of_multiple b base (!side) allLoops multiple hj
  rw [Bool.not_not] at hi
  exact ⟨i,hi,(cornerConflictEntry_symm b base i j).trans edge⟩

private theorem no_zero_row (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (row col : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (col j)) :
    ∀ i ∈ cornerLoopSide b base side, row i ≠ (false,false) := by
  intro i hi zero
  obtain ⟨j,hj,h⟩ := conflict_row_has_entry_of_multiple b base side allLoops multiple hi
  rw [entries i hi j hj, zero] at h
  simp [binaryPairDot] at h

private theorem no_zero_column (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (row col : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (col j)) :
    ∀ j ∈ cornerLoopSide b base (!side), col j ≠ (false,false) :=
  no_zero_row b base (!side) allLoops multiple col row (transpose_entries b base side row col entries)

private theorem regroup_types (xs : List (Bool × Bool)) (noZero : (false,false) ∉ xs) :
    xs.Perm ((List.replicate (xs.count (true,false)) (true,false) ++
      List.replicate (xs.count (false,true)) (false,true)) ++ List.replicate (xs.count (true,true)) (true,true)) := by
  apply List.perm_iff_count.mpr
  rintro ⟨a,b⟩
  cases a <;> cases b <;>
    simp [List.count_append, List.count_replicate, List.count_eq_zero.mpr noZero]

private theorem two_list_entries {xs : List α} (size : xs.length = 2) :
    ∃ a b : α, xs = [a,b] := by
  cases xs with
  | nil => simp at size
  | cons a xs =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using size)
    exact ⟨a,b,rfl⟩

private theorem normalize_two_left_types (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (row col : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (col j))
    (two : (binaryPairNonzeroSupport ((cornerLoopSide b base side).map row)).length = 2) :
    ∃ r c : Fin b.word.length → Bool × Bool, ∃ na nb : Nat, 0 < na ∧ 0 < nb ∧
      (((cornerLoopSide b base side).map r).Perm
        (List.replicate na (true,false) ++ List.replicate nb (false,true))) ∧
      (∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
        cornerConflictEntry b base i j = binaryPairDot (r i) (c j)) := by
  let left := cornerLoopSide b base side
  let ls := left.map row
  obtain ⟨a,d,support⟩ := two_list_entries two
  have unique := binaryPairNonzeroSupport_nodup ls
  change binaryPairNonzeroSupport ls = [a,d] at support
  rw [support] at unique
  have distinct : a ≠ d := by simpa using unique
  let r (i : Fin b.word.length) : Bool × Bool := if row i = a then (true,false) else (false,true)
  let c (j : Fin b.word.length) : Bool × Bool := (binaryPairDot a (col j), binaryPairDot d (col j))
  have noZero := no_zero_row b base side allLoops multiple row col entries
  have possibilities (i : Fin b.word.length) (hi : i ∈ left) : row i = a ∨ row i = d := by
    have present : row i ∈ binaryPairNonzeroSupport ls :=
      (mem_binaryPairNonzeroSupport _ _).mpr ⟨List.mem_map_of_mem hi, noZero i hi⟩
    simpa [support] using present
  have rEntries (i) (hi : i ∈ left) (j) (hj : j ∈ cornerLoopSide b base (!side)) :
      cornerConflictEntry b base i j = binaryPairDot (r i) (c j) := by
    rw [entries i hi j hj]
    rcases possibilities i hi with aCase | dCase
    · simp [r, c, aCase, binaryPairDot]
    · simp [r, c, dCase, distinct.symm, binaryPairDot]
  let labels := left.map r
  let na := labels.count (true,false)
  let nb := labels.count (false,true)
  have containsA : a ∈ ls :=
    ((mem_binaryPairNonzeroSupport ls a).mp (by simp [support])).1
  have containsD : d ∈ ls :=
    ((mem_binaryPairNonzeroSupport ls d).mp (by simp [support])).1
  obtain ⟨i,hi,ai⟩ := List.mem_map.mp containsA
  obtain ⟨j,hj,dj⟩ := List.mem_map.mp containsD
  have posA : 0 < na := List.count_pos_iff.mpr (List.mem_map.mpr ⟨i,hi,by simp [r,ai]⟩)
  have posB : 0 < nb := List.count_pos_iff.mpr (List.mem_map.mpr ⟨j,hj,by simp [r,dj,distinct.symm]⟩)
  have only (x : Bool × Bool) (hx : x ∈ labels) : x = (true,false) ∨ x = (false,true) := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    by_cases h : row k = a <;> simp [r,h]
  have zero : (false,false) ∉ labels := fun h => by cases only _ h <;> contradiction
  have both : (true,true) ∉ labels := fun h => by cases only _ h <;> contradiction
  have grouped := regroup_types labels zero
  rw [List.count_eq_zero.mpr both, List.replicate_zero, List.append_nil] at grouped
  exact ⟨r,c,na,nb,posA,posB,grouped,rEntries⟩

/-- The nonzero types form a four-vertex path, and their multiplicities
belong to one of the families admitted by the determinant. -/
def HasFourTypePathFamily (b : Braid) (base : Bool) : Prop :=
  ∃ (side : Bool) (row col : Fin b.word.length → Bool × Bool) (a n c d : Nat),
    0 < a ∧ 0 < n ∧ 0 < c ∧ 0 < d ∧
    ((cornerLoopSide b base side).map row).Perm
      (List.replicate a (true,false) ++ List.replicate n (false,true)) ∧
    ((cornerLoopSide b base (!side)).map col).Perm
      (List.replicate c (false,true) ++ List.replicate d (true,true)) ∧
    (∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (col j)) ∧
    ((a = 1 ∧ 2 ≤ c ∧ fourTypePathSingletonFamilies n c d) ∨
      (c = 1 ∧ 2 ≤ a ∧ fourTypePathSingletonFamilies d a n))

private theorem dot_swap (a b : Bool × Bool) :
    binaryPairDot a.swap b.swap = binaryPairDot a b := by
  simp [binaryPairDot, Prod.swap, Bool.xor_comm]

private theorem classify_with_left_basis (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (row col : Fin b.word.length → Bool × Bool)
    (entries : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      cornerConflictEntry b base i j = binaryPairDot (row i) (col j))
    (two : (binaryPairNonzeroSupport ((cornerLoopSide b base side).map row)).length = 2) :
    HasFourTypePathFamily b base := by
  obtain ⟨r,c,a,n,ha,hn,first,canonical⟩ :=
    normalize_two_left_types b base side allLoops multiple row col entries two
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  let ls := left.map r
  let rs := right.map c
  have nd := (all_loops_side_partition b base side allLoops).nodup_iff.mpr (List.nodup_finRange _)
  have matrix : binaryPairConflictRank ls rs = 2 :=
    (cornerConflictRank_eq_binaryPairConflictRank b base side left right nd
      (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp) r c canonical (by rw [rank]; decide)).symm.trans rank
  obtain ⟨_,u,hu,v,hv,independent⟩ := (binaryPairConflictRank_eq_two_iff_independent_pairs ls rs).mp matrix
  have present := binaryPairSupport_length_of_det hu hv independent
  have zero : (false,false) ∉ rs := by
    intro h
    obtain ⟨j,hj,hzero⟩ := List.mem_map.mp h
    exact no_zero_column b base side allLoops multiple r c canonical j hj hzero
  let x := rs.count (true,false)
  let y := rs.count (false,true)
  let z := rs.count (true,true)
  have grouped := regroup_types rs zero
  change rs.Perm ((List.replicate x (true,false) ++ List.replicate y (false,true)) ++ List.replicate z (true,true)) at grouped
  have long : 12 < b.word.length :=
    Nat.lt_of_not_ge (fun short => nontrivial (TwelveCrossing.detects_for_word_length_le_twelve b short knot unit))
  rcases binaryPairNonzeroSupport_cases rs present with disjoint | path | reversedPath | five
  · rw [show z = 0 from disjoint.2.2, List.replicate_zero, List.append_nil] at grouped
    exact (nontrivial (detects_of_all_loop_disjoint_two_types b knot base side allLoops unit r c canonical
      a n x y ha hn disjoint.1 disjoint.2.1 first grouped)).elim
  · rw [show x = 0 from path.1, List.replicate_zero, List.nil_append] at grouped
    have family := long_all_loop_four_type_path_families b knot base side allLoops unit r c canonical
      a n y z ha hn path.2.1 path.2.2 first grouped long
    exact ⟨side,r,c,a,n,y,z,ha,hn,path.2.1,path.2.2,first,grouped,canonical,family⟩
  · rw [show y = 0 from reversedPath.2.1, List.replicate_zero, List.append_nil] at grouped
    let r' (i : Fin b.word.length) := (r i).swap
    let c' (j : Fin b.word.length) := (c j).swap
    have left' : (left.map r').Perm (List.replicate n (true,false) ++ List.replicate a (false,true)) := by
      have flip := first.map Prod.swap
      have beforeSwap : (left.map r').Perm (List.replicate a (false,true) ++ List.replicate n (true,false)) := by
        simpa [r', left, List.map_map, List.map_append, List.map_replicate, Function.comp_def, Prod.swap] using flip
      exact beforeSwap.trans List.perm_append_comm
    have right' : (right.map c').Perm (List.replicate x (false,true) ++ List.replicate z (true,true)) := by
      simpa [c', rs, List.map_map, List.map_append, List.map_replicate, Function.comp_def, Prod.swap] using grouped.map Prod.swap
    have mirrored (i) (hi : i ∈ left) (j) (hj : j ∈ right) :
        cornerConflictEntry b base i j = binaryPairDot (r' i) (c' j) :=
      (canonical i hi j hj).trans (dot_swap (r i) (c j)).symm
    have family := long_all_loop_four_type_path_families b knot base side allLoops unit r' c' mirrored
      n a x z hn ha reversedPath.1 reversedPath.2.2 left' right' long
    exact ⟨side,r',c',n,a,x,z,hn,ha,reversedPath.1,reversedPath.2.2,left',right',mirrored,family⟩
  · exact (nontrivial (detects_of_all_loop_five_types b knot base side allLoops unit r c canonical
      a n x y z ha hn five.1 five.2.1 five.2.2 first grouped)).elim

/-- At a repeated-generator all-loop corner, every rank-two Jones
counterexample belongs to a four-type path family. -/
theorem rank_two_counterexample_has_four_type_path_family (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 2)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b) :
    HasFourTypePathFamily b base := by
  obtain ⟨row,col,entries,which⟩ := two_conflict_types_on_one_side_of_unit b base side allLoops rank unit
  rcases which with left | right
  · exact classify_with_left_basis b knot base side allLoops multiple rank unit nontrivial row col entries left
  · have opposite : cornerConflictRank b base (cornerLoopSide b base (!side)) (cornerLoopSide b base (!(!side))) = 2 := by
      rw [Bool.not_not, rank_flip b base side allLoops, rank]
    exact classify_with_left_basis b knot base (!side) allLoops multiple opposite unit nontrivial
      col row (transpose_entries b base side row col entries) right

end Jones.Khovanov.Adequacy
