import Proofs.AllLoopFarCoefficient
import Proofs.AllLoopOppositeCorners
import Proofs.AllLoopRankTwoNormalForm

/-! An opposite loop gives an essential column, reducing the other
columns of a rank-three counterexample to two binary coordinates. -/

namespace Jones.Khovanov.Adequacy

open scoped Classical

/-- Dot product over the binary field in three coordinates. -/
def binaryTripleDot (a b : Bool × Bool × Bool) : Bool :=
  binaryPairDot (a.1,a.2.1) (b.1,b.2.1) ^^ (a.2.2 && b.2.2)

/-- After choosing the column side containing an opposite loop, a
rank-three counterexample has one essential column of type `(0,0,1)`.
All other columns use the three nonzero types in the first two
coordinates. No row or column has zero type. -/
theorem rank_three_counterexample_conflict_types (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 3)
    (unit : jonesCoefficient b = oneCoefficient)
    (nontrivial : ¬ IsUnknot b) :
    ∃ (s : Bool) (i : Fin b.word.length) (row col : Fin b.word.length → Bool × Bool × Bool),
      let left := cornerLoopSide b base s
      let right := cornerLoopSide b base (!s)
      i ∈ right ∧ ¬ CornerConflictColumnSpan b base left (right.erase i) i ∧
      (∀ k ∈ left, row k ≠ (false,false,false)) ∧
      col i = (false,false,true) ∧
      (∀ j ∈ right.erase i, ∃ t : Bool × Bool, t ≠ (false,false) ∧ col j = (t.1,t.2,false)) ∧
      (∀ k ∈ left, ∀ j ∈ right, cornerConflictEntry b base k j = binaryTripleDot (row k) (col j)) ∧
      ∀ t : Bool × Bool, ∃ k ∈ left, (row k).2.2 ≠ binaryPairDot ((row k).1,(row k).2.1) t := by
  obtain ⟨s,i,hi,loop,outside⟩ := counterexample_has_essential_conflict_column b knot base allLoops unit nontrivial
  let left := cornerLoopSide b base s
  let right := cornerLoopSide b base (!s)
  have whole : cornerConflictRank b base left right = 3 := by
    have part := all_loops_side_partition b base side allLoops
    have nd := part.nodup_iff.mpr (List.nodup_finRange _)
    have flip := cornerConflictRank_transpose b base side nd
      (fun _ => mem_cornerLoopSide.mp) (fun _ => mem_cornerLoopSide.mp)
    have options : s = side ∨ s = !side := by cases s <;> cases side <;> decide
    rcases options with same | other
    · simpa [left,right,same] using rank
    · simpa [left,right,other] using flip.trans rank
  have drop := (opposite_loop_iff_erase_right_rank_drop b base s allLoops hi).mp loop
  have rankTwo : cornerConflictRank b base left (right.erase i) = 2 := by
    change cornerConflictRank b base left (right.erase i) + 1 = cornerConflictRank b base left right at drop
    omega
  have part := all_loops_side_partition b base s allLoops
  have nd : (left ++ right).Nodup := part.nodup_iff.mpr (List.nodup_finRange _)
  have less : (left ++ right.erase i).Nodup := ((List.Sublist.refl left).append List.erase_sublist).nodup nd
  obtain ⟨u,_,v,_,x,hx,y,hy,_,entries⟩ :=
    cornerConflictRank_two_has_binary_pairs b base s left (right.erase i) less
      (fun _ => mem_cornerLoopSide.mp) (fun _ h => mem_cornerLoopSide.mp (List.erase_subset h)) rankTwo
  let rows := cornerConflictRowPair b base x y
  let cols := cornerConflictColumnPair b base u v x y
  let row k := ((rows k).1,(rows k).2,cornerConflictEntry b base k i)
  let col j := if j = i then (false,false,true) else ((cols j).1,(cols j).2,false)
  have different (j) (hj : j ∈ right.erase i) : j ≠ i :=
    ((List.nodup_append.mp nd).2.1.mem_erase_iff.mp hj).1
  have dots (k) (hk : k ∈ left) (j) (hj : j ∈ right) :
      cornerConflictEntry b base k j = binaryTripleDot (row k) (col j) := by
    by_cases same : j = i
    · subst j
      simp [row,col,binaryTripleDot,binaryPairDot]
    · have kept : j ∈ right.erase i :=
        (List.nodup_append.mp nd).2.1.mem_erase_iff.mpr ⟨same,hj⟩
      rw [entries k hk j kept]
      simp [row,col,same,binaryTripleDot,rows,cols]
  refine ⟨s,i,row,col,hi,outside,?_,by simp [col],?_,dots,?_⟩
  · intro k hk zero
    obtain ⟨j,hj,trueEntry⟩ := conflict_row_has_entry_of_multiple b base s allLoops multiple hk
    rw [dots k hk j hj, zero] at trueEntry
    simp [binaryTripleDot,binaryPairDot] at trueEntry
  · intro j hj
    refine ⟨cols j, ?_, by simp [col,different j hj]⟩
    intro zero
    obtain ⟨k,hk,trueEntry⟩ := conflict_column_has_entry_of_multiple b base s allLoops multiple (List.erase_subset hj)
    rw [dots k hk j (List.erase_subset hj)] at trueEntry
    simp [row,col,different j hj,zero,binaryTripleDot,binaryPairDot] at trueEntry
  · intro t
    apply Classical.byContradiction
    intro linear
    have evaluation (k) (hk : k ∈ left) :
        (row k).2.2 = binaryPairDot ((row k).1,(row k).2.1) t :=
      Classical.byContradiction fun h => linear ⟨k,hk,h⟩
    let used := (if t.1 then [x] else []) ++ (if t.2 then [y] else [])
    have subset : used ⊆ right.erase i := by
      intro q present
      rcases List.mem_append.mp present with first | second
      · cases h : t.1 <;> simp [h] at first
        simpa [first] using hx
      · cases h : t.2 <;> simp [h] at second
        simpa [second] using hy
    apply outside
    refine ⟨used,subset,fun k hk => ?_⟩
    have value := evaluation k hk
    change cornerConflictEntry b base k i = binaryPairDot (rows k) t at value
    rw [value]
    cases t with
    | mk a d =>
      cases a <;> cases d <;> simp [used, rows, cornerConflictRowPair, binaryPairDot, xorSum]

/-- A rank-three unit-Jones candidate longer than sixteen crossings has
vanishing near-endpoint sums over selections omitting at most five crossings. -/
theorem rank_three_near_selection_sums_zero (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (multiple : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (unit : jonesCoefficient b = oneCoefficient)
    (rank : cornerConflictRank b base (cornerLoopSide b base side) (cornerLoopSide b base (!side)) = 3)
    (long : 16 < b.word.length) (loss : Nat) (near : loss ≤ 5) :
    sumOverSubsets (fun a => sumOverSubsets (fun c =>
      nearInwardSelectionWeight b.word.length loss (a.length+c.length) (cornerConflictRank b base a c))
      (cornerLoopSide b base (!side))) (cornerLoopSide b base side) = 0 := by
  have coefficient := all_loop_inward_coefficient_eq_near_sum b knot base side allLoops loss (by omega)
  have inward : ((b.word.length-loss : Nat) : Int) = (b.word.length : Int)-loss := by omega
  have zero := rank_three_far_coefficients_zero b knot base side allLoops multiple unit rank long loss near
  rw [inwardQuantum, inward, coefficient] at zero
  rcases Int.mul_eq_zero.mp zero with sign | sum
  · rcases Int.mul_eq_zero.mp sign with a | c
    · unfold cornerSign paritySign at a
      split at a <;> split at a <;> contradiction
    · unfold paritySign at c
      split at c <;> contradiction
  · exact sum

end Jones.Khovanov.Adequacy
