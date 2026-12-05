import Proofs.AdjacentTrace
import Proofs.BoundaryDoubleReduction

/-!
# Separated adjacent pairs in a doubled seven-strand knot word

At a separated pair, an overlap with every generator occurring twice
has two even-gap knot factors. At six gaps one factor has two gaps.
The signed boundary reduction can shrink the whole braid. Its only
exception is an opposite-sign two-gap factor, which has nonunit Jones
polynomial.
-/

namespace Jones.OverlapPartition

open SingletonCut

/-- A knot word with every generator occurring twice has two crossings
per gap and an even number of gaps. -/
theorem length_and_parity_of_doubled (b : Braid) (knot : IsKnot b)
    (double : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i = 2) :
    b.word.length = 2*b.gaps ∧ b.gaps % 2 = 0 := by
  obtain ⟨residual,length,counts⟩ := GeneratorRepetition.extra_indices_after_two b knot
    (fun i once => by have h := double i; omega)
  have noResidual : residual = [] := by
    cases residual with
    | nil => rfl
    | cons i tail =>
      have nonempty := List.count_pos_iff.mpr (List.mem_cons_self (a := i) (l := tail))
      have total := counts i
      rw [double i] at total
      omega
  rw [noResidual] at length
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  simp only [List.length_nil, Nat.add_zero] at length
  exact ⟨length,by omega⟩

private def pairSign (s : Sign) (i : Fin 2) : Sign :=
  if i.val = 0 then s else s.flip

private def pairWord (s : Sign) (indices : List (Fin 2)) : BraidWord 2 :=
  indices.map fun i => ⟨i,pairSign s i⟩

private theorem pair_coefficient (s : Sign) :
    ∀ a b c d : Fin 2, ([a,b,c,d] : List (Fin 2)).count 0 = 2 →
      jonesCoefficient ⟨2,pairWord s [a,b,c,d]⟩ 8 ≠ 0 := by
  cases s <;> decide +kernel

/-- A doubled two-gap knot factor of opposite homogeneous signs has
a nonzero Jones coefficient at exponent eight. -/
theorem pair_ne_unit (w : BraidWord 2) (knot : IsKnot ⟨2,w⟩)
    (double : ∀ i : Fin 2, (w.map Crossing.index).count i = 2) (s : Sign)
    (atZero : ∀ c ∈ w, c.index.val = 0 → c.sign = s)
    (atOne : ∀ c ∈ w, c.index.val = 1 → c.sign = s.flip) :
    jonesCoefficient ⟨2,w⟩ ≠ oneCoefficient := by
  have wordLength := (length_and_parity_of_doubled ⟨2,w⟩ knot double).1
  have encoded : w = pairWord s (w.map Crossing.index) := by
    unfold pairWord
    rw [List.map_map]
    conv => lhs; rw [← List.map_id w]
    apply List.map_congr_left
    intro c hc
    change c = ⟨c.index, pairSign s c.index⟩
    have bound := c.index.isLt
    have casesIndex : c.index.val = 0 ∨ c.index.val = 1 := by omega
    rcases casesIndex with zero | one
    · have h := atZero c hc zero
      cases c
      simp_all [pairSign]
    · have h := atOne c hc one
      cases c
      simp_all [pairSign]
  let indices := w.map Crossing.index
  have length : indices.length = 4 := by simpa [indices] using wordLength
  have number : indices.count 0 = 2 := double 0
  have certificate : ∀ xs : List (Fin 2), xs.length = 4 → xs.count 0 = 2 →
      jonesCoefficient ⟨2,pairWord s xs⟩ 8 ≠ 0 := by
    intro xs size
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at size
    all_goals try omega
    have tailEmpty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst tail
    exact pair_coefficient s a b c d
  intro unit
  have coeff := certificate indices length number
  change jonesCoefficient ⟨2,pairWord s (w.map Crossing.index)⟩ 8 ≠ 0 at coeff
  rw [← encoded] at coeff
  exact coeff (by simpa [oneCoefficient] using congrFun unit 8)

private def Collapses (b : Braid) : Prop :=
  ∃ small : Braid, small.gaps+1 = b.gaps ∧ small.word.length+1 = b.word.length ∧ MarkovEquivalent b small

/-- A doubled two-gap lower factor of a unit-Jones knot overlap
permits one gap and one crossing to be removed from the product. -/
theorem collapse_at_lower_doubled_pair (low : BraidWord 2) (high : BraidWord right)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (double : ∀ i : Fin 2, (low.map Crossing.index).count i = 2) :
    ∃ small : Braid, small.gaps+1 = 2+right ∧ small.word.length+1 = (overlap low high).word.length ∧
      MarkovEquivalent (overlap low high) small := by
  let i : Fin (2+right) := ⟨0,by omega⟩
  let j : Fin (2+right) := ⟨1,by omega⟩
  have onlyNeighbor (k : Fin (2+right)) (h : i.val+1 = k.val ∨ k.val+1 = i.val) : k = j := by
    apply Fin.ext
    dsimp [i,j] at h ⊢
    omega
  rcases BoundaryDouble.collapse_or_opposite_signs (overlap low high) knot i j
    (.inl rfl) onlyNeighbor ((overlap_count_lower low high 0).trans (double 0))
    ((overlap_count_lower low high 1).trans (double 1)) with narrow | ⟨s,h0,h1⟩
  · exact narrow
  obtain ⟨kl,_,lu,_⟩ := overlap_unit_knot_factors low high knot unit
  let lift := liftCrossing 0 (by omega : 0+2 ≤ 2+right)
  have memLift (c : Crossing 2) (hc : c ∈ low) : lift c ∈ (overlap low high).word :=
    List.mem_append_left _ (List.mem_map_of_mem hc)
  have atZero (c : Crossing 2) (hc : c ∈ low) (zero : c.index.val = 0) : c.sign = s := by
    exact h0 (lift c) (memLift c hc) (Fin.ext (by change c.index.val+0 = 0; omega))
  have atOne (c : Crossing 2) (hc : c ∈ low) (one : c.index.val = 1) : c.sign = s.flip := by
    exact h1 (lift c) (memLift c hc) (Fin.ext (by change c.index.val+0 = 1; omega))
  exact False.elim (pair_ne_unit low kl double s atZero atOne lu)

/-- A doubled two-gap upper factor of a unit-Jones knot overlap
permits one gap and one crossing to be removed from the product. -/
theorem collapse_at_upper_doubled_pair (low : BraidWord left) (high : BraidWord 2)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (double : ∀ i : Fin 2, (high.map Crossing.index).count i = 2) :
    ∃ small : Braid, small.gaps+1 = left+2 ∧ small.word.length+1 = (overlap low high).word.length ∧
      MarkovEquivalent (overlap low high) small := by
  let i : Fin (left+2) := ⟨left+1,by omega⟩
  let j : Fin (left+2) := ⟨left,by omega⟩
  have onlyNeighbor (k : Fin (left+2)) (h : i.val+1 = k.val ∨ k.val+1 = i.val) : k = j := by
    apply Fin.ext
    have bound := k.isLt
    dsimp [i,j] at h ⊢
    omega
  have atI : (Fin.mk (1+left) (by omega) : Fin (left+2)) = i := Fin.ext (by dsimp [i]; omega)
  have atJ : (Fin.mk (0+left) (by omega) : Fin (left+2)) = j := Fin.ext (by simp [j])
  rcases BoundaryDouble.collapse_or_opposite_signs (overlap low high) knot i j
    (.inr rfl) onlyNeighbor (atI ▸ (overlap_count_upper low high 1).trans (double 1))
    (atJ ▸ (overlap_count_upper low high 0).trans (double 0)) with narrow | ⟨s,h1,h0⟩
  · exact narrow
  obtain ⟨_,kh,_,hu⟩ := overlap_unit_knot_factors low high knot unit
  let lift := liftCrossing left (by omega : left+2 ≤ left+2)
  have memLift (c : Crossing 2) (hc : c ∈ high) : lift c ∈ (overlap low high).word :=
    List.mem_append_right _ (List.mem_map_of_mem hc)
  have atZero (c : Crossing 2) (hc : c ∈ high) (zero : c.index.val = 0) : c.sign = s.flip := by
    exact h0 (lift c) (memLift c hc) (Fin.ext (by change c.index.val+left = left; omega))
  have atOne (c : Crossing 2) (hc : c ∈ high) (one : c.index.val = 1) : c.sign = s.flip.flip := by
    have same := h1 (lift c) (memLift c hc) (Fin.ext (by change c.index.val+left = left+1; omega))
    cases s <;> exact same
  exact False.elim (pair_ne_unit high kh double s.flip atZero atOne hu)

private theorem collapse_through_overlap (low : BraidWord left) (high : BraidWord right)
    (notLeftEmpty : 0 < left) (notRightEmpty : 0 < right) (six : left+right = 6)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (double : ∀ i : Fin (left+right), ((overlap low high).word.map Crossing.index).count i = 2) :
    Collapses (overlap low high) := by
  obtain ⟨kl,kh⟩ := overlap_knot_factors low high knot
  have lowDouble (k : Fin left) : (low.map Crossing.index).count k = 2 :=
    (overlap_count_lower low high k).symm.trans (double _)
  have highDouble (k : Fin right) : (high.map Crossing.index).count k = 2 :=
    (overlap_count_upper low high k).symm.trans (double _)
  have leftEven := (length_and_parity_of_doubled ⟨left,low⟩ kl lowDouble).2
  have rightEven := (length_and_parity_of_doubled ⟨right,high⟩ kh highDouble).2
  have pair : left = 2 ∨ right = 2 := by dsimp at leftEven rightEven; omega
  rcases pair with rfl | rfl
  · exact collapse_at_lower_doubled_pair low high knot unit lowDouble
  · exact collapse_at_upper_doubled_pair low high knot unit highDouble

/-- A doubled seven-strand unit-Jones knot with a separated interior
pair admits a Markov reduction removing one gap and one crossing. -/
theorem collapse_of_separated_doubled_six (b : Braid) (six : b.gaps = 6) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (double : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i = 2)
    (split : Nat) (inside : 0 < split ∧ split < b.gaps) (separated : SeparatedAt split b.word) :
    ∃ small : Braid, small.gaps+1 = b.gaps ∧ small.word.length+1 = b.word.length ∧ MarkovEquivalent b small := by
  obtain ⟨n,w⟩ := b
  change n = 6 at six
  change 0 < split ∧ split < n at inside
  generalize size : n-split = right
  have eq : n = split+right := by omega
  rw [eq] at six inside
  subst n
  obtain ⟨low,high,move,perm⟩ := group_separated (left := split) (right := right) w separated
  have knot' := isKnot_of_markov move knot
  have unit' := (jonesCoefficient_markov move).symm.trans unit
  have double' (k : Fin (split+right)) : ((overlap low high).word.map Crossing.index).count k = 2 :=
    ((perm.map Crossing.index).count_eq k).trans (double k)
  obtain ⟨small,gaps,length,later⟩ := collapse_through_overlap low high
    inside.1 (by omega) six knot' unit' double'
  exact ⟨small,gaps,length.trans perm.length_eq,move.trans later⟩

/-- At seven strands with every multiplicity two, a unit-Jones knot
can be narrowed with its crossing excess preserved unless every
adjacent pair interleaves in the cyclic word. -/
theorem collapse_or_all_adjacent_interleave (b : Braid) (six : b.gaps = 6) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (double : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps+1 = b.gaps ∧ small.word.length+1 = b.word.length ∧ MarkovEquivalent b small) ∨
      ∀ split : Nat, 0 < split ∧ split < b.gaps → InterleavesAt split b.word := by
  classical
  by_cases reduced : Collapses b
  · exact .inl reduced
  · refine .inr (fun split inside => ?_)
    rcases interleaves_or_separated split b.word inside (double _) (double _) with interleaved | separated
    · exact interleaved
    · exact False.elim (reduced (collapse_of_separated_doubled_six b six knot unit double
        split inside separated))

/-- At seven strands, the doubled family can be narrowed unless the
adjacent pairs interleave and both boundary pairs have constant,
opposite signs. The two middle generators retain arbitrary signs. -/
theorem seven_strand_reduction (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    (∀ split : Nat, 0 < split ∧ split < 6 → InterleavesAt split w) ∧
      ∃ left right : Sign,
        (∀ c ∈ w, c.index = 0 → c.sign = left) ∧
        (∀ c ∈ w, c.index = 1 → c.sign = left.flip) ∧
        (∀ c ∈ w, c.index = 4 → c.sign = right.flip) ∧
        (∀ c ∈ w, c.index = 5 → c.sign = right) := by
  have onlyLeft (k : Fin 6) (adjacent : (0 : Fin 6).val+1 = k.val ∨ k.val+1 = (0 : Fin 6).val) :
      k = 1 := by
    apply Fin.ext
    change 1 = k.val ∨ k.val+1 = 0 at adjacent
    change k.val = 1
    omega
  have onlyRight (k : Fin 6) (adjacent : (5 : Fin 6).val+1 = k.val ∨ k.val+1 = (5 : Fin 6).val) :
      k = 4 := by
    apply Fin.ext
    have := k.isLt
    change 6 = k.val ∨ k.val+1 = 5 at adjacent
    change k.val = 4
    omega
  have narrowed (h : Collapses ⟨6,w⟩) :
      ∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small := by
    obtain ⟨small,gaps,size,move⟩ := h
    change small.gaps+1 = 6 at gaps
    exact ⟨small,by omega,size,move⟩
  rcases collapse_or_all_adjacent_interleave ⟨6,w⟩ rfl knot unit double with move | order
  · exact .inl (narrowed move)
  rcases BoundaryDouble.collapse_or_opposite_signs ⟨6,w⟩ knot 0 1 (.inl rfl) onlyLeft
    (double 0) (double 1) with move | ⟨left,h0,h1⟩
  · exact .inl (narrowed move)
  rcases BoundaryDouble.collapse_or_opposite_signs ⟨6,w⟩ knot 5 4 (.inr rfl) onlyRight
    (double 5) (double 4) with move | ⟨right,h5,h4⟩
  · exact .inl (narrowed move)
  exact .inr ⟨order,left,right,h0,h1,h4,h5⟩

end Jones.OverlapPartition
