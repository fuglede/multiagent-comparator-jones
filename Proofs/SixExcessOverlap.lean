import Proofs.DoubledOverlapObstruction
import Proofs.SingletonCutSmallFactor

/-!
# A width reduction at separated seams with six excess crossings
-/

namespace Jones.OverlapPartition

open SingletonCut SignedBraidStairs

private theorem doubled_of_length_four (w : BraidWord 2) (knot : IsKnot ⟨2,w⟩)
    (len : w.length = 4) (repeated : ∀ i : Fin 2, 2 ≤ (w.map Crossing.index).count i) :
    ∀ i : Fin 2, (w.map Crossing.index).count i = 2 := by
  obtain ⟨extra,length,counts⟩ := GeneratorRepetition.extra_indices_after_two ⟨2,w⟩ knot
    (fun i once => by
      change (w.map Crossing.index).count i = 1 at once
      have := repeated i
      omega)
  have size : extra.length = 0 := by
    change w.length = 2*2 + extra.length at length
    omega
  have empty := List.eq_nil_of_length_eq_zero size
  intro i
  simpa [empty] using counts i

private theorem reduce_overlap (low : BraidWord left) (high : BraidWord right)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (width : left+right ≤ 5) (nonempty : 0 < left ∧ 0 < right)
    (length : low.length + high.length ≤ left+right+6)
    (repeated : ∀ i : Fin (left+right), 2 ≤ ((overlap low high).word.map Crossing.index).count i) :
    ∃ small : Braid, small.gaps < left+right ∧
      small.word.length + (left+right) ≤ low.length + high.length + small.gaps ∧
      MarkovEquivalent (overlap low high) small := by
  obtain ⟨lowKnot,highKnot,lowUnit,highUnit⟩ := overlap_unit_knot_factors low high knot unit
  have lowRepeat (i : Fin left) : 2 ≤ (low.map Crossing.index).count i :=
    (overlap_count_lower low high i) ▸ repeated _
  have highRepeat (i : Fin right) : 2 ≤ (high.map Crossing.index).count i :=
    (overlap_count_upper low high i) ▸ repeated _
  have lowLen := GeneratorRepetition.length_ge_twice_gaps_of_no_singletons ⟨left,low⟩ lowKnot
    (fun i once => by
      change (low.map Crossing.index).count i = 1 at once
      have := lowRepeat i
      omega)
  have highLen := GeneratorRepetition.length_ge_twice_gaps_of_no_singletons ⟨right,high⟩ highKnot
    (fun i once => by
      change (high.map Crossing.index).count i = 1 at once
      have := highRepeat i
      omega)
  change 2*left ≤ low.length at lowLen
  change 2*right ≤ high.length at highLen
  by_cases leftSmall : left ≤ 1
  · refine ⟨⟨right,high⟩, ?_, ?_, overlap_remove_small_low low high leftSmall lowUnit⟩
    · have := nonempty.1
      dsimp
      omega
    · dsimp
      omega
  by_cases rightSmall : right ≤ 1
  · refine ⟨⟨left,low⟩, ?_, ?_, overlap_remove_small_high low high rightSmall highUnit⟩
    · have := nonempty.2
      dsimp
      omega
    · dsimp
      omega
  have lowParity := ClosurePermutation.word_length_parity_of_isKnot ⟨left,low⟩ lowKnot
  have highParity := ClosurePermutation.word_length_parity_of_isKnot ⟨right,high⟩ highKnot
  change low.length % 2 = left % 2 at lowParity
  change high.length % 2 = right % 2 at highParity
  have pair : (left = 2 ∧ low.length = 4) ∨ (right = 2 ∧ high.length = 4) := by omega
  have overlapLen : (overlap low high).word.length = low.length + high.length := by
    simp [overlap]
  rcases pair with ⟨rfl,len⟩ | ⟨rfl,len⟩
  · obtain ⟨small,gaps,size,move⟩ := collapse_at_lower_doubled_pair low high knot unit
      (doubled_of_length_four low lowKnot len lowRepeat)
    exact ⟨small,by omega,by omega,move⟩
  · obtain ⟨small,gaps,size,move⟩ := collapse_at_upper_doubled_pair low high knot unit
      (doubled_of_length_four high highKnot len highRepeat)
    exact ⟨small,by omega,by omega,move⟩

/-- In the five- or six-strand six-excess problem, any separated
adjacent pair permits a decrease in width without increasing excess. -/
theorem reduce_of_separated_at_excess_le_six (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (width : b.gaps ≤ 5) (length : b.word.length ≤ b.gaps + 6)
    (repeated : ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i ≥ 2)
    (split : Nat) (inside : 0 < split ∧ split < b.gaps) (separated : SeparatedAt split b.word) :
    ∃ small : Braid, small.gaps < b.gaps ∧ small.word.length + b.gaps ≤ b.word.length + small.gaps ∧
      MarkovEquivalent b small := by
  obtain ⟨n,w⟩ := b
  change n ≤ 5 at width
  change w.length ≤ n+6 at length
  change 0 < split ∧ split < n at inside
  generalize size : n-split = right
  have eq : n = split+right := by omega
  subst n
  obtain ⟨low,high,move,perm⟩ := group_separated (left := split) (right := right) w separated
  have knot' := isKnot_of_markov move knot
  have unit' := (jonesCoefficient_markov move).symm.trans unit
  have repeat' (i : Fin (split+right)) : 2 ≤ ((overlap low high).word.map Crossing.index).count i :=
    ((perm.map Crossing.index).count_eq i).symm ▸ repeated i
  have total : low.length + high.length = w.length := by
    simpa [overlap] using perm.length_eq
  obtain ⟨small,gaps,len,rest⟩ := reduce_overlap low high knot' unit' width
    ⟨inside.1,by omega⟩ (by omega) repeat'
  exact ⟨small,gaps,total ▸ len,move.trans rest⟩

/-- In the range of the six-excess problem, singleton and separated
reductions leave a representative with no such reductions, at no greater
width or crossing excess. -/
theorem representative_without_singletons_or_separation (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (width : b.gaps ≤ 5) (length : b.word.length ≤ b.gaps + 6) :
    ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ small.gaps ≤ b.gaps ∧
      small.word.length + b.gaps ≤ b.word.length + small.gaps ∧
      (∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2) ∧
      ∀ split : Nat, 0 < split ∧ split < small.gaps → ¬ SeparatedAt split small.word := by
  classical
  obtain ⟨trimmed,trim,trimKnot,less,_,same,repeated⟩ := reduce_width_by_excess b knot
  have trimUnit := (jonesCoefficient_markov trim).symm.trans unit
  by_cases separated : ∃ split : Nat, (0 < split ∧ split < trimmed.gaps) ∧
      SeparatedAt split trimmed.word
  · obtain ⟨split,inside,splitWord⟩ := separated
    obtain ⟨next,lower,loss,reduce⟩ := reduce_of_separated_at_excess_le_six
      trimmed trimKnot trimUnit (by omega) (by omega) repeated split inside splitWord
    have nextWidth : next.gaps < b.gaps := by omega
    obtain ⟨small,later,smallKnot,smallUnit,smallWidth,smallLength,smallRepeat,unseparated⟩ :=
      representative_without_singletons_or_separation next (isKnot_of_markov reduce trimKnot)
        ((jonesCoefficient_markov reduce).symm.trans trimUnit) (by omega) (by omega)
    exact ⟨small,trim.trans (reduce.trans later),smallKnot,smallUnit,by omega,by omega,
      smallRepeat,unseparated⟩
  · exact ⟨trimmed,trim,trimKnot,trimUnit,less,by omega,repeated,
      fun split inside grouped => separated ⟨split,inside,grouped⟩⟩
termination_by b.gaps

end Jones.OverlapPartition
