import Proofs.DoubledSmallFactor
import Proofs.NineCrossingDetection

/-!
# Separated neighboring generators at six excess crossings

At this bound, separating a pair of adjacent generators exposes either
a one-gap factor or a doubled two-gap factor. The whole factor can be
removed, leaving at most nine crossings.
-/

namespace Jones.OverlapPartition

open SingletonCut

private theorem factor_lengths (w : BraidWord n) (knot : IsKnot ⟨n,w⟩)
    (repeated : ∀ i : Fin n, 2 ≤ (w.map Crossing.index).count i) :
    2*n ≤ w.length ∧ w.length % 2 = n % 2 := by
  have bound := GeneratorRepetition.length_ge_twice_gaps_of_no_singletons ⟨n,w⟩ knot
    (fun i once => by
      change (w.map Crossing.index).count i = 1 at once
      have twice := repeated i
      rw [once] at twice
      omega)
  exact ⟨bound,ClosurePermutation.word_length_parity_of_isKnot ⟨n,w⟩ knot⟩

private theorem four_letters_double (w : BraidWord 2) (knot : IsKnot ⟨2,w⟩)
    (four : w.length = 4) (repeated : ∀ i : Fin 2, 2 ≤ (w.map Crossing.index).count i) :
    ∀ i : Fin 2, (w.map Crossing.index).count i = 2 := by
  obtain ⟨residual,length,counts⟩ := GeneratorRepetition.extra_indices_after_two ⟨2,w⟩ knot
    (fun i once => by
      change (w.map Crossing.index).count i = 1 at once
      have twice := repeated i
      rw [once] at twice
      omega)
  change w.length = 2*2 + residual.length at length
  have empty : residual = [] := List.eq_nil_of_length_eq_zero (by omega)
  intro i
  simpa [empty] using counts i

private theorem detects_overlap (low : BraidWord left) (high : BraidWord right)
    (nonempty : 0 < left ∧ 0 < right) (width : left+right ≤ 6)
    (length : low.length+high.length ≤ left+right+6)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (repeated : ∀ i : Fin (left+right), 2 ≤ ((overlap low high).word.map Crossing.index).count i) :
    IsUnknot (overlap low high) := by
  obtain ⟨kl,kh,ul,uh⟩ := overlap_unit_knot_factors low high knot unit
  have lowRepeated (i : Fin left) : 2 ≤ (low.map Crossing.index).count i :=
    overlap_count_lower low high i ▸ repeated _
  have highRepeated (i : Fin right) : 2 ≤ (high.map Crossing.index).count i :=
    overlap_count_upper low high i ▸ repeated _
  obtain ⟨lowLength,lowParity⟩ := factor_lengths low kl lowRepeated
  obtain ⟨highLength,highParity⟩ := factor_lengths high kh highRepeated
  have factor : left = 1 ∨ right = 1 ∨ (left = 2 ∧ low.length = 4) ∨
      (right = 2 ∧ high.length = 4) := by omega
  rcases factor with h | h | ⟨rfl,four⟩ | ⟨rfl,four⟩
  · exact (overlap_remove_small_low low high (by omega) ul).trans
      (detectsUnknot_of_word_length_le_nine ⟨right,high⟩ kh uh (by change high.length ≤ 9; omega))
  · exact (overlap_remove_small_high low high (by omega) uh).trans
      (detectsUnknot_of_word_length_le_nine ⟨left,low⟩ kl ul (by change low.length ≤ 9; omega))
  · exact (overlap_remove_doubled_low low high knot unit (four_letters_double low kl four lowRepeated)).trans
      (detectsUnknot_of_word_length_le_nine ⟨right,high⟩ kh uh (by change high.length ≤ 9; omega))
  · exact (overlap_remove_doubled_high low high knot unit (four_letters_double high kh four highRepeated)).trans
      (detectsUnknot_of_word_length_le_nine ⟨left,low⟩ kl ul (by change low.length ≤ 9; omega))

/-- A separated adjacent pair forces a unit-Jones knot at excess at
most six to be an unknot if every generator occurs at least twice. -/
theorem detects_six_excess_of_separated (b : Braid)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps+6)
    (repeated : ∀ i : Fin b.gaps, 2 ≤ (b.word.map Crossing.index).count i)
    (split : Nat) (inside : 0 < split ∧ split < b.gaps) (separated : SeparatedAt split b.word) :
    IsUnknot b := by
  have enough := (factor_lengths b.word knot repeated).1
  have width : b.gaps ≤ 6 := by omega
  obtain ⟨n,w⟩ := b
  change n ≤ 6 at width
  change 0 < split ∧ split < n at inside
  generalize size : n-split = right
  have eq : n = split+right := by omega
  subst n
  obtain ⟨low,high,move,perm⟩ := group_separated (left := split) (right := right) w separated
  have hlen : low.length + high.length ≤ split+right+6 := by
    have same := perm.length_eq
    simp only [overlap,List.length_append,List.length_map] at same
    change w.length ≤ split+right+6 at length
    omega
  have repeated' (i : Fin (split+right)) :
      2 ≤ ((overlap low high).word.map Crossing.index).count i := by
    exact ((perm.map (fun c : Crossing (split+right) => c.index)).count_eq i).symm ▸ repeated i
  exact move.trans (detects_overlap low high ⟨inside.1,by omega⟩ width hlen
    (isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit) repeated')

/-- The six-excess detection problem reduces to five- and six-strand
words with at least two crossings per generator and no separated pair. -/
theorem reduce_six_excess_to_nonseparated (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + 6) :
    IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ 4 ≤ small.gaps ∧ small.gaps ≤ 5 ∧
      small.word.length = small.gaps + 6 ∧
      (∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2) ∧
      ∀ split : Nat, 0 < split ∧ split < small.gaps → ¬ SeparatedAt split small.word := by
  rcases reduce_six_excess_to_five_or_six_strands b knot unit length with solved |
    ⟨small,move,smallKnot,smallUnit,minGaps,maxGaps,letters,repeated⟩
  · exact .inl solved
  classical
  by_cases separated : ∃ split : Nat, (0 < split ∧ split < small.gaps) ∧ SeparatedAt split small.word
  · obtain ⟨split,inside,cut⟩ := separated
    exact .inl (move.trans (detects_six_excess_of_separated small smallKnot smallUnit
      (Nat.le_of_eq letters) repeated split inside cut))
  · exact .inr ⟨small,move,smallKnot,smallUnit,minGaps,maxGaps,letters,repeated,
      fun split inside cut => separated ⟨split,inside,cut⟩⟩

end Jones.OverlapPartition
