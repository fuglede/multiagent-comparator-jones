import Proofs.SixExcessDetection

/-! Reduce twelve-crossing detection to a constrained five-strand core. -/

namespace Jones.FiveStrandTwelve

open OverlapPartition SingletonCut

/-- The outstanding part of the eleven-crossing detection theorem. -/
def Eleven : Prop :=
  ∀ w : BraidWord 3, w.length = 11 → IsKnot ⟨3,w⟩ →
    jonesCoefficient ⟨3,w⟩ = oneCoefficient → IsUnknot ⟨3,w⟩

private theorem detects_short (eleven : Eleven) (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  by_cases short : b.word.length ≤ 10
  · exact detectsUnknot_of_word_length_le_ten b knot unit short
  by_cases many : 5 ≤ b.gaps
  · exact detectsUnknot_of_excess_le_six b knot unit (by omega)
  by_cases few : b.gaps ≤ 2
  · exact TL₃.detectsUnknot_of_gaps_le_two b few unit
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  obtain ⟨gaps,w⟩ := b
  change ¬ gaps ≤ 2 at few
  change ¬ 5 ≤ gaps at many
  change w.length % 2 = gaps % 2 at parity
  change w.length ≤ 11 at length
  change ¬ w.length ≤ 10 at short
  have width : gaps = 3 := by omega
  subst gaps
  exact eleven w (by omega) knot unit

/-- All the factors considered here use every generator at least twice. -/
private theorem repeated_length (w : BraidWord n) (knot : IsKnot ⟨n,w⟩)
    (repeated : ∀ i : Fin n, 2 ≤ (w.map Crossing.index).count i) : 2*n ≤ w.length :=
  GeneratorRepetition.length_ge_twice_gaps_of_no_singletons ⟨n,w⟩ knot
    (fun i once => by have twice := repeated i; change (w.map Crossing.index).count i = 1 at once; omega)

private theorem four_are_doubled (w : BraidWord 2) (knot : IsKnot ⟨2,w⟩)
    (repeated : ∀ i : Fin 2, 2 ≤ (w.map Crossing.index).count i) (length : w.length = 4) :
    ∀ i : Fin 2, (w.map Crossing.index).count i = 2 := by
  obtain ⟨extra, size, counts⟩ := GeneratorRepetition.extra_indices_after_two ⟨2,w⟩ knot
    (fun i once => by have twice := repeated i; change (w.map Crossing.index).count i = 1 at once; omega)
  change w.length = 4 + extra.length at size
  have empty : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
  intro i
  simpa [empty] using counts i

private theorem separated_case {left right : Nat} (low : BraidWord left) (high : BraidWord right)
    (inside : 0 < left ∧ 0 < right) (width : left+right = 4) (length : low.length+high.length = 12)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (repeated : ∀ i : Fin (left+right), 2 ≤ ((overlap low high).word.map Crossing.index).count i) :
    IsUnknot (overlap low high) ∨ (left = 2 ∧ right = 2 ∧ low.length = 6 ∧ high.length = 6) := by
  obtain ⟨lowKnot, highKnot, lowUnit, highUnit⟩ := overlap_unit_knot_factors low high knot unit
  have lowRepeated (i : Fin left) : 2 ≤ (low.map Crossing.index).count i :=
    overlap_count_lower low high i ▸ repeated _
  have highRepeated (i : Fin right) : 2 ≤ (high.map Crossing.index).count i :=
    overlap_count_upper low high i ▸ repeated _
  have lowEnough := repeated_length low lowKnot lowRepeated
  have highEnough := repeated_length high highKnot highRepeated
  have lowParity : low.length % 2 = left % 2 := ClosurePermutation.word_length_parity_of_isKnot ⟨left,low⟩ lowKnot
  have highParity : high.length % 2 = right % 2 := ClosurePermutation.word_length_parity_of_isKnot ⟨right,high⟩ highKnot
  by_cases lowEdge : left = 1
  · exact .inl ((overlap_remove_small_low low high (by omega) lowUnit).trans
      (detectsUnknot_of_word_length_le_ten ⟨right,high⟩ highKnot highUnit (by change high.length ≤ 10; omega)))
  by_cases highEdge : right = 1
  · exact .inl ((overlap_remove_small_high low high (by omega) highUnit).trans
      (detectsUnknot_of_word_length_le_ten ⟨left,low⟩ lowKnot lowUnit (by change low.length ≤ 10; omega)))
  have twoLeft : left = 2 := by omega
  have twoRight : right = 2 := by omega
  subst left right
  by_cases lowFour : low.length = 4
  · exact .inl ((overlap_remove_doubled_low low high knot unit
      (four_are_doubled low lowKnot lowRepeated lowFour)).trans
      (TL₃.detectsUnknot_of_gaps_le_two ⟨2,high⟩ (by exact Nat.le_refl 2) highUnit))
  by_cases highFour : high.length = 4
  · exact .inl ((overlap_remove_doubled_high low high knot unit
      (four_are_doubled high highKnot highRepeated highFour)).trans
      (TL₃.detectsUnknot_of_gaps_le_two ⟨2,low⟩ (by exact Nat.le_refl 2) lowUnit))
  exact .inr ⟨rfl, rfl, by omega, by omega⟩

/-- The generator and cut restrictions on a twelve-crossing counterexample.
A separated word can only have a central six-by-six split. -/
def Core (w : BraidWord 4) : Prop :=
  (∀ i : Fin 4, 2 ≤ (w.map Crossing.index).count i) ∧
  ShortBoundarySigns ⟨4,w⟩ ∧
  ∀ split : Nat, 0 < split → split < 4 → SeparatedAt split w →
    split = 2 ∧ (w.filter fun c => c.index.val < 2).length = 6

private theorem separated_filter_length {left right : Nat}
    {w : BraidWord (left+right)} {low : BraidWord left} {high : BraidWord right}
    (grouped : (overlap low high).word.Perm w) :
    (w.filter fun c => c.index.val < left).length = low.length := by
  have eq := (grouped.filter fun c => decide (c.index.val < left)).length_eq
  refine eq.symm.trans ?_
  simp only [overlap, List.filter_append, List.filter_map]
  rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · intro c _
    have bound := c.index.isLt
    simp [liftCrossing, ResolutionColumnInterval.liftRow, show ¬ c.index.val + left < left by omega]
  · intro c _
    have bound := c.index.isLt
    simp [liftCrossing, ResolutionColumnInterval.liftRow, bound]

private theorem separated_word {left right : Nat} (w : BraidWord (left+right))
    (inside : 0 < left ∧ 0 < right) (width : left+right = 4) (length : w.length = 12)
    (knot : IsKnot ⟨left+right,w⟩) (unit : jonesCoefficient ⟨left+right,w⟩ = oneCoefficient)
    (repeated : ∀ i : Fin (left+right), 2 ≤ (w.map Crossing.index).count i)
    (cut : SeparatedAt left w) : IsUnknot ⟨left+right,w⟩ ∨
      (left = 2 ∧ (w.filter fun c => c.index.val < left).length = 6) := by
  obtain ⟨low, high, move, grouped⟩ := group_separated w cut
  have factorLengths : low.length+high.length = 12 := by
    have eq := grouped.length_eq.trans length
    simpa [overlap] using eq
  have counts' (i : Fin (left+right)) : 2 ≤ ((overlap low high).word.map Crossing.index).count i :=
    ((grouped.map Crossing.index).count_eq i).symm ▸ repeated i
  rcases separated_case low high inside width factorLengths
    (isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit) counts' with solved |
    ⟨center, _, six, _⟩
  · exact .inl (move.trans solved)
  · exact .inr ⟨center, (separated_filter_length grouped).trans six⟩

private theorem core_of_nontrivial (eleven : Eleven) (w : BraidWord 4) (length : w.length = 12)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient)
    (nontrivial : ¬ IsUnknot ⟨4,w⟩) : Core w := by
  let b : Braid := ⟨4,w⟩
  have noShort (small : Braid) (move : MarkovEquivalent b small) (short : small.word.length ≤ 11) : False :=
    nontrivial (move.trans (detects_short eleven small short (isKnot_of_markov move knot)
      ((jonesCoefficient_markov move).symm.trans unit)))
  have noSingleton (i : Fin 4) : (w.map Crossing.index).count i ≠ 1 := by
    intro once
    obtain ⟨small, _, shorter, move⟩ := collapse_singleton_at b i once
    exact noShort small move (by change small.word.length + 1 = w.length at shorter; omega)
  obtain ⟨extra, _, counts⟩ := GeneratorRepetition.extra_indices_after_two b knot noSingleton
  have repeated (i : Fin 4) : 2 ≤ (w.map Crossing.index).count i := by
    have count : (w.map Crossing.index).count i = 2 + extra.count i := counts i
    omega
  refine ⟨repeated, ?_, ?_⟩
  · intro i j adjacent outer twiceI fewJ
    by_cases twiceJ : (w.map Crossing.index).count j = 2
    · rcases BoundaryDouble.collapse_or_opposite_signs b knot i j adjacent outer twiceI twiceJ with
        ⟨small, _, shorter, move⟩ | ⟨s, signI, signJ⟩
      · exact False.elim (noShort small move (by change small.word.length + 1 = w.length at shorter; omega))
      · exact ⟨s, signI, fun _ => signJ⟩
    · rcases BoundaryDouble.collapse_or_homogeneous_of_neighbor_le_three b knot i j
        adjacent outer twiceI fewJ with ⟨small, _, shorter, move⟩ | ⟨s, signI⟩
      · exact False.elim (noShort small move (by change small.word.length + 1 = w.length at shorter; omega))
      · exact ⟨s, signI, fun h => False.elim (twiceJ h)⟩
  · intro split positive inside cut
    have positions : split = 1 ∨ split = 2 ∨ split = 3 := by omega
    rcases positions with rfl | rfl | rfl
    · rcases separated_word (left := 1) (right := 3) w (by decide) rfl length knot unit repeated cut with
        solved | ⟨center, _⟩
      · exact False.elim (nontrivial solved)
      · omega
    · exact (separated_word (left := 2) (right := 2) w (by decide) rfl length knot unit repeated cut).resolve_left nontrivial
    · rcases separated_word (left := 3) (right := 1) w (by decide) rfl length knot unit repeated cut with
        solved | ⟨center, _⟩
      · exact False.elim (nontrivial solved)
      · omega

/-- After the eleven-crossing case, every counterexample through twelve
crossings is already a five-strand twelve-letter core. -/
theorem counterexample_core (eleven : Eleven) (b : Braid) (length : b.word.length ≤ 12)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b) :
    b.gaps = 4 ∧ b.word.length = 12 ∧ ∃ w : BraidWord 4, b = ⟨4,w⟩ ∧ Core w := by
  have long : b.word.length = 12 := by
    have notShort : ¬ b.word.length ≤ 11 := fun h => nontrivial (detects_short eleven b h knot unit)
    omega
  have few : b.gaps < 6 := by
    apply Classical.byContradiction
    intro many
    exact nontrivial (detectsUnknot_of_excess_le_six b knot unit (by omega))
  have many : 2 < b.gaps := by
    apply Classical.byContradiction
    intro few
    exact nontrivial (TL₃.detectsUnknot_of_gaps_le_two b (by omega) unit)
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  have width : b.gaps = 4 := by omega
  obtain ⟨gaps, w⟩ := b
  change gaps = 4 at width
  subst gaps
  exact ⟨rfl, long, w, rfl, core_of_nontrivial eleven w long knot unit nontrivial⟩

/-- The core has precisely four extra letters beyond two of each generator. -/
theorem core_multiplicities (w : BraidWord 4) (length : w.length = 12)
    (knot : IsKnot ⟨4,w⟩) (core : Core w) :
    ∃ extra : List (Fin 4), extra.length = 4 ∧
      ∀ i : Fin 4, (w.map Crossing.index).count i = 2 + extra.count i := by
  obtain ⟨extra, size, counts⟩ := GeneratorRepetition.extra_indices_after_two ⟨4,w⟩ knot
    (fun i once => by have twice := core.1 i; change (w.map Crossing.index).count i = 1 at once; omega)
  change w.length = 8 + extra.length at size
  exact ⟨extra, by omega, counts⟩

/-- Once eleven crossings are settled, detection through twelve crossings
is equivalent to detection for the five-strand core. -/
theorem detects_through_twelve_iff_core (eleven : Eleven) :
    (∀ b : Braid, b.word.length ≤ 12 → IsKnot b →
      jonesCoefficient b = oneCoefficient → IsUnknot b) ↔
    (∀ w : BraidWord 4, w.length = 12 → Core w → IsKnot ⟨4,w⟩ →
      jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩) := by
  constructor
  · intro detect w length _ knot unit
    exact detect ⟨4,w⟩ (Nat.le_of_eq length) knot unit
  · intro detect b length knot unit
    apply Classical.byContradiction
    intro nontrivial
    obtain ⟨_, exactLength, w, rfl, core⟩ := counterexample_core eleven b length knot unit nontrivial
    exact nontrivial (detect w exactLength core knot unit)

end Jones.FiveStrandTwelve
