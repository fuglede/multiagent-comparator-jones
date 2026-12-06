import Proofs.ThirteenCrossingDetection

/-! Reduction of the fourteen-crossing problem to normalized five- and seven-strand words. -/

namespace Jones

open OverlapPartition SingletonCut BraidOrderSymmetry

/-- At the next crossing bound, singleton generators and short boundary moves
either give detection or leave a repeated word with the boundary sign conditions. -/
theorem reduce_to_repeated_core_at_length (limit : Nat)
    (detectShorter : ∀ a : Braid, a.word.length < limit → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ limit) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ (b.word.length = limit ∧ ShortBoundarySigns b ∧
      (∀ i : Fin b.gaps, 2 ≤ (b.word.map Crossing.index).count i) ∧ ¬ IsUnknot b) := by
  by_cases short : b.word.length < limit
  · exact .inl (detectShorter b short knot unit)
  classical
  by_cases solved : IsUnknot b
  · exact .inl solved
  have shorten (a : Braid) (move : MarkovEquivalent b a) (less : a.word.length + 1 = b.word.length) :
      IsUnknot b :=
    move.trans (detectShorter a (by omega) (isKnot_of_markov move knot)
      ((jonesCoefficient_markov move).symm.trans unit))
  have noSingleton (i : Fin b.gaps) : (b.word.map Crossing.index).count i ≠ 1 := by
    intro once
    obtain ⟨a, _, less, move⟩ := collapse_singleton_at b i once
    exact solved (shorten a move less)
  obtain ⟨extra, _, counts⟩ := GeneratorRepetition.extra_indices_after_two b knot noSingleton
  have repeated (i : Fin b.gaps) : 2 ≤ (b.word.map Crossing.index).count i := by
    rw [counts]
    omega
  refine .inr ⟨by omega, ?_, repeated, solved⟩
  intro i j adjacent onlyNeighbor doubled fewJ
  by_cases doubleJ : (b.word.map Crossing.index).count j = 2
  · rcases BoundaryDouble.collapse_or_opposite_signs b knot i j adjacent onlyNeighbor doubled doubleJ with
      ⟨a, _, less, move⟩ | ⟨s, signI, signJ⟩
    · exact (solved (shorten a move less)).elim
    · exact ⟨s, signI, fun _ => signJ⟩
  · rcases BoundaryDouble.collapse_or_homogeneous_of_neighbor_le_three b knot i j
      adjacent onlyNeighbor doubled fewJ with ⟨a, _, less, move⟩ | ⟨s, signI⟩
    · exact (solved (shorten a move less)).elim
    · exact ⟨s, signI, fun h => (doubleJ h).elim⟩

namespace FourteenCrossing

private theorem detect_overlap_of_split_ne_three_three
    (low : BraidWord left) (high : BraidWord right) (positive : 0 < left ∧ 0 < right)
    (width : left+right = 4 ∨ left+right = 6) (split : left ≠ 3 ∨ right ≠ 3)
    (length : low.length+high.length ≤ 14)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (repeated : ∀ i, 2 ≤ ((overlap low high).word.map Crossing.index).count i) :
    IsUnknot (overlap low high) := by
  obtain ⟨kl, kh, ul, uh⟩ := overlap_unit_knot_factors low high knot unit
  have lowRepeated (i : Fin left) : 2 ≤ (low.map Crossing.index).count i :=
    overlap_count_lower low high i ▸ repeated _
  have highRepeated (i : Fin right) : 2 ≤ (high.map Crossing.index).count i :=
    overlap_count_upper low high i ▸ repeated _
  have lowSize := repeat_lower_bound low kl lowRepeated
  have highSize := repeat_lower_bound high kh highRepeated
  have lowDone (move : MarkovEquivalent (overlap low high) ⟨left,low⟩) :
      IsUnknot (overlap low high) :=
    move.trans (ThirteenCrossing.detects_for_word_length_le_thirteen ⟨left,low⟩
      (by change low.length ≤ 13; omega) kl ul)
  have highDone (move : MarkovEquivalent (overlap low high) ⟨right,high⟩) :
      IsUnknot (overlap low high) :=
    move.trans (ThirteenCrossing.detects_for_word_length_le_thirteen ⟨right,high⟩
      (by change high.length ≤ 13; omega) kh uh)
  by_cases lowSmall : left ≤ 1
  · exact highDone (overlap_remove_small_low low high lowSmall ul)
  by_cases highSmall : right ≤ 1
  · exact lowDone (overlap_remove_small_high low high highSmall uh)
  have lowParity := ClosurePermutation.word_length_parity_of_isKnot ⟨left,low⟩ kl
  have highParity := ClosurePermutation.word_length_parity_of_isKnot ⟨right,high⟩ kh
  change low.length % 2 = left % 2 at lowParity
  change high.length % 2 = right % 2 at highParity
  have smaller : (left = 2 ∧ (low.length = 4 ∨ low.length = 6)) ∨
      (right = 2 ∧ (high.length = 4 ∨ high.length = 6)) := by omega
  rcases smaller with ⟨rfl, four | six⟩ | ⟨rfl, four | six⟩
  · exact highDone (overlap_remove_doubled_low low high knot unit (doubled_length_four low kl lowRepeated four))
  · exact highDone (overlap_remove_six_low low high six knot unit)
  · exact lowDone (overlap_remove_doubled_high low high knot unit (doubled_length_four high kh highRepeated four))
  · exact lowDone (overlap_remove_six_high low high six knot unit)

/-- A separated fourteen-crossing knot is detected whenever its repeated
factors do not both have four strands. -/
theorem detect_separated_of_split_ne_three_three
    (w : BraidWord n) (width : n = 4 ∨ n = 6) (length : w.length ≤ 14)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (repeated : ∀ i, 2 ≤ (w.map Crossing.index).count i)
    (cut : Nat) (inside : 0 < cut ∧ cut < n) (separated : SeparatedAt cut w)
    (split : cut ≠ 3 ∨ n-cut ≠ 3) : IsUnknot ⟨n,w⟩ := by
  generalize difference : n-cut = right at split
  have widthEq : n = cut+right := by omega
  have positiveRight : 0 < right := by omega
  subst n
  obtain ⟨low, high, move, perm⟩ := group_separated (left := cut) (right := right) w separated
  have size : low.length+high.length = w.length := by
    simpa only [overlap, List.length_append, List.length_map] using perm.length_eq
  have repeated' (i : Fin (cut+right)) : 2 ≤ ((overlap low high).word.map Crossing.index).count i :=
    ((perm.map (fun c : Crossing (cut+right) => c.index)).count_eq i).symm ▸ repeated i
  exact move.trans (detect_overlap_of_split_ne_three_three low high ⟨inside.1,positiveRight⟩
    width split (size ▸ length) (isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit) repeated')

/-- Repeated generators on a separated seven-strand knot of length fourteen
force two seven-crossing factors at the middle split. -/
theorem middle_split_factors (w : BraidWord 6) (length : w.length ≤ 14)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (repeated : ∀ i, 2 ≤ (w.map Crossing.index).count i) (separated : SeparatedAt 3 w) :
    ∃ low high : BraidWord 3, MarkovEquivalent ⟨6,w⟩ (overlap low high) ∧
      low.length = 7 ∧ high.length = 7 ∧
      IsKnot ⟨3,low⟩ ∧ IsKnot ⟨3,high⟩ ∧
      jonesCoefficient ⟨3,low⟩ = oneCoefficient ∧ jonesCoefficient ⟨3,high⟩ = oneCoefficient ∧
      (∀ i, 2 ≤ (low.map Crossing.index).count i) ∧ (∀ i, 2 ≤ (high.map Crossing.index).count i) := by
  obtain ⟨low, high, move, perm⟩ := group_separated (left := 3) (right := 3) w separated
  have size : low.length+high.length = w.length := by
    simpa only [overlap, List.length_append, List.length_map] using perm.length_eq
  have repeated' (i : Fin 6) : 2 ≤ ((overlap low high).word.map Crossing.index).count i :=
    ((perm.map (fun c : Crossing 6 => c.index)).count_eq i).symm ▸ repeated i
  obtain ⟨kl, kh, ul, uh⟩ := overlap_unit_knot_factors low high (isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit)
  have lowRepeated (i : Fin 3) : 2 ≤ (low.map Crossing.index).count i :=
    overlap_count_lower low high i ▸ repeated' _
  have highRepeated (i : Fin 3) : 2 ≤ (high.map Crossing.index).count i :=
    overlap_count_upper low high i ▸ repeated' _
  have lowSize := repeat_lower_bound low kl lowRepeated
  have highSize := repeat_lower_bound high kh highRepeated
  have lowParity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,low⟩ kl
  have highParity := ClosurePermutation.word_length_parity_of_isKnot ⟨3,high⟩ kh
  change low.length % 2 = 3 % 2 at lowParity
  change high.length % 2 = 3 % 2 at highParity
  exact ⟨low, high, move, by omega, by omega, kl, kh, ul, uh, lowRepeated, highRepeated⟩

open AdjacentProjection in
/-- Reduce an unresolved fourteen-crossing case to a normal word of width five
or seven. A separation can only split a seven-strand word at its middle. -/
theorem reduce_to_normal_core_with_minimum
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ a : Braid, a.word.length = 14 ∧ (a.gaps = 4 ∨ a.gaps = 6) ∧
      IsNormal a.word ∧ IsLeastNormal a.word ∧ IsLeastDetectionOrder a.word ∧
      symmetryMinimum a.gaps (unsigned a.word) = true ∧ reversalMinimum a.gaps (unsigned a.word) = true ∧
      IsKnot a ∧ jonesCoefficient a = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot a) ∧ ShortBoundarySigns a ∧
      (∀ split : Nat, 0 < split ∧ split < a.gaps → SeparatedAt split a.word → a.gaps = 6 ∧ split = 3) ∧
      ∃ extra : List (Fin a.gaps), extra.length = 14 - 2*a.gaps ∧
        ∀ i : Fin a.gaps, (a.word.map Crossing.index).count i = 2 + extra.count i := by
  obtain ⟨n,w⟩ := b
  obtain ⟨v,size,normal,least,symmetry,reversal,vKnot,vJones,equiv,minimum⟩ :=
    leastNormalReversalReflection_with_minimum w knot
  have vUnit := vJones.trans unit
  have bounded : (⟨n,v⟩ : Braid).word.length ≤ 14 := size ▸ length
  have smaller (a : Braid) (short : a.word.length < 14) (aKnot : IsKnot a)
      (aUnit : jonesCoefficient a = oneCoefficient) : IsUnknot a :=
    ThirteenCrossing.detects_for_word_length_le_thirteen a (by omega) aKnot aUnit
  rcases reduce_to_repeated_core_at_length 14 smaller ⟨n,v⟩ bounded vKnot vUnit with done |
    ⟨exactSize, ends, repeated, unresolved⟩
  · exact .inl (equiv.mpr done)
  by_cases few : n ≤ 2
  · exact .inl (equiv.mpr (TL₃.detectsUnknot_of_gaps_le_two ⟨n,v⟩ few vUnit))
  by_cases wide : 8 ≤ n
  · exact .inl (equiv.mpr (detectsUnknot_of_excess_le_six ⟨n,v⟩ vKnot vUnit (by
      change v.length ≤ n+6
      change v.length = 14 at exactSize
      omega)))
  have parity := ClosurePermutation.word_length_parity_of_isKnot ⟨n,v⟩ vKnot
  change v.length % 2 = n % 2 at parity
  change v.length = 14 at exactSize
  have width : n = 4 ∨ n = 6 := by omega
  obtain ⟨extra,count,each⟩ := GeneratorRepetition.extra_indices_after_two ⟨n,v⟩ vKnot
    (fun i once => by have h := repeated i; omega)
  have extraSize : extra.length = 14 - 2*n := by
    change v.length = 2*n + extra.length at count
    omega
  refine .inr ⟨⟨n,v⟩,exactSize,width,normal,least,minimum,symmetry,reversal,vKnot,vUnit,equiv,ends,?_,
    extra,extraSize,each⟩
  intro cut inside separated
  by_cases middle : n = 6 ∧ cut = 3
  · exact middle
  have split : cut ≠ 3 ∨ n-cut ≠ 3 := by omega
  exact (unresolved (detect_separated_of_split_ne_three_three v width (by omega) vKnot vUnit
    repeated cut inside separated split)).elim

open AdjacentProjection in
theorem reduce_to_normal_core
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ a : Braid, a.word.length = 14 ∧ (a.gaps = 4 ∨ a.gaps = 6) ∧
      IsNormal a.word ∧ IsLeastNormal a.word ∧
      symmetryMinimum a.gaps (unsigned a.word) = true ∧ reversalMinimum a.gaps (unsigned a.word) = true ∧
      IsKnot a ∧ jonesCoefficient a = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot a) ∧ ShortBoundarySigns a ∧
      (∀ split : Nat, 0 < split ∧ split < a.gaps → SeparatedAt split a.word → a.gaps = 6 ∧ split = 3) ∧
      ∃ extra : List (Fin a.gaps), extra.length = 14 - 2*a.gaps ∧
        ∀ i : Fin a.gaps, (a.word.map Crossing.index).count i = 2 + extra.count i := by
  rcases reduce_to_normal_core_with_minimum b length knot unit with done |
    ⟨a,size,width,normal,least,_,symmetry,reversal,aKnot,aUnit,equiv,ends,middle,extra⟩
  · exact .inl done
  · exact .inr ⟨a,size,width,normal,least,symmetry,reversal,aKnot,aUnit,equiv,ends,middle,extra⟩

end FourteenCrossing
end Jones
