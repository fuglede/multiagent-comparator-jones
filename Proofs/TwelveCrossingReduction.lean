import Proofs.SixExcessDetection
import Proofs.SixCrossingOverlapFactor

/-! A five-strand core for the next crossing bound. -/
namespace Jones

open OverlapPartition

/-- An eleven-crossing detector leaves only five strands at twelve crossings.
Singleton and short doubled boundary reductions return to the eleven-crossing bound. -/
theorem reduce_twelve_to_five_strand_core
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ (b.gaps = 4 ∧ b.word.length = 12 ∧ ShortBoundarySigns b ∧
      ∃ extra : List (Fin b.gaps), extra.length = 4 ∧
        ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i = 2 + extra.count i) := by
  by_cases short : b.word.length ≤ 11
  · exact .inl (detectEleven b short knot unit)
  by_cases wide : 6 ≤ b.gaps
  · exact .inl (detectsUnknot_of_excess_le_six b knot unit (by omega))
  by_cases few : b.gaps ≤ 2
  · exact .inl (TL₃.detectsUnknot_of_gaps_le_two b few unit)
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  have gaps : b.gaps = 4 := by omega
  have size : b.word.length = 12 := by omega
  have shorter (a : Braid) (move : MarkovEquivalent b a) (less : a.word.length + 1 = b.word.length) :
      IsUnknot b :=
    move.trans (detectEleven a (by omega) (SingletonCut.isKnot_of_markov move knot)
      ((jonesCoefficient_markov move).symm.trans unit))
  classical
  by_cases solved : IsUnknot b
  · exact .inl solved
  have noSingleton (i : Fin b.gaps) : (b.word.map Crossing.index).count i ≠ 1 := by
    intro once
    obtain ⟨a,_,less,move⟩ := SingletonCut.collapse_singleton_at b i once
    exact solved (shorter a move less)
  obtain ⟨extra,count,each⟩ := GeneratorRepetition.extra_indices_after_two b knot noSingleton
  refine .inr ⟨gaps,size,?_,extra,by omega,each⟩
  intro i j adjacent onlyNeighbor doubled fewJ
  by_cases doubleJ : (b.word.map Crossing.index).count j = 2
  · rcases BoundaryDouble.collapse_or_opposite_signs b knot i j adjacent onlyNeighbor doubled doubleJ with
      ⟨a,_,less,move⟩ | ⟨s,signI,signJ⟩
    · exact False.elim (solved (shorter a move less))
    · exact ⟨s,signI,fun _ => signJ⟩
  · rcases BoundaryDouble.collapse_or_homogeneous_of_neighbor_le_three b knot i j
      adjacent onlyNeighbor doubled fewJ with ⟨a,_,less,move⟩ | ⟨s,signI⟩
    · exact False.elim (solved (shorter a move less))
    · exact ⟨s,signI,fun h => False.elim (doubleJ h)⟩

open SingletonCut

private theorem overlap_length (low : BraidWord left) (high : BraidWord right) :
    (overlap low high).word.length = low.length + high.length := by
  simp [overlap]

private theorem double_of_length_four (w : BraidWord 2) (knot : IsKnot ⟨2,w⟩)
    (repeated : ∀ i : Fin 2, 2 ≤ (w.map Crossing.index).count i) (length : w.length = 4) :
    ∀ i : Fin 2, (w.map Crossing.index).count i = 2 := by
  obtain ⟨extra,count,each⟩ := GeneratorRepetition.extra_indices_after_two ⟨2,w⟩ knot
      (fun i once => by have h := repeated i; change (w.map Crossing.index).count i = 1 at once; omega)
  change w.length = 4 + extra.length at count
  have empty : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
  intro i
  simpa [empty] using each i

/-- A separated five-strand word at this bound with every generator repeated
is detected by reducing one of its two overlapping factors. -/
theorem detects_five_strand_separated (w : BraidWord n) (four : n = 4)
    (length : w.length ≤ 12) (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (repeated : ∀ i : Fin n, 2 ≤ (w.map Crossing.index).count i)
    (cut : Nat) (inside : 0 < cut ∧ cut < n) (separated : SeparatedAt cut w) :
    IsUnknot ⟨n,w⟩ := by
  generalize difference : n - cut = right
  have width : cut + right = 4 := by omega
  have lower (low : BraidWord cut) (high : BraidWord right)
      (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
      (length : low.length + high.length ≤ 12)
      (repeated : ∀ i : Fin (cut + right),
        2 ≤ ((overlap low high).word.map Crossing.index).count i) :
      IsUnknot (overlap low high) := by
    obtain ⟨kl,kh,ul,uh⟩ := overlap_unit_knot_factors low high knot unit
    have lowRepeated (i : Fin cut) : 2 ≤ (low.map Crossing.index).count i :=
      overlap_count_lower low high i ▸ repeated _
    have highRepeated (i : Fin right) : 2 ≤ (high.map Crossing.index).count i :=
      overlap_count_upper low high i ▸ repeated _
    have lowSize := GeneratorRepetition.length_ge_twice_gaps_of_no_singletons ⟨cut,low⟩ kl
      (fun i once => by have h := lowRepeated i; change (low.map Crossing.index).count i = 1 at once; omega)
    have highSize := GeneratorRepetition.length_ge_twice_gaps_of_no_singletons ⟨right,high⟩ kh
      (fun i once => by have h := highRepeated i; change (high.map Crossing.index).count i = 1 at once; omega)
    change 2*cut ≤ low.length at lowSize
    change 2*right ≤ high.length at highSize
    by_cases smallL : cut = 1
    · exact (overlap_remove_small_low low high (by omega) ul).trans
        (detectsUnknot_of_word_length_le_ten ⟨right,high⟩ kh uh (by change high.length ≤ 10; omega))
    by_cases smallR : right = 1
    · exact (overlap_remove_small_high low high (by omega) uh).trans
        (detectsUnknot_of_word_length_le_ten ⟨cut,low⟩ kl ul (by change low.length ≤ 10; omega))
    have leftTwo : cut = 2 := by omega
    have rightTwo : right = 2 := by omega
    subst cut right
    by_cases fourL : low.length = 4
    · exact (overlap_remove_doubled_low low high knot unit
        (double_of_length_four low kl lowRepeated fourL)).trans
        (TL₃.threeStrand_detects_unknot high uh)
    by_cases fourR : high.length = 4
    · exact (overlap_remove_doubled_high low high knot unit
        (double_of_length_four high kh highRepeated fourR)).trans
        (TL₃.threeStrand_detects_unknot low ul)
    have parityL := ClosurePermutation.word_length_parity_of_isKnot ⟨2,low⟩ kl
    have parityR := ClosurePermutation.word_length_parity_of_isKnot ⟨2,high⟩ kh
    change low.length % 2 = 2 % 2 at parityL
    change high.length % 2 = 2 % 2 at parityR
    exact (overlap_remove_six_low low high (by omega) knot unit).trans
      (TL₃.threeStrand_detects_unknot high uh)
  have nWidth : n = cut + right := by omega
  cases nWidth
  obtain ⟨low,high,move,perm⟩ := group_separated (left := cut) (right := right) w separated
  have size := perm.length_eq
  rw [overlap_length] at size
  have repeated' (i : Fin (cut + right)) :
      2 ≤ ((overlap low high).word.map Crossing.index).count i :=
    ((perm.map (fun c : Crossing (cut + right) => c.index)).count_eq i).symm ▸ repeated i
  exact move.trans (lower low high (isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit) (size.symm ▸ length) repeated')

/-- At the next crossing bound every undetected five-strand core has no
separated pair of neighboring generators. -/
theorem reduce_twelve_to_nonseparated_core
    (detectEleven : ∀ a : Braid, a.word.length ≤ 11 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 12) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ (b.gaps = 4 ∧ b.word.length = 12 ∧ ShortBoundarySigns b ∧
      (∀ split : Nat, 0 < split ∧ split < b.gaps → ¬ SeparatedAt split b.word) ∧
      ∃ extra : List (Fin b.gaps), extra.length = 4 ∧
        ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i = 2 + extra.count i) := by
  rcases reduce_twelve_to_five_strand_core detectEleven b length knot unit with done |
    ⟨width,size,signs,extra,extras,counts⟩
  · exact .inl done
  classical
  by_cases separated : ∃ split : Nat, (0 < split ∧ split < b.gaps) ∧ SeparatedAt split b.word
  · obtain ⟨split,inside,ordered⟩ := separated
    exact .inl (detects_five_strand_separated b.word width length knot unit
      (fun i => by rw [counts i]; omega) split inside ordered)
  · exact .inr ⟨width,size,signs,fun split inside cut => separated ⟨split,inside,cut⟩,extra,extras,counts⟩

end Jones
