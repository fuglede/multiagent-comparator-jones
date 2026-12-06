import Proofs.TwelveCrossingReduction
import Proofs.ProjectionOrderSymmetry

/-! Conditional reduction of the thirteen-crossing bound to unseparated
four- and six-strand words. -/

namespace Jones

open OverlapPartition SingletonCut BraidOrderSymmetry HorizontalReflection

private theorem knot_reverseReflect {b : Braid} (knot : IsKnot b) :
    IsKnot (reverseReflect b) := by
  obtain ⟨n,w⟩ := b
  have reversed := (isKnot_reverseWord_iff ⟨n,w⟩).mpr knot
  change componentCount ((w.reverse.map reflectCrossing).map fun c => (c.index, Routing.crossed)) = 1
  change componentCount (w.reverse.map fun c => (c.index, Routing.crossed)) = 1 at reversed
  have invariant : componentCount ((w.reverse.map reflectCrossing).map fun c => (c.index, Routing.crossed)) =
      componentCount (w.reverse.map fun c => (c.index, Routing.crossed)) := by
    simpa only [List.map_map, Function.comp_def, reflectRow, reflectCrossing] using
      componentCount_reflect (w.reverse.map fun c => (c.index, Routing.crossed))
  exact invariant.trans reversed

private theorem jonesCoefficient_reverseReflect (b : Braid) :
    jonesCoefficient (reverseReflect b) = jonesCoefficient b := by
  obtain ⟨n,w⟩ := b
  exact (jonesCoefficient_reflect w.reverse).trans (jonesCoefficient_reverseWord ⟨n,w⟩)

/-- Remove a six-crossing three-strand upper factor of a unit-Jones knot. -/
theorem overlap_remove_six_high (low : BraidWord left) (high : BraidWord 2)
    (length : high.length = 6) (knot : IsKnot (overlap low high))
    (unit : jonesCoefficient (overlap low high) = oneCoefficient) :
    MarkovEquivalent (overlap low high) ⟨left,low⟩ := by
  have turnedKnot := knot_reverseReflect knot
  have turnedUnit := (jonesCoefficient_reverseReflect (overlap low high)).trans unit
  rw [reverseReflect_overlap] at turnedKnot turnedUnit
  have remove := overlap_remove_six_low (high.reverse.map reflectCrossing)
    (low.reverse.map reflectCrossing) (by simpa only [List.length_map, List.length_reverse] using length)
    turnedKnot turnedUnit
  rw [← reverseReflect_overlap] at remove
  have reflected := markov_reverseReflect remove
  change MarkovEquivalent (reverseReflect (reverseReflect (overlap low high)))
    (reverseReflect (reverseReflect ⟨left,low⟩)) at reflected
  simpa only [reverseReflect_twice] using reflected

/-- Repeated generators in a four-crossing three-strand knot occur exactly twice. -/
theorem doubled_length_four (w : BraidWord 2) (knot : IsKnot ⟨2,w⟩)
    (repeated : ∀ i, 2 ≤ (w.map Crossing.index).count i) (length : w.length = 4) :
    ∀ i, (w.map Crossing.index).count i = 2 := by
  obtain ⟨extra,count,each⟩ := GeneratorRepetition.extra_indices_after_two ⟨2,w⟩ knot
    (fun i once => by have h := repeated i; change (w.map Crossing.index).count i = 1 at once; omega)
  change w.length = 4 + extra.length at count
  have empty : extra = [] := List.eq_nil_of_length_eq_zero (by omega)
  intro i
  simpa [empty] using each i

/-- A word with every generator repeated has at least twice as many letters as gaps. -/
theorem repeat_lower_bound (w : BraidWord n) (knot : IsKnot ⟨n,w⟩)
    (repeated : ∀ i, 2 ≤ (w.map Crossing.index).count i) : 2*n ≤ w.length :=
  GeneratorRepetition.length_ge_twice_gaps_of_no_singletons ⟨n,w⟩ knot
    (fun i once => by
      have count := repeated i
      change (w.map Crossing.index).count i = 1 at once
      omega)

private theorem detect_thirteen_overlap
    (detectTwelve : ∀ a : Braid, a.word.length ≤ 12 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (low : BraidWord left) (high : BraidWord right) (positive : 0 < left ∧ 0 < right)
    (width : left+right = 3 ∨ left+right = 5) (length : low.length+high.length ≤ 13)
    (knot : IsKnot (overlap low high)) (unit : jonesCoefficient (overlap low high) = oneCoefficient)
    (repeated : ∀ i, 2 ≤ ((overlap low high).word.map Crossing.index).count i) :
    IsUnknot (overlap low high) := by
  obtain ⟨kl,kh,ul,uh⟩ := overlap_unit_knot_factors low high knot unit
  have lowRepeated (i : Fin left) : 2 ≤ (low.map Crossing.index).count i :=
    overlap_count_lower low high i ▸ repeated _
  have highRepeated (i : Fin right) : 2 ≤ (high.map Crossing.index).count i :=
    overlap_count_upper low high i ▸ repeated _
  have lowSize := repeat_lower_bound low kl lowRepeated
  have highSize := repeat_lower_bound high kh highRepeated
  have lowDone (move : MarkovEquivalent (overlap low high) ⟨left,low⟩) :
      IsUnknot (overlap low high) :=
    move.trans (detectTwelve ⟨left,low⟩ (by change low.length ≤ 12; omega) kl ul)
  have highDone (move : MarkovEquivalent (overlap low high) ⟨right,high⟩) :
      IsUnknot (overlap low high) :=
    move.trans (detectTwelve ⟨right,high⟩ (by change high.length ≤ 12; omega) kh uh)
  by_cases lowSmall : left ≤ 1
  · exact highDone (overlap_remove_small_low low high lowSmall ul)
  by_cases highSmall : right ≤ 1
  · exact lowDone (overlap_remove_small_high low high highSmall uh)
  have lowParity := ClosurePermutation.word_length_parity_of_isKnot ⟨left,low⟩ kl
  have highParity := ClosurePermutation.word_length_parity_of_isKnot ⟨right,high⟩ kh
  change low.length % 2 = left % 2 at lowParity
  change high.length % 2 = right % 2 at highParity
  have smaller : left = 2 ∨ right = 2 := by omega
  rcases smaller with rfl | rfl
  · by_cases four : low.length = 4
    · exact highDone (overlap_remove_doubled_low low high knot unit (doubled_length_four low kl lowRepeated four))
    · exact highDone (overlap_remove_six_low low high (by omega) knot unit)
  · by_cases four : high.length = 4
    · exact lowDone (overlap_remove_doubled_high low high knot unit (doubled_length_four high kh highRepeated four))
    · exact lowDone (overlap_remove_six_high low high (by omega) knot unit)

/-- A separated thirteen-crossing, four- or six-strand knot with repeated
generators is detected using the twelve-crossing theorem. -/
theorem detect_thirteen_separated
    (detectTwelve : ∀ a : Braid, a.word.length ≤ 12 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (w : BraidWord n) (width : n = 3 ∨ n = 5) (length : w.length ≤ 13)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient)
    (repeated : ∀ i, 2 ≤ (w.map Crossing.index).count i)
    (cut : Nat) (inside : 0 < cut ∧ cut < n) (separated : SeparatedAt cut w) :
    IsUnknot ⟨n,w⟩ := by
  generalize difference : n-cut = right
  have widthEq : n = cut+right := by omega
  subst n
  obtain ⟨low,high,move,perm⟩ := group_separated (left := cut) (right := right) w separated
  have size : low.length+high.length = w.length := by
    simpa only [overlap, List.length_append, List.length_map] using perm.length_eq
  have smaller : low.length+high.length ≤ 13 := by
    rwa [size]
  have repeated' (i : Fin (cut+right)) : 2 ≤ ((overlap low high).word.map Crossing.index).count i :=
    ((perm.map (fun c : Crossing (cut+right) => c.index)).count_eq i).symm ▸ repeated i
  exact move.trans (detect_thirteen_overlap detectTwelve low high ⟨inside.1,by omega⟩ width smaller
    (isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit) repeated')

/-- Given detection through twelve crossings, the next bound reduces to an
unseparated four- or six-strand word with every generator repeated and the
short boundary sign conditions. -/
theorem reduce_thirteen_to_nonseparated_core
    (detectTwelve : ∀ a : Braid, a.word.length ≤ 12 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      (b.word.length = 13 ∧ (b.gaps = 3 ∨ b.gaps = 5) ∧ ShortBoundarySigns b ∧
        (∀ i : Fin b.gaps, 2 ≤ (b.word.map Crossing.index).count i) ∧
        ∀ split : Nat, 0 < split ∧ split < b.gaps → ¬ SeparatedAt split b.word) := by
  by_cases short : b.word.length ≤ 12
  · exact .inl (detectTwelve b short knot unit)
  by_cases wide : 7 ≤ b.gaps
  · exact .inl (detectsUnknot_of_excess_le_six b knot unit (by omega))
  by_cases few : b.gaps ≤ 2
  · exact .inl (TL₃.detectsUnknot_of_gaps_le_two b few unit)
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  have width : b.gaps = 3 ∨ b.gaps = 5 := by omega
  have size : b.word.length = 13 := by omega
  have shorter (a : Braid) (move : MarkovEquivalent b a) (less : a.word.length + 1 = b.word.length) :
      IsUnknot b :=
    move.trans (detectTwelve a (by omega) (isKnot_of_markov move knot)
      ((jonesCoefficient_markov move).symm.trans unit))
  classical
  by_cases solved : IsUnknot b
  · exact .inl solved
  have noSingleton (i : Fin b.gaps) : (b.word.map Crossing.index).count i ≠ 1 := by
    intro once
    obtain ⟨a,_,less,move⟩ := SingletonCut.collapse_singleton_at b i once
    exact solved (shorter a move less)
  obtain ⟨extra,_,counts⟩ := GeneratorRepetition.extra_indices_after_two b knot noSingleton
  have repeated (i : Fin b.gaps) : 2 ≤ (b.word.map Crossing.index).count i := by
    rw [counts]
    omega
  refine .inr ⟨size,width,?_,repeated,?_⟩
  · intro i j adjacent onlyNeighbor doubled fewJ
    by_cases doubleJ : (b.word.map Crossing.index).count j = 2
    · rcases BoundaryDouble.collapse_or_opposite_signs b knot i j adjacent onlyNeighbor doubled doubleJ with
        ⟨a,_,less,move⟩ | ⟨s,signI,signJ⟩
      · exact False.elim (solved (shorter a move less))
      · exact ⟨s,signI,fun _ => signJ⟩
    · rcases BoundaryDouble.collapse_or_homogeneous_of_neighbor_le_three b knot i j
        adjacent onlyNeighbor doubled fewJ with ⟨a,_,less,move⟩ | ⟨s,signI⟩
      · exact False.elim (solved (shorter a move less))
      · exact ⟨s,signI,fun h => False.elim (doubleJ h)⟩
  · intro split inside separated
    exact solved (detect_thirteen_separated detectTwelve b.word width length knot unit repeated split inside separated)

open AdjacentProjection in
/-- Choose a normal representative for the thirteen-crossing core, with
checked rotation, reflection, and reversal bounds on its unsigned order. -/
theorem reduce_thirteen_to_normal_core
    (detectTwelve : ∀ a : Braid, a.word.length ≤ 12 → IsKnot a →
      jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ a : Braid, a.word.length = 13 ∧ (a.gaps = 3 ∨ a.gaps = 5) ∧
      IsNormal a.word ∧ IsLeastNormal a.word ∧
      symmetryMinimum a.gaps (unsigned a.word) = true ∧ reversalMinimum a.gaps (unsigned a.word) = true ∧
      IsKnot a ∧ jonesCoefficient a = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot a) ∧ ShortBoundarySigns a ∧
      (∀ split : Nat, 0 < split ∧ split < a.gaps → ¬ SeparatedAt split a.word) ∧
      ∃ extra : List (Fin a.gaps), extra.length = 13 - 2*a.gaps ∧
        ∀ i : Fin a.gaps, (a.word.map Crossing.index).count i = 2 + extra.count i := by
  obtain ⟨n,w⟩ := b
  obtain ⟨v,size,normal,least,symmetry,reversal,vKnot,vJones,equiv⟩ := leastNormalReversalReflection w knot
  have vUnit := vJones.trans unit
  have bounded : (⟨n,v⟩ : Braid).word.length ≤ 13 := size ▸ length
  rcases reduce_thirteen_to_nonseparated_core detectTwelve ⟨n,v⟩ bounded vKnot vUnit with done |
    ⟨exactSize,width,ends,repeated,unseparated⟩
  · exact .inl (equiv.mpr done)
  · obtain ⟨extra,count,each⟩ := GeneratorRepetition.extra_indices_after_two ⟨n,v⟩ vKnot
      (fun i once => by have h := repeated i; omega)
    have extraSize : extra.length = 13 - 2*n := by
      change v.length = 2*n + extra.length at count
      change v.length = 13 at exactSize
      omega
    exact .inr ⟨⟨n,v⟩,exactSize,width,normal,least,symmetry,reversal,vKnot,vUnit,equiv,ends,
      unseparated,extra,extraSize,each⟩

end Jones
