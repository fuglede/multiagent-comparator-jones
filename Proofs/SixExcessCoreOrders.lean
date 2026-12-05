import Proofs.SixExcessTraces

/-!
# Multiplicities, adjacent cyclic orders, and boundary signs in the
remaining six-excess families

Minimizing width while preserving crossing excess lets the singleton
and boundary reductions apply simultaneously.
-/

namespace Jones.OverlapPartition

open SingletonCut

/-- Minimize the gap count among Markov-equivalent representatives
at the original crossing excess. -/
theorem minimize_width_at_same_excess (b : Braid) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.gaps ≤ b.gaps ∧
      small.word.length + b.gaps = b.word.length + small.gaps ∧
      ∀ a : Braid, MarkovEquivalent small a →
        a.word.length + small.gaps = small.word.length + a.gaps → small.gaps ≤ a.gaps := by
  classical
  by_cases narrower : ∃ a : Braid, MarkovEquivalent b a ∧ a.gaps < b.gaps ∧
      a.word.length + b.gaps = b.word.length + a.gaps
  · obtain ⟨a,move,less,same⟩ := narrower
    obtain ⟨small,rest,width,excess,minimal⟩ := minimize_width_at_same_excess a
    exact ⟨small,move.trans rest,by omega,by omega,minimal⟩
  · refine ⟨b,.refl _,Nat.le_refl _,rfl,?_⟩
    intro a move same
    apply Classical.byContradiction
    intro opposite
    exact narrower ⟨a,move,by omega,same⟩
termination_by b.gaps

/-- At the remaining widths, six excess crossings give one extra
occurrence on six strands or two on five strands. The two extra
occurrences may belong to the same generator. -/
theorem six_excess_core_multiplicities (b : Braid) (knot : IsKnot b)
    (width : 4 ≤ b.gaps ∧ b.gaps ≤ 5) (length : b.word.length = b.gaps+6)
    (repeated : ∀ i : Fin b.gaps, 2 ≤ (b.word.map Crossing.index).count i) :
    (b.gaps = 5 ∧ ∃ q : Fin b.gaps, ∀ i : Fin b.gaps,
      (b.word.map Crossing.index).count i = 2 + if i = q then 1 else 0) ∨
    (b.gaps = 4 ∧ ∃ q r : Fin b.gaps, ∀ i : Fin b.gaps,
      (b.word.map Crossing.index).count i = 2 + (if i = q then 1 else 0) + (if i = r then 1 else 0)) := by
  obtain ⟨extra,size,counts⟩ := GeneratorRepetition.extra_indices_after_two b knot
    (fun i once => by have twice := repeated i; omega)
  have single (i j : Fin b.gaps) : ([j] : List (Fin b.gaps)).count i = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp
    · simp [h,Ne.symm h]
  by_cases five : b.gaps = 5
  · have one : extra.length = 1 := by omega
    obtain ⟨q,rfl⟩ := List.length_eq_one_iff.mp one
    refine .inl ⟨five,q,fun i => ?_⟩
    rw [counts i,single]
  · have four : b.gaps = 4 := by omega
    have two : extra.length = 2 := by omega
    cases extra with
    | nil => simp at two
    | cons q tail =>
      have one : tail.length = 1 := by simp at two; omega
      obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp one
      refine .inr ⟨four,q,r,fun i => ?_⟩
      rw [counts i,show [q,r] = [q] ++ [r] from rfl,List.count_append,single,single]
      omega

/-- A doubled boundary generator has constant sign if its neighbor
has at most three crossings. If that neighbor is doubled, its signs
are constant and opposite to the boundary sign. -/
def ShortBoundarySigns (b : Braid) : Prop :=
  ∀ i j : Fin b.gaps, (i.val+1 = j.val ∨ j.val+1 = i.val) →
    (∀ k : Fin b.gaps, i.val+1 = k.val ∨ k.val+1 = i.val → k = j) →
    (b.word.map Crossing.index).count i = 2 → (b.word.map Crossing.index).count j ≤ 3 →
    ∃ s : Sign, (∀ c ∈ b.word, c.index = i → c.sign = s) ∧
      ((b.word.map Crossing.index).count j = 2 → ∀ c ∈ b.word, c.index = j → c.sign = s.flip)

/-- At excess six, no Markov-equivalent representative is narrower. -/
def WidthMinimalAtSix (b : Braid) : Prop :=
  ∀ a : Braid, MarkovEquivalent b a → a.word.length = a.gaps+6 → b.gaps ≤ a.gaps

theorem WidthMinimalAtSix.of_same_width {b c : Braid}
    (minimal : WidthMinimalAtSix b) (move : MarkovEquivalent b c) (width : c.gaps = b.gaps) :
    WidthMinimalAtSix c := by
  intro a next length
  exact width.symm ▸ minimal a (move.trans next) length

theorem WidthMinimalAtSix.mirror {b : Braid} (minimal : WidthMinimalAtSix b) :
    WidthMinimalAtSix b.mirror := by
  intro a move length
  have reflected : MarkovEquivalent b a.mirror := by simpa using move.mirror
  exact minimal a.mirror reflected (by simpa [Braid.mirror] using length)

/-- The remaining six-excess representatives have listed adjacent
cyclic orders and the sign constraints for doubled boundary generators. -/
theorem reduce_six_excess_to_core_orders_minimal (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps+6) :
    IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ 4 ≤ small.gaps ∧ small.gaps ≤ 5 ∧
      small.word.length = small.gaps+6 ∧
      (∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2) ∧
      ShortBoundarySigns small ∧ WidthMinimalAtSix small ∧
      ∀ (split : Nat) (inside : 0 < split ∧ split < small.gaps),
        ∃ cut : Nat, let trace := adjacentTrace split small.word
          trace.drop cut ++ trace.take cut ∈
            sixExcessTraceOrders ((small.word.map Crossing.index).count ⟨split-1,by omega⟩)
              ((small.word.map Crossing.index).count ⟨split,inside.2⟩) := by
  rcases reduce_six_excess_to_five_or_six_strands b knot unit length with solved |
    ⟨a,move,_,_,_,upper,letters,_⟩
  · exact .inl solved
  obtain ⟨small,last,narrower,same,minimal⟩ := minimize_width_at_same_excess a
  have move' := move.trans last
  have smallKnot := isKnot_of_markov move' knot
  have smallUnit := (jonesCoefficient_markov move').symm.trans unit
  have smallLetters : small.word.length = small.gaps+6 := by omega
  by_cases short : small.gaps ≤ 3
  · exact .inl (move'.trans (detectsUnknot_of_word_length_le_nine small smallKnot smallUnit (by omega)))
  have repeated (i : Fin small.gaps) : (small.word.map Crossing.index).count i ≥ 2 := by
    obtain ⟨extra,_,counts⟩ := GeneratorRepetition.extra_indices small smallKnot
    apply Classical.byContradiction
    intro notTwice
    have once : (small.word.map Crossing.index).count i = 1 := by have positive := counts i; omega
    obtain ⟨next,gaps,letters,collapse⟩ := collapse_singleton_at small i once
    have impossible := minimal next collapse (by omega)
    omega
  classical
  by_cases hasCut : ∃ split : Nat, (0 < split ∧ split < small.gaps) ∧ SeparatedAt split small.word
  · obtain ⟨split,inside,cut⟩ := hasCut
    exact .inl (move'.trans (detects_six_excess_of_separated small
      smallKnot smallUnit (Nat.le_of_eq smallLetters) repeated split inside cut))
  have boundary : ShortBoundarySigns small := by
    intro i j adjacent outer twiceI fewJ
    by_cases twiceJ : (small.word.map Crossing.index).count j = 2
    · rcases BoundaryDouble.collapse_or_opposite_signs small smallKnot i j
        adjacent outer twiceI twiceJ with ⟨next,gaps,letters,collapse⟩ | ⟨s,signI,signJ⟩
      · have impossible := minimal next collapse (by omega)
        omega
      · exact ⟨s,signI,fun _ => signJ⟩
    · rcases BoundaryDouble.collapse_or_homogeneous_of_neighbor_le_three small smallKnot i j
        adjacent outer twiceI fewJ with ⟨next,gaps,letters,collapse⟩ | ⟨s,signI⟩
      · have impossible := minimal next collapse (by omega)
        omega
      · exact ⟨s,signI,fun h => False.elim (twiceJ h)⟩
  refine .inr ⟨small,move',smallKnot,smallUnit,by omega,by omega,smallLetters,repeated,boundary,?_,?_⟩
  · intro next move length
    exact minimal next move (by omega)
  intro split inside
  exact trace_orders_of_six_excess_core small smallKnot (by omega) (Nat.le_of_eq smallLetters)
    repeated split inside (fun cut => hasCut ⟨split,inside,cut⟩)

theorem reduce_six_excess_to_core_orders (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ b.gaps+6) :
    IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ 4 ≤ small.gaps ∧ small.gaps ≤ 5 ∧
      small.word.length = small.gaps+6 ∧
      (∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2) ∧
      ShortBoundarySigns small ∧
      ∀ (split : Nat) (inside : 0 < split ∧ split < small.gaps),
        ∃ cut : Nat, let trace := adjacentTrace split small.word
          trace.drop cut ++ trace.take cut ∈
            sixExcessTraceOrders ((small.word.map Crossing.index).count ⟨split-1,by omega⟩)
              ((small.word.map Crossing.index).count ⟨split,inside.2⟩) := by
  rcases reduce_six_excess_to_core_orders_minimal b knot unit length with solved |
    ⟨small,move,smallKnot,smallUnit,lower,upper,letters,repeated,boundary,_,orders⟩
  · exact .inl solved
  · exact .inr ⟨small,move,smallKnot,smallUnit,lower,upper,letters,repeated,boundary,orders⟩

end Jones.OverlapPartition
