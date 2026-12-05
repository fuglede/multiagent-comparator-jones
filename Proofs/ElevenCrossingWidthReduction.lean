import Proofs.SixExcessDetection

/-!
# Four-strand representatives for the eleven-crossing problem

The six-excess theorem and closure parity eliminate every other width.
Within four strands, a singleton or an adjacent inverse pair reduces
the length. The remaining words can start at a middle crossing, with
the distant outer generators ordered between middle crossings.
-/

namespace Jones

theorem unknot_or_four_strands_length_eleven (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ 11) : IsUnknot b ∨ (b.gaps = 3 ∧ b.word.length = 11) := by
  by_cases short : b.word.length ≤ 10
  · exact .inl (detectsUnknot_of_word_length_le_ten b knot unit short)
  by_cases wide : 5 ≤ b.gaps
  · exact .inl (detectsUnknot_of_excess_le_six b knot unit (by omega))
  by_cases few : b.gaps ≤ 2
  · exact .inl (TL₃.detectsUnknot_of_gaps_le_two b few unit)
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  exact .inr ⟨by omega, by omega⟩

namespace FourStrandEleven

open FourStrandNine FourStrandBlockOrder CoxeterBraid

private def orderedTails (previous : Fin 3) : Nat → List Indices
  | 0 => [[]]
  | k + 1 => ((List.finRange 3).filter fun i => !(previous == 2 && i == 0)).flatMap
      fun i => (orderedTails i k).map (i :: ·)

private theorem mem_orderedTails (previous : Fin 3) (is : Indices)
    (sorted : ordered (previous :: is) = true) : is ∈ orderedTails previous is.length := by
  induction is generalizing previous with
  | nil => exact List.mem_cons_self
  | cons i is ih =>
    simp only [ordered, Bool.and_eq_true] at sorted
    exact List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, sorted.1⟩,
      List.mem_map_of_mem (ih i sorted.2)⟩

private def rotate (w : List α) (cut : Nat) : List α := w.drop cut ++ w.take cut

private theorem rotate_perm (w : List α) (cut : Nat) : (rotate w cut).Perm w := by
  simpa only [rotate, List.take_append_drop] using
    (List.perm_append_comm (l₁ := w.drop cut) (l₂ := w.take cut))

private theorem rotate_move (w : Word) (cut : Nat) :
    MarkovEquivalent ⟨3,w⟩ ⟨3,rotate w cut⟩ := by
  have move := MarkovStep.cycle (w.take cut) (w.drop cut)
  rw [List.take_append_drop] at move
  exact .step move

private def code (is : Indices) : Nat := is.foldl (fun value i => 3 * value + i.val) 0

private def startsOrdered (is : Indices) : Bool := is.head? == some 1 && ordered is

private def preferred (is : Indices) : Bool :=
  (List.range is.length).all fun cut =>
    let rotated := rotate is cut
    !startsOrdered rotated || code is ≤ code rotated

/-- Block-ordered knot index words with at least two of each index, keeping
only the least base-three code among the ordered middle-start rotations. -/
def unsignedOrders : List Indices :=
  ((orderedTails 1 10).map (1 :: ·)).filter fun is =>
    (List.finRange 3).all (2 ≤ is.count ·) && ClosurePermutation.cycleCount is == 1 &&
      preferred is

/-- Signings that can survive cancellation and the integer Jones test. -/
def candidates (is : Indices) : List Word := (signed is).filter TL₄.unitAtTwo

private theorem normalize_at_middle (w : Word)
    (middle : (1 : Fin 3) ∈ w.map Crossing.index) :
    ∃ v : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,v⟩ ∧ v.Perm w ∧
      (v.map Crossing.index).head? = some 1 ∧ ordered (v.map Crossing.index) = true := by
  obtain ⟨c, member, index⟩ := List.mem_map.mp middle
  obtain ⟨front, back, rfl⟩ := List.append_of_mem member
  let rotated := c :: (back ++ front)
  have cycle : MarkovEquivalent ⟨3,front ++ c :: back⟩ ⟨3,rotated⟩ :=
    .step (.cycle front (c :: back))
  refine ⟨normalize rotated, cycle.trans (normalize_equiv rotated).markov,
    (normalize_perm rotated).trans (List.perm_append_comm (l₁ := c :: back) (l₂ := front)), ?_, normalize_ordered rotated⟩
  simp [rotated, normalize_middle_head _ _ index, index]

private theorem normalize_rotation (w : Word) (start : startsOrdered (w.map Crossing.index) = true) :
    ∃ v : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,v⟩ ∧ v.Perm w ∧
      startsOrdered (v.map Crossing.index) = true ∧ preferred (v.map Crossing.index) = true := by
  generalize size : code (w.map Crossing.index) = measure
  induction measure using Nat.strongRecOn generalizing w with
  | ind measure ih =>
    by_cases lower : ∃ cut, cut ∈ List.range (w.map Crossing.index).length ∧
        startsOrdered (rotate (w.map Crossing.index) cut) = true ∧
        code (rotate (w.map Crossing.index) cut) < code (w.map Crossing.index)
    · obtain ⟨cut, _, usable, lower⟩ := lower
      let next := rotate w cut
      have indices : next.map Crossing.index = rotate (w.map Crossing.index) cut := by
        simp [next, rotate, List.map_append, List.map_drop, List.map_take]
      have decrease : code (next.map Crossing.index) < measure := by rwa [indices, ← size]
      have nextStart : startsOrdered (next.map Crossing.index) = true := by rwa [indices]
      obtain ⟨v, move, perm, head, best⟩ := ih _ decrease next nextStart rfl
      exact ⟨v, (rotate_move w cut).trans move, perm.trans (rotate_perm w cut), head, best⟩
    · refine ⟨w, .refl _, .refl _, start, List.all_eq_true.mpr ?_⟩
      intro cut member
      by_cases usable : startsOrdered (rotate (w.map Crossing.index) cut) = true
      · have ge : code (w.map Crossing.index) ≤ code (rotate (w.map Crossing.index) cut) :=
          Nat.le_of_not_gt (fun h => lower ⟨cut, member, usable, h⟩)
        simp [usable, ge]
      · simp [Bool.eq_false_iff.mpr usable]

private theorem member_unsigned (v : Word) (length : v.length = 11)
    (knot : IsKnot ⟨3,v⟩) (repeated : ∀ i, 2 ≤ (v.map Crossing.index).count i)
    (head : (v.map Crossing.index).head? = some 1)
    (sorted : ordered (v.map Crossing.index) = true)
    (best : preferred (v.map Crossing.index) = true) :
    v.map Crossing.index ∈ unsignedOrders := by
  have count : ClosurePermutation.cycleCount (v.map Crossing.index) = 1 :=
    (CoxeterBraid.closureCount_eq_cycleCount (v.map Crossing.index)).symm.trans ((isKnot_iff_closureCount _).mp knot)
  generalize same : v.map Crossing.index = is at *
  have size := List.length_map (f := Crossing.index) (as := v)
  rw [same, length] at size
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · cases is with
    | nil => simp at head
    | cons i tail =>
      have first : i = 1 := Option.some.inj head
      subst i
      have tailSize : tail.length = 10 := by simp at size; omega
      exact List.mem_map_of_mem (tailSize ▸ mem_orderedTails 1 tail sorted)
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    exact ⟨⟨fun i _ => repeated i, count⟩, best⟩

private theorem detects_singleton (w : Word) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) (length : w.length ≤ 11)
    (i : Fin 3) (once : (w.map Crossing.index).count i = 1) : IsUnknot ⟨3,w⟩ := by
  obtain ⟨small, _, smallLength, move⟩ := SingletonCut.collapse_singleton_at ⟨3,w⟩ i once
  change small.word.length + 1 = w.length at smallLength
  exact move.trans (detectsUnknot_of_word_length_le_ten small
    (SingletonCut.isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit)
    (by omega))

/-- Any eleven-crossing counterexample has a four-strand representative
in the checked candidate family, retaining the exact Jones hypothesis. -/
theorem reduce_to_candidates (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (length : b.word.length ≤ 11) :
    IsUnknot b ∨ ∃ w : Word, MarkovEquivalent b ⟨3,w⟩ ∧ IsKnot ⟨3,w⟩ ∧
      jonesCoefficient ⟨3,w⟩ = oneCoefficient ∧ w.map Crossing.index ∈ unsignedOrders ∧
      w ∈ candidates (w.map Crossing.index) := by
  rcases unknot_or_four_strands_length_eleven b knot unit length with solved | ⟨width, eleven⟩
  · exact .inl solved
  obtain ⟨n,w⟩ := b
  change n = 3 at width
  subst n
  by_cases singleton : ∃ i, (w.map Crossing.index).count i = 1
  · obtain ⟨i, once⟩ := singleton
    exact .inl (detects_singleton w knot unit length i once)
  obtain ⟨_, _, counts⟩ := GeneratorRepetition.extra_indices ⟨3,w⟩ knot
  have repeated (i : Fin 3) : 2 ≤ (w.map Crossing.index).count i := by
    have once := counts i
    change (w.map Crossing.index).count i = 1 + _ at once
    have notOne : (w.map Crossing.index).count i ≠ 1 := fun h => singleton ⟨i,h⟩
    omega
  have middle : (1 : Fin 3) ∈ w.map Crossing.index :=
    List.count_pos_iff.mp (by have := repeated 1; omega)
  obtain ⟨u, cycle, perm, head, sorted⟩ := normalize_at_middle w middle
  have started : startsOrdered (u.map Crossing.index) = true := by
    simp [startsOrdered, head, sorted]
  obtain ⟨v, rotation, rotationPerm, start, best⟩ := normalize_rotation u started
  simp only [startsOrdered, Bool.and_eq_true, beq_iff_eq] at start
  have move := cycle.trans rotation
  have perm := rotationPerm.trans perm
  have size := perm.length_eq.trans eleven
  have vKnot := SingletonCut.isKnot_of_markov move knot
  have vUnit := (jonesCoefficient_markov move).symm.trans unit
  rcases signed_or_cancel v with signedWord | ⟨small, smallLength, artin⟩
  · refine .inr ⟨v, move, vKnot, vUnit, ?_, ?_⟩
    · exact member_unsigned v size vKnot
        (fun i => (perm.map Crossing.index).count_eq i ▸ repeated i) start.1 start.2 best
    · exact List.mem_filter.mpr ⟨signedWord, TL₄.unitAtTwo_of_unit v vUnit⟩
  · have total := move.trans artin.markov
    exact .inl (total.trans (detectsUnknot_of_word_length_le_ten ⟨3,small⟩
      (SingletonCut.isKnot_of_markov total knot) ((jonesCoefficient_markov total).symm.trans unit)
      (by change small.length ≤ 10; omega)))

/-- Close the eleven-crossing bound by checking the remaining signings. -/
theorem detects_eleven_of_candidates
    (detect : ∀ w : Word, w.map Crossing.index ∈ unsignedOrders →
      w ∈ candidates (w.map Crossing.index) → IsKnot ⟨3,w⟩ →
      jonesCoefficient ⟨3,w⟩ = oneCoefficient → IsUnknot ⟨3,w⟩)
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ 11) : IsUnknot b := by
  rcases reduce_to_candidates b knot unit length with solved | ⟨w, move, wKnot, wUnit, order, signed⟩
  · exact solved
  · exact move.trans (detect w order signed wKnot wUnit)

/-- Fixed-width replay can finish by shortening the word or exposing a
singleton at length at most eleven. -/
def shorteningTarget (w : Word) : Bool :=
  w.length ≤ 10 || (w.length ≤ 11 && (List.finRange 3).any fun i =>
    (w.map Crossing.index).count i == 1)

theorem detects_of_shortening {w : Word} {edits : List (BraidReduction.Edit 3)}
    (checked : BraidReduction.checkTo w shorteningTarget edits = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  obtain ⟨v, move, target⟩ := BraidReduction.checkTo_sound checked
  have vKnot := SingletonCut.isKnot_of_markov move knot
  have vUnit := (jonesCoefficient_markov move).symm.trans unit
  simp only [shorteningTarget, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at target
  refine move.trans ?_
  rcases target with short | ⟨bound, i, _, once⟩
  · exact detectsUnknot_of_word_length_le_ten ⟨3,v⟩ vKnot vUnit short
  · exact detects_singleton v vKnot vUnit bound i once

end FourStrandEleven
end Jones
