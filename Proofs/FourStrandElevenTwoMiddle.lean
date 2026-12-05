import Proofs.FourStrandNineCover
import Proofs.FourStrandIntegerTrace
import Proofs.SixExcessDetection
import Proofs.BraidReductionReplay

/-!
# Eleven-crossing detection with two middle crossings

Cycle to a middle crossing and order the distant outer generators in
both intervening blocks. Check the surviving run signings with the
integer Jones trace. The certificates reduce each surviving word to
the ten-crossing theorem, with a singleton collapse when needed.
-/

namespace Jones.FourStrandTwoMiddle

open FourStrandBlockOrder FourStrandNine CoxeterBraid
open BraidReduction

private def tails (previous : Fin 3) : Nat → Nat → List Indices
  | 0, middle => if middle = 0 then [[]] else []
  | n + 1, middle => ((List.finRange 3).filter fun i => !(previous == 2 && i == 0)).flatMap fun i =>
    if i = 1 then
      match middle with
      | 0 => []
      | k + 1 => (tails i n k).map (i :: ·)
    else (tails i n middle).map (i :: ·)

private theorem mem_tails (previous : Fin 3) (is : Indices) (ok : ordered (previous :: is) = true) :
    is ∈ tails previous is.length (is.count 1) := by
  induction is generalizing previous with
  | nil => simp [tails]
  | cons i is ih =>
    have ⟨step, tail⟩ := Bool.and_eq_true_iff.mp ok
    have allowed : i ∈ (List.finRange 3).filter (fun j => !(previous == 2 && j == 0)) :=
      List.mem_filter.mpr ⟨List.mem_finRange i, step⟩
    change i :: is ∈ tails previous (is.length + 1) ((i :: is).count 1)
    rw [tails]
    apply List.mem_flatMap.mpr
    refine ⟨i, allowed, ?_⟩
    by_cases h : i = 1
    · subst i
      simpa [List.count_cons] using List.mem_map_of_mem (f := (1 :: ·)) (ih 1 tail)
    · have h' : (i == 1) = false := beq_eq_false_iff_ne.mpr h
      simpa [h, h', List.count_cons] using List.mem_map_of_mem (f := (i :: ·)) (ih i tail)

private def orders : List Indices := ((tails 1 10 1).map (1 :: ·)).filter fun is =>
  (List.finRange 3).all (2 ≤ is.count ·) && ClosurePermutation.cycleCount is == 1

private def survivors (is : Indices) : List Word := (signed is).filter TL₄.unitAtTwo

private def target (b : Braid) : Bool :=
  b.word.length ≤ 10 || (b.word.length ≤ 11 &&
    (List.finRange b.gaps).any (fun i => (b.word.map Crossing.index).count i == 1))

-- Share Markov recipes across signings with the same sequence of edits.
private def recipes : Array (List (Edit 3)) := #[
  [.cycle 8, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .exposeCycle 1,
    .cycle 10, .cycle 9, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0],
  [.cycle 7, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .exposeCycle 1,
    .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 10, .cycle 9,
    .braid 0 0 0],
  [.cycle 4, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 9,
    .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0,
    .cycle 10, .braid 0 0 0],
  [.cycle 4, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 9,
    .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .cancel 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .braid 0 0 0,
    .cycle 10, .cancel 0 0],
  [.cycle 3, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0],
  [.cycle 3, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 3, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10,
    .braid 0 0 0],
  [.cycle 6, .exposeCycle 1, .cycle 10, .cycle 1, .exposeCycle 1, .cycle 10, .cycle 1,
    .exposeCycle 1, .cycle 10, .cycle 1, .exposeCycle 1, .cycle 10, .cycle 1,
    .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 3, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .cancel 0 0],
  [.cycle 2, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 2,
    .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0,
    .cycle 10, .braid 0 0 0],
  [.cycle 7, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 9,
    .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .cancel 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .braid 0 0 0,
    .cycle 10, .cancel 0 0],
  [.cycle 6, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .cancel 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .exposeCycle 1,
    .cycle 10, .cycle 9, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 9,
    .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .exposeCycle 1,
    .cycle 10, .cycle 9, .braid 0 0 0, .cycle 3, .exposeCycle 1, .cycle 10, .cycle 9,
    .braid 0 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 1, .exposeCycle 1, .cycle 10, .cycle 1,
    .exposeCycle 1, .cycle 10, .cycle 1, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 10,
    .exposeCycle 1, .cycle 10, .cycle 3, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10,
    .braid 0 0 0],
  [.cycle 1, .exposeCycle 1, .cycle 10, .cycle 1, .exposeCycle 1, .cycle 10, .cycle 1,
    .exposeCycle 1, .cycle 10, .cycle 1, .exposeCycle 1, .cycle 10, .cycle 1,
    .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 7, .exposeCycle 1, .cycle 10, .cycle 1, .exposeCycle 1, .cycle 10, .cycle 1,
    .exposeCycle 1, .cycle 10, .cycle 1, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .cycle 10, .cycle 10, .exposeCycle 1, .cycle 10, .cycle 2,
    .braid 0 0 0, .cycle 10, .braid 0 0 0],
]

-- One recipe number for each surviving signing, in enumeration order.
private def recipeNumbers : List Nat := [
  0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 3, 4, 3, 3, 4, 4, 3, 3, 4, 3, 5, 5,
  5, 6, 7, 7, 6, 5, 5, 5, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 9, 10, 10, 9, 9, 9, 9, 10,
  10, 9, 7, 7, 7, 11, 7, 7, 11, 7, 7, 7, 12, 12, 13, 13,
  14, 14, 15, 16, 15, 15, 17, 17, 15, 15, 16, 15, 18, 17, 17, 17,
  17, 17, 17, 17, 17, 18, 19, 19, 20, 20, 21, 22, 22, 21, 22, 22,
  21, 22, 22, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23,
  23, 23, 23, 23, 24, 24, 25, 24, 25, 25, 24, 25, 24, 24, 26, 26,
  26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 27, 27,
]

private def replayAll : List Word → List Nat → Bool
  | [], [] => true
  | w :: ws, e :: es =>
    match recipes[e]? with
    | none => false
    | some edits => checkTo w (fun v => target ⟨3,v⟩) edits && replayAll ws es
  | _, _ => false

private theorem replayAll_sound (ws : List Word) (es : List Nat) (ok : replayAll ws es = true)
    (w : Word) (hw : w ∈ ws) : ∃ edits, checkTo w (fun v => target ⟨3,v⟩) edits = true := by
  induction ws generalizing es with
  | nil => simp at hw
  | cons a ws ih =>
    cases es with
    | nil => simp [replayAll] at ok
    | cons e es =>
      cases found : recipes[e]? with
      | none => simp [replayAll, found] at ok
      | some edits =>
        simp only [replayAll, found, Bool.and_eq_true] at ok
        rcases List.mem_cons.mp hw with rfl | rest
        · exact ⟨edits, ok.1⟩
        · exact ih es ok.2 rest

set_option maxHeartbeats 1500000 in
private theorem replayed : replayAll (orders.flatMap survivors) recipeNumbers = true := by decide +kernel

private theorem target_sound (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (passes : target b = true) : IsUnknot b := by
  simp only [target, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true, beq_iff_eq] at passes
  rcases passes with short | ⟨bound, i, _, singleton⟩
  · exact detectsUnknot_of_word_length_le_ten b knot unit short
  · obtain ⟨a, _, letters, move⟩ := SingletonCut.collapse_singleton_at b i singleton
    exact move.trans (detectsUnknot_of_word_length_le_ten a (SingletonCut.isKnot_of_markov move knot)
      ((jonesCoefficient_markov move).symm.trans unit) (by omega))

private theorem normalize_at_middle (w : Word) (middle : (1 : Fin 3) ∈ w.map Crossing.index) :
    ∃ v : Word, MarkovEquivalent ⟨3,w⟩ ⟨3,v⟩ ∧ v.Perm w ∧
      (v.map Crossing.index).head? = some 1 ∧ ordered (v.map Crossing.index) = true := by
  obtain ⟨c, member, index⟩ := List.mem_map.mp middle
  obtain ⟨front, back, rfl⟩ := List.append_of_mem member
  let rotated := c :: (back ++ front)
  have cycle : MarkovEquivalent ⟨3,front ++ c :: back⟩ ⟨3,rotated⟩ := .step (.cycle front (c :: back))
  refine ⟨_, cycle.trans (normalize_equiv rotated).markov,
    (normalize_perm rotated).trans (List.perm_append_comm (l₁ := c :: back) (l₂ := front)),
    ?_, normalize_ordered rotated⟩
  simp [rotated, normalize_middle_head _ _ index, index]

private theorem member_orders (w : Word) (length : w.length = 11) (knot : IsKnot ⟨3,w⟩)
    (repeated : ∀ i, 2 ≤ (w.map Crossing.index).count i) (middle : (w.map Crossing.index).count 1 = 2)
    (head : (w.map Crossing.index).head? = some 1)
    (sorted : ordered (w.map Crossing.index) = true) : w.map Crossing.index ∈ orders := by
  have count : ClosurePermutation.cycleCount (w.map Crossing.index) = 1 :=
    (CoxeterBraid.closureCount_eq_cycleCount (w.map Crossing.index)).symm.trans ((isKnot_iff_closureCount _).mp knot)
  have size := List.length_map (f := Crossing.index) (as := w)
  rw [length] at size
  generalize same : w.map Crossing.index = is at *
  rw [orders, List.mem_filter]
  refine ⟨?_, ?_⟩
  · cases is with
    | nil => simp at head
    | cons i tail =>
      have first : i = 1 := Option.some.inj head
      subst i
      have tailSize : tail.length = 10 := by simp at size; omega
      have tailMiddle : tail.count 1 = 1 := by simp at middle; omega
      exact List.mem_map_of_mem (by simpa only [tailSize, tailMiddle] using mem_tails 1 tail sorted)
  · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun i _ => repeated i, count⟩

/-- A four-strand knot with eleven crossings, two on the middle
generator, and unit Jones polynomial has an unknot closure. -/
theorem detectsUnknot_of_two_middle (w : Word) (length : w.length = 11)
    (middle : (w.map Crossing.index).count 1 = 2)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  by_cases singleton : ∃ i : Fin 3, (w.map Crossing.index).count i = 1
  · obtain ⟨i, once⟩ := singleton
    apply target_sound ⟨3,w⟩ knot unit
    simp only [target, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    exact .inr ⟨Nat.le_of_eq length, i, List.mem_finRange i, once⟩
  have noSingleton (i : Fin 3) : (w.map Crossing.index).count i ≠ 1 := fun once => singleton ⟨i, once⟩
  obtain ⟨_, _, counts⟩ := GeneratorRepetition.extra_indices_after_two ⟨3,w⟩ knot noSingleton
  have middleMember : (1 : Fin 3) ∈ w.map Crossing.index := List.count_pos_iff.mp (by omega)
  obtain ⟨v, move, perm, head, sorted⟩ := normalize_at_middle w middleMember
  have vLength := perm.length_eq.trans length
  have vKnot := SingletonCut.isKnot_of_markov move knot
  have vUnit := (jonesCoefficient_markov move).symm.trans unit
  rcases signed_or_cancel v with signing | ⟨a, short, cancel⟩
  · have sameCounts (i : Fin 3) := (perm.map Crossing.index).count_eq i
    have order := member_orders v vLength vKnot
      (fun i => by have h := counts i; rw [sameCounts i, h]; omega)
      ((sameCounts 1).trans middle) head sorted
    have surviving : v ∈ survivors (v.map Crossing.index) :=
      List.mem_filter.mpr ⟨signing, TL₄.unitAtTwo_of_unit v vUnit⟩
    obtain ⟨edits, success⟩ := replayAll_sound _ _ replayed v (List.mem_flatMap.mpr ⟨_, order, surviving⟩)
    obtain ⟨a, shorter, accepted⟩ := checkTo_sound success
    have total := move.trans shorter
    exact total.trans (target_sound ⟨3,a⟩ (SingletonCut.isKnot_of_markov total knot)
      ((jonesCoefficient_markov total).symm.trans unit) accepted)
  · have total := move.trans cancel.markov
    exact total.trans (detectsUnknot_of_word_length_le_ten ⟨3,a⟩
      (SingletonCut.isKnot_of_markov total knot) ((jonesCoefficient_markov total).symm.trans unit)
      (by change a.length ≤ 10; omega))

end Jones.FourStrandTwoMiddle
