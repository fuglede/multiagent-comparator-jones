import Proofs.SixExcessResidualPolynomials

/-!
# Jones detects the unknot at crossing excess at most six

Both residual words have a certificate using a left stabilization, two
destabilizations, and fixed-width Artin and cyclic moves. The final
singleton collapse reaches the nine-crossing detection theorem.
-/

namespace Jones.OverlapPartition

open BraidReduction LeftDestabilization

private def p (i : Fin n) : Crossing n := ⟨i,.positive⟩
private def m (i : Fin n) : Crossing n := ⟨i,.negative⟩

private def firstCycle (w : BraidWord 5) : BraidWord 5 := w.drop 1 ++ w.take 1

private def turnEdits : List (Edit 6) :=
  [.cycle 7, .braid 3 3 3, .cycle 8, .exposeCycle 4, .cycle 5, .exposeCycle 4,
   .braid 0 3 3, .cycle 2]

private theorem turn_move (w target : BraidWord 5)
    (accepted : check ((firstCycle w).map shiftCrossing ++ [p 0])
        (target.map shiftCrossing ++ [p 0]) turnEdits = true) :
    MarkovEquivalent ⟨5,w⟩ ⟨5,target⟩ := by
  have cycle := MarkovStep.cycle (w.take 1) (w.drop 1)
  rw [List.take_append_drop] at cycle
  exact (MarkovEquivalent.step cycle).trans ((left_stabilization (firstCycle w) .positive).symm.trans
    ((check_sound accepted).trans (left_stabilization target .positive)))

private def turnedA : BraidWord 5 :=
  [p 0, m 4, p 3, m 4, m 2, m 1, p 3, p 2, p 0, m 1, p 0]

private def turnedB : BraidWord 5 :=
  [p 0, m 4, p 3, m 4, p 2, m 1, p 3, m 2, p 0, m 1, p 0]

private def lowerA : BraidWord 4 :=
  [m 3, m 1, m 3, p 2, m 3, p 0, m 1, p 0, p 0, p 1, m 2, p 3]

private def lowerB : BraidWord 4 :=
  [p 0, p 2, p 0, p 0, m 1, m 3, p 0, p 2, m 3, m 2, p 1, m 0]

private theorem narrow_A : MarkovEquivalent sixExcessExceptionA ⟨4,lowerA⟩ := by
  have first := turn_move sixExcessExceptionA.word turnedA (by decide +kernel)
  have reduced : MarkovEquivalent ⟨5,turnedA⟩
      ⟨5,lowerA.map Crossing.widen ++ [p (Fin.last 4)]⟩ := by
    let edits : List (Edit 5) :=
      [.cycle 3, .insert 4 .positive, .cycle 10, .cycle 10, .braid 4 4 4, .cycle 11,
       .braid 0 0 0, .cycle 9, .braid 2 2 2, .cycle 4, .braid 0 0 1, .cycle 11,
       .braid 1 1 1, .cycle 2]
    exact check_sound (edits := edits) (by decide +kernel)
  exact first.trans (reduced.trans (.symm (.step (.stabilize lowerA .positive))))

private theorem narrow_B : MarkovEquivalent sixExcessExceptionB ⟨4,lowerB⟩ := by
  have first := turn_move sixExcessExceptionB.word turnedB (by decide +kernel)
  have reduced : MarkovEquivalent ⟨5,turnedB⟩
      ⟨5,lowerB.map shiftCrossing ++ [m 0]⟩ := by
    let edits : List (Edit 5) :=
      [.cycle 7, .exposeCycle 5, .cycle 1, .exposeCycle 4, .exposeCycle 4, .cycle 2,
       .exposeCycle 2, .exposeCycle 3, .insert 0 .negative, .cycle 7, .braid 2 2 4, .cycle 10,
       .braid 0 1 1, .cycle 8, .braid 0 0 3, .cycle 5, .braid 0 0 2, .cycle 12,
       .braid 0 0 0, .cycle 11, .braid 1 1 1, .cycle 2]
    exact check_sound (edits := edits) (by decide +kernel)
  exact first.trans (reduced.trans (left_stabilization lowerB .negative))

private theorem finish (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (w : BraidWord 4) (move : MarkovEquivalent b ⟨4,w⟩)
    (edits : List (Edit 4)) (accepted : checkTo w shorteningTarget edits = true) :
    IsUnknot b := by
  obtain ⟨target,replay,ok⟩ := checkTo_sound accepted
  have total := move.trans replay
  rcases shorteningTarget_sound target ok (SingletonCut.isKnot_of_markov total knot)
    ((jonesCoefficient_markov total).symm.trans unit) with solved | ⟨smaller,trim,width,length⟩
  · exact total.trans solved
  · have full := total.trans trim
    exact full.trans (detectsUnknot_of_word_length_le_nine smaller
      (SingletonCut.isKnot_of_markov full knot) ((jonesCoefficient_markov full).symm.trans unit) (by omega))

theorem sixExcessExceptionA_isUnknot : IsUnknot sixExcessExceptionA := by
  let edits : List (Edit 4) :=
    [.cycle 11, .cancel 0 0, .cycle 3, .exposeCycle 1, .exposeCycle 1,
     .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1]
  exact finish _ sixExcessExceptionA_isKnot sixExcessExceptionA_unit _ narrow_A edits
    (by decide +kernel)

theorem sixExcessExceptionB_isUnknot : IsUnknot sixExcessExceptionB := by
  let edits : List (Edit 4) :=
    [.cycle 11, .cancel 0 0, .cycle 5, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1,
     .braid 0 0 1, .cycle 1, .braid 0 0 1]
  exact finish _ sixExcessExceptionB_isKnot sixExcessExceptionB_unit _ narrow_B edits
    (by decide +kernel)

end Jones.OverlapPartition

namespace Jones

/-- Jones detects the unknot for every knot braid whose word length is at
most six more than its gap count. -/
theorem detectsUnknot_of_excess_le_six (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps+6) : IsUnknot b :=
  OverlapPartition.detects_six_excess_of_two_exceptions
    OverlapPartition.sixExcessExceptionA_isUnknot OverlapPartition.sixExcessExceptionB_isUnknot
    b knot unit length

/-- Jones detects the unknot for closures of braid words with at most
ten crossings, on any number of strands. -/
theorem detectsUnknot_of_word_length_le_ten (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ 10) : IsUnknot b := by
  by_cases wide : 4 ≤ b.gaps
  · exact detectsUnknot_of_excess_le_six b knot unit (by omega)
  by_cases few : b.gaps ≤ 2
  · exact TL₃.detectsUnknot_of_gaps_le_two b few unit
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  exact detectsUnknot_of_word_length_le_nine b knot unit (by omega)

end Jones
