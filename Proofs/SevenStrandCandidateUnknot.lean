import Proofs.SevenStrandCandidateSymmetry
import Proofs.BraidReductionReplay

/-! A short Markov certificate for the twelve-crossing unit-Jones profile. -/

namespace Jones.AdjacentProjection

open BraidReduction

private def p (i : Fin n) : Crossing n := ⟨i,.positive⟩
private def m (i : Fin n) : Crossing n := ⟨i,.negative⟩

private def stabilized (small : BraidWord n) (s : Sign) : BraidWord (n+1) :=
  small.map Crossing.widen ++ [⟨Fin.last n,s⟩]

private theorem narrow {source : BraidWord (n+1)} (small : BraidWord n) (s : Sign)
    (edits : List (Edit (n+1))) (ok : check source (stabilized small s) edits = true) :
    MarkovEquivalent ⟨n+1,source⟩ ⟨n,small⟩ :=
  (check_sound ok).trans (.symm (.step (.stabilize small s)))

/-- The selected twelve-crossing braid is Markov equivalent to the unknot.
Only the first stage inserts crossings, adding a cancelling pair. -/
theorem sevenStrandCandidate_isUnknot : IsUnknot sevenStrandCandidate := by
  let w6 : BraidWord 5 := [m 4,m 3,p 0,m 1,p 2,p 3,p 4,p 0,m 1,p 2,m 3,p 4,p 4]
  let w6' : BraidWord 5 := [p 4,m 3,p 0,m 1,p 2,p 3,p 4,p 0,m 1,p 2,m 3]
  let w5 : BraidWord 4 := [p 3,m 2,p 0,m 1,p 2,m 3,p 0,m 1,p 2,p 3]
  let w4 : BraidWord 3 := [p 2,p 2,m 1,p 0,m 1,p 2,p 0,p 1,m 2]
  let w4' : BraidWord 3 := [p 2,m 1,p 0,m 1,p 2,p 0,p 1]
  let w3 : BraidWord 2 := [p 1,m 1,p 0,m 1,p 0,p 1]
  have first : MarkovEquivalent sevenStrandCandidate ⟨5,w6⟩ :=
    narrow w6 .negative
      [.insert 5 .positive,.cycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,
        .braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,
        .cycle 10,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,
        .cycle 1,.braid 0 0 1,.cycle 2] (by decide +kernel)
  have short6 : MarkovEquivalent ⟨5,w6⟩ ⟨5,w6'⟩ :=
    check_sound (edits := [.cycle 12,.cancel 0 0,.cycle 10]) (by decide +kernel)
  have second : MarkovEquivalent ⟨5,w6'⟩ ⟨4,w5⟩ :=
    narrow w5 .positive
      [.cycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 8,.exposeCycle 1,
        .exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 2] (by decide +kernel)
  have third : MarkovEquivalent ⟨4,w5⟩ ⟨3,w4⟩ :=
    narrow w4 .negative
      [.cycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 8,.exposeCycle 1,.exposeCycle 1,
        .braid 0 0 1,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 2]
      (by decide +kernel)
  have short4 : MarkovEquivalent ⟨3,w4⟩ ⟨3,w4'⟩ :=
    check_sound (edits := [.cycle 8,.cancel 0 0]) (by decide +kernel)
  have fourth : MarkovEquivalent ⟨3,w4'⟩ ⟨2,w3⟩ :=
    narrow w3 .positive [.cycle 4,.exposeCycle 1,.braid 0 0 0,.cycle 2] (by decide +kernel)
  have fifth : MarkovEquivalent ⟨2,w3⟩ ⟨1,[p 0]⟩ :=
    narrow [p 0] .positive [.cancel 0 0,.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0]
      (by decide +kernel)
  have last : IsUnknot ⟨1,[p 0]⟩ := .symm (.step (.stabilize [] .positive))
  exact first.trans (short6.trans (second.trans (third.trans (short4.trans
    (fourth.trans (fifth.trans last))))))

/-- Every residual profile is an unknot. -/
theorem candidate_words_unknot (w : BraidWord 6) (member : w ∈ sevenStrandCandidateWords) :
    IsUnknot ⟨6,w⟩ :=
  (candidate_unknot_iff w member).mpr sevenStrandCandidate_isUnknot

/-- A doubled seven-strand knot with unit Jones coefficients is an
unknot or admits a width reduction preserving excess. -/
theorem seven_strand_doubled_reduce_or_unknot (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    IsUnknot ⟨6,w⟩ := by
  rcases seven_strand_single_candidate w knot unit double with move | equivalent
  · exact .inl move
  · exact .inr (equivalent.mpr sevenStrandCandidate_isUnknot)

/-- After removing singleton generators, the seven-strand case of the
six-excess problem can be disposed of or reduced to six strands.
The remaining representative has the original crossing excess. -/
theorem reduce_six_excess_width (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + 6) :
    IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      jonesCoefficient small = oneCoefficient ∧ 3 ≤ small.gaps ∧ small.gaps ≤ 5 ∧
      small.word.length + b.gaps = b.word.length + small.gaps ∧
      ∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2 := by
  have finish (a : Braid) (move : MarkovEquivalent b a) (aKnot : IsKnot a)
      (width : a.gaps ≤ 5) (sameExcess : a.word.length + b.gaps = b.word.length + a.gaps)
      (repeated : ∀ i : Fin a.gaps, (a.word.map Crossing.index).count i ≥ 2) :
      IsUnknot b ∨ ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
        jonesCoefficient small = oneCoefficient ∧ 3 ≤ small.gaps ∧ small.gaps ≤ 5 ∧
        small.word.length + b.gaps = b.word.length + small.gaps ∧
        ∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2 := by
    have aUnit := (jonesCoefficient_markov move).symm.trans unit
    by_cases few : a.gaps ≤ 2
    · exact .inl (move.trans (TL₃.detectsUnknot_of_gaps_le_two a few aUnit))
    · exact .inr ⟨a,move,aKnot,aUnit,by omega,width,sameExcess,repeated⟩
  obtain ⟨a,move,aKnot,_,bound,sameExcess,repeated⟩ :=
    SingletonCut.reduce_width_by_excess b knot
  by_cases width : a.gaps ≤ 5
  · exact finish a move aKnot width sameExcess repeated
  have six : a.gaps = 6 := by omega
  have aUnit := (jonesCoefficient_markov move).symm.trans unit
  obtain ⟨residual,letters,counts⟩ :=
    GeneratorRepetition.extra_indices_after_two a aKnot (fun i once => by
      have twice := repeated i
      omega)
  have empty : residual = [] := List.eq_nil_of_length_eq_zero (by omega)
  have twice : ∀ i : Fin a.gaps, (a.word.map Crossing.index).count i = 2 := by
    intro i
    simp [counts,empty]
  obtain ⟨n,w⟩ := a
  change n = 6 at six
  subst n
  rcases seven_strand_doubled_reduce_or_unknot w aKnot aUnit twice with
    ⟨narrower,gap,loss,reduce⟩ | solved
  · have knot' := SingletonCut.isKnot_of_markov reduce aKnot
    obtain ⟨small,trim,smallKnot,under,_,slack,stillRepeated⟩ :=
      SingletonCut.reduce_width_by_excess narrower knot'
    exact finish small (move.trans (reduce.trans trim)) smallKnot (by omega) (by
      change w.length + b.gaps = b.word.length + 6 at sameExcess
      change narrower.word.length + 1 = w.length at loss
      omega) stillRepeated
  · exact .inl (move.trans solved)

end Jones.AdjacentProjection
