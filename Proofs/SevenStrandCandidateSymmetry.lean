import Proofs.SevenStrandUnitProfiles
import Proofs.BraidOrderSymmetry
import Proofs.BraidMirror

/-! The exact unit-Jones profiles have a single unknot question. -/

namespace Jones.AdjacentProjection

open BraidOrderSymmetry

/-- A representative of the eight unit-Jones profiles for unknot detection. -/
def sevenStrandCandidate : Braid :=
  sevenStrandProfile .positive .positive .positive .positive .positive .negative

theorem sevenStrandCandidate_knot_unit :
    IsKnot sevenStrandCandidate ∧ jonesCoefficient sevenStrandCandidate = oneCoefficient := by
  apply candidate_words_unit
  change (sevenStrandCandidate.word : BraidWord 6) ∈ sevenStrandCandidateWords
  apply List.mem_append_left
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem cycle_passes (s a b c d : Sign) :
    MarkovEquivalent (sevenStrandProfile s s a b c d) (sevenStrandProfile s s c d a b) :=
  .step (.cycle _ _)

private theorem markov_unknot_iff {a b : Braid} (move : MarkovEquivalent a b) :
    IsUnknot a ↔ IsUnknot b :=
  ⟨move.symm.trans, move.trans⟩

private theorem reverse_profile (s a b c d : Sign) :
    reverseReflect (sevenStrandProfile s s a b c d) = sevenStrandProfile s s d c b a := rfl

private theorem last_mixed_iff (s : Sign) :
    IsUnknot (sevenStrandProfile s s s s s s.flip) ↔ IsUnknot sevenStrandCandidate := by
  cases s
  · rfl
  · have h := isUnknot_mirror_iff sevenStrandCandidate
    rwa [show sevenStrandCandidate.mirror =
      sevenStrandProfile .negative .negative .negative .negative .negative .positive from rfl] at h

private theorem first_mixed_iff (s : Sign) :
    IsUnknot (sevenStrandProfile s s s.flip s s s) ↔
      IsUnknot (sevenStrandProfile s s s s s s.flip) := by
  rw [← reverse_profile]
  exact (isUnknot_reverseReflect_iff _).symm

/-- All eight certified profiles have the same unknot status. -/
theorem candidate_unknot_iff (w : BraidWord 6) (member : w ∈ sevenStrandCandidateWords) :
    IsUnknot ⟨6,w⟩ ↔ IsUnknot sevenStrandCandidate := by
  have oneSide (s : Sign) (inside : w ∈ bothOuter s) :
      IsUnknot ⟨6,w⟩ ↔ IsUnknot sevenStrandCandidate := by
    have last := last_mixed_iff s
    have first := (first_mixed_iff s).trans last
    simp only [bothOuter,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact first
    · exact (markov_unknot_iff (cycle_passes s s s.flip s s)).trans last
    · exact (markov_unknot_iff (cycle_passes s s s s.flip s)).trans first
    · exact last
  rcases List.mem_append.mp member with hp | hn
  · exact oneSide .positive hp
  · exact oneSide .negative hn

/-- A doubled seven-strand knot with unit Jones coefficients admits a
width reduction preserving excess or has the same unknot status as
the selected twelve-crossing braid. -/
theorem seven_strand_single_candidate (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    (IsUnknot ⟨6,w⟩ ↔ IsUnknot sevenStrandCandidate) := by
  rcases seven_strand_candidate_cover w knot unit double with move | ⟨word,member,move⟩
  · exact .inl move
  · exact .inr ((markov_unknot_iff move).trans (candidate_unknot_iff word member))

end Jones.AdjacentProjection
