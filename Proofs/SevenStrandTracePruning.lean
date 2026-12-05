import Proofs.TwoPassJonesEvaluation
import Proofs.SixGapCyclicOrders

/-!
# Eight candidate profiles for the doubled seven-strand family
-/

namespace Jones.AdjacentProjection

open TwoPassTrace

private def profileWord (l r a b c d : Sign) : BraidWord 6 :=
  (sevenStrandProfile l r a b c d).word

/-- The four residual words with the same prescribed sign at both outer gaps. -/
def bothOuter (s : Sign) : List (BraidWord 6) :=
  [profileWord s s s.flip s s s, profileWord s s s s.flip s s,
    profileWord s s s s s.flip s, profileWord s s s s s s.flip]

/-- Every residual profile has equal outer signs and one of the four
middle crossings has the opposite sign. -/
def sevenStrandCandidateWords : List (BraidWord 6) :=
  bothOuter .positive ++ bothOuter .negative

theorem sevenStrandCandidateWords_length : sevenStrandCandidateWords.length = 8 := rfl

private theorem profile_trace_at_two (l r a b c d : Sign) :
    evaluateTwoPass 2 (passProfile l r a b) (passProfile l r c d) = 1 ↔
      profileWord l r a b c d ∈ sevenStrandCandidateWords := by
  cases l <;> cases r <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

/-- Among the normalized two-pass representatives, unit Jones forces
one of the eight candidates selected by the exact rational trace. -/
theorem unit_profile_mem_candidates (l r a b c d : Sign)
    (unit : jonesCoefficient (sevenStrandProfile l r a b c d) = oneCoefficient) :
    profileWord l r a b c d ∈ sevenStrandCandidateWords := by
  have evaluated := evaluateTwoPass_unit 2 (by decide) (passProfile l r a b) (passProfile l r c d) unit
  exact (profile_trace_at_two l r a b c d).mp evaluated

/-- A doubled seven-strand unit-Jones knot admits a width reduction
preserving excess or has a representative in the eight certified
possibilities for its Jones evaluation at two. -/
theorem seven_strand_candidate_cover (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
    ∃ word ∈ sevenStrandCandidateWords, MarkovEquivalent ⟨6,w⟩ ⟨6,word⟩ := by
  rcases seven_strand_profile_cover w knot unit double with move | ⟨profile,listed,move⟩
  · exact .inl move
  simp only [sevenStrandProfiles,List.mem_flatMap,List.mem_map] at listed
  obtain ⟨l,_,r,_,a,_,b,_,c,_,d,_,rfl⟩ := listed
  have profileUnit := (jonesCoefficient_markov move).symm.trans unit
  exact .inr ⟨_,unit_profile_mem_candidates l r a b c d profileUnit,move⟩

end Jones.AdjacentProjection
