import Proofs.SevenStrandExactProfiles
import Proofs.BraidTurn
import Proofs.BraidMirror

/-! The eight unit profiles reduce to a single unknot question. -/

namespace Jones.DoubledTwoPass

/-- The ascending profile with specified boundary and middle signs. -/
def profileBraid (l r a b c d : Sign) : Braid :=
  ⟨6,signedPass (List.finRange 6) (sevenStrandProfile l r a b) ++
    signedPass (List.finRange 6) (sevenStrandProfile l r c d)⟩

/-- The positive-boundary profile with its negative middle crossing
at the right middle generator in the second pass. -/
def unitRepresentative : Braid :=
  profileBraid .positive .positive .positive .positive .positive .negative

theorem unitRepresentative_isKnot : IsKnot unitRepresentative := by
  change componentCount (unitRepresentative.word.map fun c => (c.index,.crossed)) = 1
  decide +kernel

theorem unitRepresentative_has_unit : jonesCoefficient unitRepresentative = oneCoefficient :=
  unit_of_exact_value_profile _ _ _ _ _ _ (by unfold survivesExactValue; decide)

private theorem profile_cycle (l r a b c d : Sign) :
    MarkovEquivalent (profileBraid l r a b c d) (profileBraid l r c d a b) :=
  .step (.cycle _ _)

private theorem profile_turn (l r a b c d : Sign) :
    (profileBraid l r a b c d).turn = profileBraid r l d c b a := rfl

private theorem profile_mirror (l r a b c d : Sign) :
    (profileBraid l r a b c d).mirror = profileBraid l.flip r.flip a.flip b.flip c.flip d.flip := by
  cases l <;> cases r <;> rfl

private theorem middle_cases (a b c d : Sign) (survives : survivesExactValue .positive .positive a b c d) :
    (a = .negative ∧ b = .positive ∧ c = .positive ∧ d = .positive) ∨
    (a = .positive ∧ b = .negative ∧ c = .positive ∧ d = .positive) ∨
    (a = .positive ∧ b = .positive ∧ c = .negative ∧ d = .positive) ∨
    (a = .positive ∧ b = .positive ∧ c = .positive ∧ d = .negative) := by
  revert survives
  cases a <;> cases b <;> cases c <;> cases d <;> unfold survivesExactValue <;> decide +kernel

private theorem positive_of_representative (a b c d : Sign) (h : IsUnknot unitRepresentative)
    (survives : survivesExactValue .positive .positive a b c d) :
    IsUnknot (profileBraid .positive .positive a b c d) := by
  have turned := (isUnknot_turn_iff unitRepresentative).mpr h
  have turnedWord : unitRepresentative.turn = profileBraid .positive .positive .negative .positive .positive .positive :=
    profile_turn _ _ _ _ _ _
  rw [turnedWord] at turned
  rcases middle_cases a b c d survives with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact turned
  · exact (profile_cycle _ _ _ _ _ _).symm.trans h
  · exact (profile_cycle _ _ _ _ _ _).symm.trans turned
  · exact h

private theorem mirror_survives (l r a b c d : Sign) (h : survivesExactValue l r a b c d) :
    survivesExactValue l.flip r.flip a.flip b.flip c.flip d.flip := by
  revert h
  cases l <;> cases r <;> cases a <;> cases b <;> cases c <;> cases d <;>
    unfold survivesExactValue <;> decide +kernel

/-- Phase cycling, mirroring, and the half-turn reduce the eight exact
unit Jones profiles to one unknot question. -/
theorem profile_unknot_of_unitRepresentative (l r a b c d : Sign) (h : IsUnknot unitRepresentative)
    (survives : survivesExactValue l r a b c d) : IsUnknot (profileBraid l r a b c d) := by
  have same := survives.1
  subst r
  cases l
  · exact positive_of_representative a b c d h survives
  · have flipped := positive_of_representative a.flip b.flip c.flip d.flip h (mirror_survives _ _ _ _ _ _ survives)
    apply (isUnknot_mirror_iff (profileBraid .negative .negative a b c d)).mp
    rw [profile_mirror]
    exact flipped

/-- Subject to the unknot question for the single exact unit profile,
every doubled seven-strand knot with unit Jones either shrinks by one
strand and crossing or is an unknot. -/
theorem seven_strand_reduction_of_unitRepresentative (h : IsUnknot unitRepresentative)
    (w : BraidWord 6) (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient)
    (double : ∀ i : Fin 6, (w.map Crossing.index).count i = 2) :
    (∃ small : Braid, small.gaps = 5 ∧ small.word.length+1 = w.length ∧ MarkovEquivalent ⟨6,w⟩ small) ∨
      IsUnknot ⟨6,w⟩ := by
  rcases seven_strand_reduction_ascending w knot unit double with smaller | ⟨l,r,a,b,c,d,move⟩
  · exact .inl smaller
  · have unit' := (jonesCoefficient_markov move).symm.trans unit
    have survives := exact_value_profile_of_unit l r a b c d unit'
    exact .inr (move.trans (profile_unknot_of_unitRepresentative l r a b c d h survives))

end Jones.DoubledTwoPass
