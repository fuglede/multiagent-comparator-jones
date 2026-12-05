import Proofs.FourStrandNineCrossingMixedDetection
import Proofs.BraidReductionReplay

/-!
# Candidate profiles with five middle crossings on four strands

The candidate family has two crossings at each boundary and five in the
middle. An exact Burau trace and a short Markov replay settle detection
for the displayed profiles.
-/

namespace Jones.FourStrandNineCrossing

/-- The profiles that use the explicit Markov replay. -/
def fiveCenterCandidate (i k : Fin 3) (s p : Sign) (late : Bool) : BraidWord 3 :=
  [⟨i,s⟩,⟨1,p⟩,⟨k,p.flip⟩,⟨1,p⟩,⟨i,s.flip⟩,⟨1,p.flip⟩] ++
    if late then [⟨1,p.flip⟩,⟨k,p⟩,⟨1,p.flip⟩] else [⟨k,p⟩,⟨1,p.flip⟩,⟨1,p.flip⟩]

private def target (i k : Fin 3) (s p : Sign) (late : Bool) : BraidWord 3 :=
  if late then
    [⟨1,p.flip⟩,⟨k,s⟩,⟨1,p⟩,⟨i,p.flip⟩,⟨1,p⟩,⟨i,s.flip⟩,⟨1,p.flip⟩,⟨1,p.flip⟩,⟨i,p⟩]
  else
    [⟨1,p⟩,⟨k,s.flip⟩,⟨1,p.flip⟩,⟨i,p⟩,⟨1,p.flip⟩,⟨1,p.flip⟩,⟨i,s⟩,⟨1,p⟩,⟨i,p.flip⟩]

private def certificate (late : Bool) : List (BraidReduction.Edit 3) :=
  [.cycle (if late then 8 else 3),.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 8,.cycle 6,
   .exposeCycle 1,.cycle 8,.cycle 1,.braid 0 0 0]

/-- Each selected profile has a checked reduction to at most three strands. -/
theorem fiveCenterCandidate_detects (i k : Fin 3)
    (ends : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0))
    (s p : Sign) (late : Bool)
    (unit : jonesCoefficient ⟨3,fiveCenterCandidate i k s p late⟩ = oneCoefficient) :
    IsUnknot ⟨3,fiveCenterCandidate i k s p late⟩ := by
  have checked : BraidReduction.check (fiveCenterCandidate i k s p late)
      (target i k s p late) (certificate late) = true := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases s <;> cases p <;> cases late <;>
      decide +kernel
  have move := BraidReduction.check_sound checked
  have once : ((target i k s p late).map Crossing.index).count k = 1 := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases late <;> rfl
  obtain ⟨small,gaps,_,collapse⟩ := SingletonCut.collapse_singleton_at
    ⟨3,target i k s p late⟩ k once
  change small.gaps+1 = 3 at gaps
  have total := move.trans collapse
  exact total.trans (TL₃.detectsUnknot_of_gaps_le_two small (by omega)
    ((jonesCoefficient_markov total).symm.trans unit))

inductive ExtraPosition where
  | before | first | second | after

/-- The four placements of the spare boundary crossing in the candidate family. -/
def fiveCenterProfile (i k : Fin 3) (s p q extra : Sign) (place : ExtraPosition) : BraidWord 3 :=
  [⟨i,s⟩,⟨1,p⟩,⟨k,p.flip⟩,⟨1,p⟩,⟨i,s.flip⟩] ++
    match place with
    | .before => [⟨k,extra⟩,⟨1,q⟩,⟨1,q⟩,⟨1,q⟩]
    | .first => [⟨1,q⟩,⟨k,q.flip⟩,⟨1,q⟩,⟨1,q⟩]
    | .second => [⟨1,q⟩,⟨1,q⟩,⟨k,q.flip⟩,⟨1,q⟩]
    | .after => [⟨1,q⟩,⟨1,q⟩,⟨1,q⟩,⟨k,extra⟩]

/-- A trace rejection or an explicit certificate handles every proposed profile. -/
theorem fiveCenterProfile_detects (i k : Fin 3)
    (ends : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0))
    (s p q extra : Sign) (place : ExtraPosition)
    (unit : jonesCoefficient ⟨3,fiveCenterProfile i k s p q extra place⟩ = oneCoefficient) :
    IsUnknot ⟨3,fiveCenterProfile i k s p q extra place⟩ := by
  have trace := TL₄.unitJones_trace_constraint 2 (by decide)
    (fiveCenterProfile i k s p q extra place) unit
  cases place with
  | before | after =>
    exfalso
    clear unit
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases s <;> cases p <;> cases q <;>
      cases extra <;> revert trace <;> decide +kernel
  | first =>
    by_cases opposite : q = p.flip
    · subst q
      cases p
      · exact fiveCenterCandidate_detects i k ends s .positive false unit
      · exact fiveCenterCandidate_detects i k ends s .negative false unit
    · exfalso
      clear unit
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases s <;> cases p <;> cases q <;>
        simp [Sign.flip] at opposite <;> cases extra <;> revert trace <;> decide +kernel
  | second =>
    by_cases opposite : q = p.flip
    · subst q
      cases p
      · exact fiveCenterCandidate_detects i k ends s .positive true unit
      · exact fiveCenterCandidate_detects i k ends s .negative true unit
    · exfalso
      clear unit
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases s <;> cases p <;> cases q <;>
        simp [Sign.flip] at opposite <;> cases extra <;> revert trace <;> decide +kernel

end Jones.FourStrandNineCrossing
