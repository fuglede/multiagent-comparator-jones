import Proofs.BraidRightReversing

/-! Compose Artin identities with a conjugating braid at each cut. -/

namespace Jones.SignedArtin

/-- Two words in the same interval and the change of frame at its end. -/
structure Interval (n : Nat) where
  source : BraidWord n
  target : BraidWord n
  nextFrame : BraidWord n

def sourceWord (intervals : List (Interval n)) : BraidWord n :=
  intervals.flatMap Interval.source

def targetWord (intervals : List (Interval n)) : BraidWord n :=
  intervals.flatMap Interval.target

/-- Check the intertwining identity on each interval. -/
def transportCheck (fuel : Nat) (final : BraidWord n) :
    (initial : BraidWord n) → List (Interval n) → Bool
  | current, [] => decide (current = final)
  | current, step :: rest =>
    rightReverseWalkCheck (step.source ++ step.nextFrame) (current ++ step.target) fuel &&
      transportCheck fuel final step.nextFrame rest

theorem transportCheck_sound {fuel : Nat} {initial final : BraidWord n} {intervals : List (Interval n)}
    (checked : transportCheck fuel final initial intervals = true) :
    Equivalent (sourceWord intervals ++ final) (initial ++ targetWord intervals) := by
  induction intervals generalizing initial with
  | nil =>
    have same : initial = final := of_decide_eq_true checked
    subst final
    simpa [sourceWord,targetWord] using Equivalent.refl initial
  | cons step rest ih =>
    obtain ⟨stepOK,restOK⟩ := Bool.and_eq_true_iff.mp checked
    have localMove := (rightReverseWalkCheck_sound stepOK).context [] (targetWord rest)
    have restMove := (ih restOK).context step.source []
    have composed := (by
      simpa only [List.append_nil,List.append_assoc] using restMove :
      Equivalent (step.source ++ (sourceWord rest ++ final))
        (step.source ++ (step.nextFrame ++ targetWord rest))).trans (by
      simpa only [List.nil_append,List.append_assoc] using localMove)
    simpa only [sourceWord,targetWord,List.flatMap_cons,List.append_assoc] using composed

/-- The first and last cuts of a closed transport have the same frame. -/
theorem transportCheck_markov {fuel : Nat} {frame : BraidWord n} {intervals : List (Interval n)}
    (checked : transportCheck fuel frame frame intervals = true) :
    MarkovEquivalent ⟨n,sourceWord intervals⟩ ⟨n,targetWord intervals⟩ :=
  markov_of_intertwines (transportCheck_sound checked)

end Jones.SignedArtin
