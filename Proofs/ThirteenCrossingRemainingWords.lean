import Proofs.ThirteenCrossingCertifiedProfiles
import Proofs.ThirteenCrossingHintedProfiles.Profile33232

/-! Explicit signed words left by the thirteen-crossing detection certificate. -/

namespace Jones.ThirteenCrossing

open AdjacentProjection HintedProfiles

/-- The outstanding six-strand words in the thirteen-crossing reduction. -/
def pendingThirteenCrossingWords : List (BraidWord 5) :=
  pending33232

private def remainingHints (n : Nat) (p : List Nat) : List Nat → List LoweringHint :=
  if p ∈ certifiedHintedProfiles n then certifiedHintsFor n p
  else if n = 5 ∧ p = [3,3,2,3,2] then hints33232
  else certifiedHintsFor n p

private theorem remainingHints_checked (n : Nat) (p r : List Nat) :
    (remainingHints n p r).all (checkLoweringHint (decodeIndices n r)) = true := by
  unfold remainingHints
  split
  · exact certifiedHintsFor_checked n p r
  · split
    next same =>
      rw [same.1]
      exact hints33232_checked r
    · exact certifiedHintsFor_checked n p r

private theorem coveredWithRemainingHints (n : Nat) (p : List Nat)
    (covered : p ∈ certifiedHintedProfiles n) :
    OrdersCoveredWithHints n (ordersFor n p) (remainingHints n p) := by
  simpa only [remainingHints, ite_eq_left covered] using certifiedHintedProfiles_covered n p covered

/-- Every unresolved case with at most thirteen crossings reduces to a listed signed word. -/
theorem reduce_thirteen_to_pending_words (b : Braid) (length : b.word.length ≤ 13)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ w ∈ pendingThirteenCrossingWords,
      IsKnot ⟨5,w⟩ ∧ jonesCoefficient ⟨5,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨5,w⟩) := by
  rcases reduce_thirteen_to_uncovered_profiles_withProfileHints certifiedHintedProfiles remainingHints
      (fun n _ p _ r _ => remainingHints_checked n p r) coveredWithRemainingHints
      b length knot unit with done | ⟨n,width,p,profile,excluded,r,order,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · rcases width with rfl | rfl
    · have member : p ∈ (TwelveCrossing.multiplicityProfiles 3 7).filter
          (· ∉ certifiedHintedProfiles 3) := List.mem_filter.mpr ⟨profile, by simpa using excluded⟩
      rw [remainingFourStrandProfiles_empty] at member
      exact (List.not_mem_nil member).elim
    · have member : p ∈ (TwelveCrossing.multiplicityProfiles 5 3).filter
          (· ∉ certifiedHintedProfiles 5) := List.mem_filter.mpr ⟨profile, by simpa using excluded⟩
      rw [remainingSixStrandProfiles_exact] at member
      have same := List.mem_singleton.mp member
      subst p
      have accepts : w ∈ signedCandidates 5 r (hints33232 r) := by
        simpa [remainingHints, excluded] using eligible
      rcases detect_or_pending33232 r order w accepts wKnot wUnit with done | pending
      · exact .inl (equiv.mpr done)
      · exact .inr ⟨w, pending, wKnot, wUnit, equiv⟩

end Jones.ThirteenCrossing
