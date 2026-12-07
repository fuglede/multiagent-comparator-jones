import Proofs.FourStrandTwistUniqueness
import Proofs.BarNatanMarkovFiltration
import Proofs.JonesMarkovInvariance

/-!
# Uniqueness under signed full twists

The Artin quotient cancels a positive full twist against its inverse.
This permits applying the positive-twist obstruction to any two
integer indices in the same family.
-/

namespace Jones.TL₄

open ArtinWord (ofWord)

private def positiveFullTwist : BraidWord 3 := addPositiveFullTwists 1 []

private def addNegativeFullTwists : Nat → BraidWord 3 → BraidWord 3
  | 0, w => w
  | n+1, w => ArtinWord.inverseWord positiveFullTwist ++ addNegativeFullTwists n w

/-- Prepend an integer power of the four-strand full twist. -/
def addSignedFullTwists : Int → BraidWord 3 → BraidWord 3
  | .ofNat n, w => addPositiveFullTwists n w
  | .negSucc n, w => addNegativeFullTwists (n+1) w

private theorem positiveFullTwists_succ_eq (n : Nat) (w : BraidWord 3) :
    addPositiveFullTwists (n+1) w = positiveFullTwist ++ addPositiveFullTwists n w := rfl

/-- Increasing the signed twist index prepends one positive full twist
in the Artin quotient. -/
theorem ofWord_addSignedFullTwists_succ (m : Int) (w : BraidWord 3) :
    ofWord (addSignedFullTwists (m+1) w) =
      ofWord (addPositiveFullTwists 1 []) * ofWord (addSignedFullTwists m w) := by
  cases m with
  | ofNat n =>
    change ofWord (addPositiveFullTwists (n+1) w) =
      ofWord positiveFullTwist * ofWord (addPositiveFullTwists n w)
    rw [positiveFullTwists_succ_eq, ArtinWord.ofWord_append]
  | negSucc n =>
    cases n with
    | zero =>
      change ofWord w = ofWord positiveFullTwist *
        ofWord (ArtinWord.inverseWord positiveFullTwist ++ w)
      rw [ArtinWord.ofWord_append, ← ArtinWord.mul_assoc, ArtinWord.inverseWord_right, ArtinWord.one_mul]
    | succ n =>
      change ofWord (addNegativeFullTwists (n+1) w) = ofWord positiveFullTwist *
        ofWord (ArtinWord.inverseWord positiveFullTwist ++ addNegativeFullTwists (n+1) w)
      rw [ArtinWord.ofWord_append, ← ArtinWord.mul_assoc, ArtinWord.inverseWord_right, ArtinWord.one_mul]

private theorem ofWord_addSignedFullTwists_add (m : Int) (d : Nat) (w : BraidWord 3) :
    ofWord (addSignedFullTwists (m+(d : Int)) w) =
      ofWord (addPositiveFullTwists d (addSignedFullTwists m w)) := by
  induction d with
  | zero => simp [addPositiveFullTwists]
  | succ d ih =>
    rw [Int.natCast_succ, ← Int.add_assoc, ofWord_addSignedFullTwists_succ, ih,
      positiveFullTwists_succ_eq d (addSignedFullTwists m w), ArtinWord.ofWord_append]
    rfl

theorem addSignedFullTwists_isKnot_iff (m : Int) (w : BraidWord 3) :
    IsKnot ⟨3,addSignedFullTwists m w⟩ ↔ IsKnot ⟨3,w⟩ := by
  cases m with
  | ofNat n => exact addPositiveFullTwists_isKnot_iff n w
  | negSucc n =>
    have h := ofWord_addSignedFullTwists_add (.negSucc n) (n+1) w
    have zero : Int.negSucc n + ((n+1 : Nat) : Int) = 0 := by omega
    rw [zero] at h
    have mk := Khovanov.Reduction.isKnot_markov ((ArtinWord.ofWord_eq_iff.mp h).markov)
    change IsKnot ⟨3,w⟩ ↔ IsKnot ⟨3,addPositiveFullTwists (n+1)
      (addSignedFullTwists (.negSucc n) w)⟩ at mk
    exact (mk.trans (addPositiveFullTwists_isKnot_iff (n+1) _)).symm

/-- At most one integer full-twist index gives a unit Jones polynomial
in the family of a four-strand knot word. -/
theorem eq_of_unitJones_signedFullTwistIndices
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) {m n : Int}
    (unitM : jonesCoefficient ⟨3,addSignedFullTwists m w⟩ = oneCoefficient)
    (unitN : jonesCoefficient ⟨3,addSignedFullTwists n w⟩ = oneCoefficient) : m = n := by
  have excluded (a b : Int) (lt : a < b)
      (unitA : jonesCoefficient ⟨3,addSignedFullTwists a w⟩ = oneCoefficient)
      (unitB : jonesCoefficient ⟨3,addSignedFullTwists b w⟩ = oneCoefficient) : False := by
    let d := (b-a).toNat
    have sum : a+(d : Int) = b := by dsimp [d]; omega
    have eq := ofWord_addSignedFullTwists_add a d w
    rw [sum] at eq
    have markov := (ArtinWord.ofWord_eq_iff.mp eq).markov
    have unit : jonesCoefficient ⟨3,addPositiveFullTwists d (addSignedFullTwists a w)⟩ =
        oneCoefficient := (jonesCoefficient_markov markov).symm.trans unitB
    exact not_unitJones_of_positiveFullTwist _ ((addSignedFullTwists_isKnot_iff a w).mpr knot)
      unitA d (by dsimp [d]; omega) unit
  rcases Int.lt_trichotomy m n with lt | eq | gt
  · exact False.elim (excluded m n lt unitM unitN)
  · exact eq
  · exact False.elim (excluded n m gt unitN unitM)

end Jones.TL₄
