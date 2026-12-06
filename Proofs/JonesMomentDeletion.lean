import Proofs.JonesFirstMomentAtOne
import Proofs.ThreeStrandDetection
import Proofs.BraidMirror

/-!
# First Jones moment from single-crossing deletions

The first moment changes by a signed multiple of the values at one of
the original closure and the oriented smoothing. Both values are
computed from closure permutations. Summing the changes to the mirror
gives the first moment itself because mirroring negates it.
-/

namespace Jones

open ClosurePermutation CoxeterBraid ExactEvaluator SparseLaurent

private def closureValue (w : List (Fin n)) : Int := (-2 : Int) ^ (cycleCount w - 1)

private theorem jonesAtOne_eq_closureValue (w : BraidWord n) :
    jonesAtOne ⟨n,w⟩ = closureValue (w.map Crossing.index) := by
  rw [jonesAtOne_eq_components, closureCount_eq_cycleCount]
  rfl

private def deletionWeight (whole : Int) (remaining : List (Fin n)) : Int :=
  -2 * closureValue remaining - 4 * whole

private def signedDeletions (whole : Int) (front : List (Fin n)) : BraidWord n → Int
  | [] => 0
  | c :: back =>
    c.sign.exponent * deletionWeight whole (front ++ back.map Crossing.index) +
      signedDeletions whole (front ++ [c.index]) back

/-- Compute the first Jones moment using one closure permutation per crossing deletion. -/
def firstMomentByDeletion (w : BraidWord n) : Int :=
  signedDeletions (closureValue (w.map Crossing.index)) [] w

private theorem firstMoment_mirror (w : BraidWord n) :
    jonesFirstMoment ⟨n,w.map Crossing.mirror⟩ = -jonesFirstMoment ⟨n,w⟩ := by
  have coefficients : coefficient (referencePolynomial ⟨n,w.map Crossing.mirror⟩) =
      coefficient (reflectDegrees (referencePolynomial ⟨n,w⟩)) := by
    funext e
    rw [referencePolynomial_correct, coefficient_reflectDegrees, referencePolynomial_correct]
    exact ThreeStrand.jonesCoefficient_mirror w e
  exact (firstMoment_congr coefficients).trans (firstMoment_reflectDegrees _)

private theorem firstMoment_switch (front back : BraidWord n) (c : Crossing n) :
    jonesFirstMoment ⟨n,front ++ c :: back⟩ - jonesFirstMoment ⟨n,front ++ c.mirror :: back⟩ =
      2 * c.sign.exponent * deletionWeight (closureValue ((front ++ c :: back).map Crossing.index))
        (front.map Crossing.index ++ back.map Crossing.index) := by
  obtain ⟨i,s⟩ := c
  have changeMoment := (jonesMoments_skein front back i).2
  rw [jonesAtOne_eq_closureValue, jonesAtOne_eq_closureValue] at changeMoment
  simp only [List.map_append, List.map_cons] at changeMoment
  cases s <;>
    simp only [Sign.exponent, Crossing.mirror, Sign.flip, List.map_append, List.map_cons,
      deletionWeight] <;> omega

private theorem firstMoment_mirror_delta (front w : BraidWord n) :
    jonesFirstMoment ⟨n,front ++ w⟩ - jonesFirstMoment ⟨n,front ++ w.map Crossing.mirror⟩ =
      2 * signedDeletions (closureValue ((front ++ w).map Crossing.index))
        (front.map Crossing.index) w := by
  induction w generalizing front with
  | nil => simp [signedDeletions]
  | cons c back ih =>
    have later := ih (front ++ [c.mirror])
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, Crossing.mirror] at later
    have head := firstMoment_switch front back c
    simp only [List.map_append, List.map_cons, signedDeletions, Crossing.mirror, Int.mul_assoc] at head ⊢
    omega

theorem jonesFirstMoment_eq_byDeletion (w : BraidWord n) :
    jonesFirstMoment ⟨n,w⟩ = firstMomentByDeletion w := by
  have delta := firstMoment_mirror_delta [] w
  simp only [List.nil_append, List.map_nil, firstMoment_mirror] at delta
  unfold firstMomentByDeletion
  omega

end Jones
