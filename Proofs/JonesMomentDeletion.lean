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

theorem ClosurePermutation.cycleCount_insert_changes_one (front back : List (Fin n)) (i : Fin n) :
    cycleCount (front ++ i :: back) + 1 = cycleCount (front ++ back) ∨
      cycleCount (front ++ back) + 1 = cycleCount (front ++ i :: back) := by
  simp only [← closureCount_eq_cycleCount]
  rw [closureCount_cycle front (i :: back), closureCount_cycle front back]
  simp only [List.cons_append, closureCount_eq_cycleCount]
  exact cycleCount_cons_changes_one i (back ++ front)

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

/-- Flag the crossings in the second list whose deletion gives a knot closure. -/
def knotDeletionFlags (front : List (Fin n)) : List (Fin n) → List Bool
  | [] => []
  | i :: back => (cycleCountByUnion (front ++ back) == 1) :: knotDeletionFlags (front ++ [i]) back

def signedFlagSum : List Bool → List Sign → Int
  | keep :: flags, s :: signs => (if keep then s.exponent else 0) + signedFlagSum flags signs
  | _, _ => 0

private theorem signedDeletions_eq_six_mul_signedFlagSum (front : List (Fin n)) (w : BraidWord n)
    (two : cycleCount (front ++ w.map Crossing.index) = 2) :
    signedDeletions (-2) front w =
      6 * signedFlagSum (knotDeletionFlags front (w.map Crossing.index)) (w.map Crossing.sign) := by
  induction w generalizing front with
  | nil => rfl
  | cons c back ih =>
    have nextTwo : cycleCount ((front ++ [c.index]) ++ back.map Crossing.index) = 2 := by
      simpa only [List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using two
    have changes := cycleCount_insert_changes_one front (back.map Crossing.index) c.index
    simp only [List.map_cons] at two
    rw [two] at changes
    simp only [signedDeletions, List.map_cons, knotDeletionFlags, signedFlagSum, ih _ nextTwo,
      deletionWeight, closureValue, cycleCountByUnion_eq]
    have counts : cycleCount (front ++ back.map Crossing.index) = 1 ∨
        cycleCount (front ++ back.map Crossing.index) = 3 := by omega
    rcases counts with count | count
    · rw [count]
      change c.sign.exponent * 6 + _ = 6 * (c.sign.exponent + _)
      omega
    · rw [count]
      change c.sign.exponent * 0 + _ = 6 * (0 + _)
      omega

/-- For a two-component closure, the first Jones moment is six times the
signed count of crossings whose deletion gives a knot. -/
theorem firstMomentByDeletion_eq_six_mul_signedFlagSum (w : BraidWord n)
    (two : cycleCount (w.map Crossing.index) = 2) :
    firstMomentByDeletion w =
      6 * signedFlagSum (knotDeletionFlags [] (w.map Crossing.index)) (w.map Crossing.sign) := by
  unfold firstMomentByDeletion closureValue
  rw [two]
  exact signedDeletions_eq_six_mul_signedFlagSum [] w two

end Jones
