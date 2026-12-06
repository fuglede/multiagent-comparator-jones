import Proofs.ThirteenCrossingSignedCover

/-! Independently checked seed batches for the thirteen-crossing signed cover. -/

namespace Jones.ThirteenCrossing

/-- Every signing that survives the hints and matching test is detected. -/
def OrdersCoveredWithHints (n : Nat) (orders : List (List Nat))
    (hints : List Nat → List AdjacentProjection.LoweringHint) : Prop :=
  ∀ r ∈ orders, ∀ w ∈ signedCandidates n r (hints r), IsKnot ⟨n,w⟩ →
    jonesCoefficient ⟨n,w⟩ = oneCoefficient → IsUnknot ⟨n,w⟩

/-- Every surviving signing of the supplied orders is detected. -/
def OrdersCovered (n : Nat) (orders : List (List Nat)) : Prop :=
  OrdersCoveredWithHints n orders (fun _ => [])

theorem OrdersCovered.withHints {n : Nat} {orders : List (List Nat)} (cover : OrdersCovered n orders)
    (hints : List Nat → List AdjacentProjection.LoweringHint) : OrdersCoveredWithHints n orders hints := by
  intro r listed w member knot unit
  exact cover r listed w (mem_signedCandidates_withoutHints member) knot unit

/-- Check a hinted cover using the width-appropriate exact matching evaluator. -/
theorem ordersCovered_of_slotCheck (n : Nat) (orders : List (List Nat))
    (hints : List Nat → List AdjacentProjection.LoweringHint) (finish : BraidWord n → Bool)
    (checked : (orders.all fun r => (signedCandidatesWithSlots n r (hints r)).all finish) = true)
    (sound : ∀ w, finish w = true → IsKnot ⟨n,w⟩ →
      jonesCoefficient ⟨n,w⟩ = oneCoefficient → IsUnknot ⟨n,w⟩) :
    OrdersCoveredWithHints n orders hints := by
  intro r listed w member knot unit
  have accepted := List.all_eq_true.mp (List.all_eq_true.mp checked r listed) w
    (mem_signedCandidatesWithSlots_of_mem member)
  exact sound w accepted knot unit

/-- Check a hinted cover with packed four-strand matching evaluations. -/
theorem ordersCovered_of_fourStrandSlotCheck (orders : List (List Nat))
    (hints : List Nat → List AdjacentProjection.LoweringHint) (finish : BraidWord 3 → Bool)
    (checked : (orders.all fun r => (signedPackedCandidates4WithSlots r (hints r)).all finish) = true)
    (sound : ∀ w, finish w = true → IsKnot ⟨3,w⟩ →
      jonesCoefficient ⟨3,w⟩ = oneCoefficient → IsUnknot ⟨3,w⟩) :
    OrdersCoveredWithHints 3 orders hints := by
  intro r listed w member knot unit
  have accepted := List.all_eq_true.mp (List.all_eq_true.mp checked r listed) w
    (mem_signedPackedCandidates4WithSlots_of_mem member)
  exact sound w accepted knot unit

/-- Check a hinted cover using the six-strand packed evaluator with early sign pruning. -/
theorem ordersCovered_of_sixStrandSlotCheck (orders : List (List Nat))
    (hints : List Nat → List AdjacentProjection.LoweringHint) (finish : BraidWord 5 → Bool)
    (checked : (orders.all fun r => (signedPackedCandidates6WithSlots r (hints r)).all finish) = true)
    (sound : ∀ w, finish w = true → IsKnot ⟨5,w⟩ →
      jonesCoefficient ⟨5,w⟩ = oneCoefficient → IsUnknot ⟨5,w⟩) :
    OrdersCoveredWithHints 5 orders hints := by
  intro r listed w member knot unit
  have accepted := List.all_eq_true.mp (List.all_eq_true.mp checked r listed) w
    (mem_signedPackedCandidates6WithSlots_of_mem member)
  exact sound w accepted knot unit

/-- A six-strand cover may remove signings by checked shortenings before
testing the remaining signings for unit Jones. -/
theorem ordersCovered_of_sixStrandReplayCheck (orders : List (List Nat))
    (hints : List Nat → List AdjacentProjection.LoweringHint)
    (shortens : List Nat → BraidWord 5 → Bool)
    (checked : (orders.all fun r => (remainingSignedPackedCandidates6 r (hints r) (shortens r)).isEmpty) = true)
    (sound : ∀ r w, shortens r w = true → IsKnot ⟨5,w⟩ →
      jonesCoefficient ⟨5,w⟩ = oneCoefficient → IsUnknot ⟨5,w⟩) :
    OrdersCoveredWithHints 5 orders hints := by
  intro r listed w member knot unit
  by_cases hit : shortens r w = true
  · exact sound r w hit knot unit
  · have remaining := mem_remainingSignedPackedCandidates6 member (Bool.eq_false_iff.mpr hit)
    have empty := List.all_eq_true.mp checked r listed
    rw [List.isEmpty_iff.mp empty] at remaining
    exact (List.not_mem_nil remaining).elim

/-- A checked packed cover suffices because it contains every exact signing. -/
theorem ordersCovered_of_sixStrandPackedCheck (orders : List (List Nat))
    (finish : BraidWord 5 → Bool)
    (checked : (orders.all fun r => (signedPackedCandidates6 r []).all finish) = true)
    (sound : ∀ w, finish w = true → IsKnot ⟨5,w⟩ →
      jonesCoefficient ⟨5,w⟩ = oneCoefficient → IsUnknot ⟨5,w⟩) : OrdersCovered 5 orders := by
  intro r listed w member knot unit
  have accepted := List.all_eq_true.mp (List.all_eq_true.mp checked r listed) w
    (mem_signedPackedCandidates6_of_mem member)
  exact sound w accepted knot unit

def checkProfileBatch (n start : Nat) (p : List Nat) (seeds : List (List Nat))
    (finish : BraidWord n → Bool) : Bool :=
  (ordersFromSeeds n start p seeds).all fun r => (signedCandidates n r []).all finish

private theorem checkProfileBatch_append (n start : Nat) (p : List Nat)
    (left right : List (List Nat)) (finish : BraidWord n → Bool) :
    checkProfileBatch n start p (left ++ right) finish =
      (checkProfileBatch n start p left finish && checkProfileBatch n start p right finish) := by
  simp only [checkProfileBatch,ordersFromSeeds_append,List.all_append]

private theorem checkProfileBatch_flatten (n start : Nat) (p : List Nat)
    (batches : List (List (List Nat))) (finish : BraidWord n → Bool) :
    checkProfileBatch n start p batches.flatten finish =
      batches.all (fun seeds => checkProfileBatch n start p seeds finish) := by
  induction batches with
  | nil => simp [checkProfileBatch]
  | cons seeds rest ih => simp only [List.flatten_cons,List.all_cons,checkProfileBatch_append,ih]

/-- The kernel can check each batch separately. Their concatenation must give
the full seed list, and every accepted finishing step must be sound. -/
theorem ordersCovered_of_checkedBatches (n start : Nat) (p : List Nat)
    (width : 2 ≤ start) (within : start ≤ n) (batches : List (List (List Nat)))
    (complete : batches.flatten = maximalRunSeeds p start) (finish : BraidWord n → Bool)
    (verified : batches.all (fun seeds => checkProfileBatch n start p seeds finish) = true)
    (sound : ∀ w, finish w = true → IsKnot ⟨n,w⟩ →
      jonesCoefficient ⟨n,w⟩ = oneCoefficient → IsUnknot ⟨n,w⟩) :
    OrdersCovered n (ordersFor n p) := by
  rw [← checkProfileBatch_flatten,complete] at verified
  intro r listed w eligible knot unit
  rw [ordersFor_eq_maximalRunSeeds n start p width within] at listed
  have hit := List.all_eq_true.mp (List.all_eq_true.mp verified r listed) w eligible
  exact sound w hit knot unit

/-- Search for a checked tightening to the already verified crossing bound. -/
def checkShortening (fuel edits : Nat) (w : BraidWord n) : Bool :=
  (BraidReduction.reduceTo (fun b => decide (b.word.length ≤ 12)) fuel edits ⟨n,w⟩).isSome

theorem checkShortening_sound (fuel edits : Nat) (w : BraidWord n)
    (accepted : checkShortening fuel edits w = true) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  unfold checkShortening at accepted
  cases attempt : BraidReduction.reduceTo (fun b => decide (b.word.length ≤ 12)) fuel edits ⟨n,w⟩ with
  | none => simp [attempt] at accepted
  | some certificate =>
    exact certificate.sound.trans (TwelveCrossing.detects_for_word_length_le_twelve _
      (of_decide_eq_true certificate.accept) (SingletonCut.isKnot_of_markov certificate.sound knot)
      ((jonesCoefficient_markov certificate.sound).symm.trans unit))

/-- Remove covered profiles whose lowering hints are checked independently. -/
theorem reduce_thirteen_to_uncovered_profiles_withProfileHints (covered : Nat → List (List Nat))
    (hints : Nat → List Nat → List Nat → List AdjacentProjection.LoweringHint)
    (checked : ∀ n, (n = 3 ∨ n = 5) → ∀ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n),
      ∀ r ∈ ordersFor n p,
        (hints n p r).all (AdjacentProjection.checkLoweringHint (AdjacentProjection.decodeIndices n r)) = true)
    (certified : ∀ n p, p ∈ covered n → OrdersCoveredWithHints n (ordersFor n p) (hints n p))
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ covered n ∧
        ∃ r ∈ ordersFor n p, ∃ w ∈ signedCandidates n r (hints n p r), IsKnot ⟨n,w⟩ ∧
          jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_thirteen_using_profile_hints hints checked b length knot unit with done |
    ⟨n,width,p,profile,r,listed,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · by_cases ready : p ∈ covered n
    · exact .inl (equiv.mpr (certified n p ready r listed w eligible wKnot wUnit))
    · exact .inr ⟨n,width,p,profile,ready,r,listed,w,eligible,wKnot,wUnit,equiv⟩

/-- Remove covered profiles when the lowering hints depend only on width and order. -/
theorem reduce_thirteen_to_uncovered_profiles_withHints (covered : Nat → List (List Nat))
    (hints : Nat → List Nat → List AdjacentProjection.LoweringHint)
    (checked : ∀ n, (n = 3 ∨ n = 5) → ∀ r ∈ unsignedOrders n (13-2*n),
      (hints n r).all (AdjacentProjection.checkLoweringHint (AdjacentProjection.decodeIndices n r)) = true)
    (certified : ∀ n p, p ∈ covered n → OrdersCoveredWithHints n (ordersFor n p) (hints n))
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ covered n ∧
        ∃ r ∈ ordersFor n p, ∃ w ∈ signedCandidates n r (hints n r), IsKnot ⟨n,w⟩ ∧
          jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) :=
  reduce_thirteen_to_uncovered_profiles_withProfileHints covered (fun n _ => hints n)
    (fun n width p profile r order => checked n width r (List.mem_flatMap.mpr ⟨p,profile,order⟩))
    certified b length knot unit

/-- Checked profiles can be removed from the remaining detection statement. -/
theorem reduce_thirteen_to_uncovered_profiles (covered : Nat → List (List Nat))
    (certified : ∀ n p, p ∈ covered n → OrdersCovered n (ordersFor n p))
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ covered n ∧
        ∃ r ∈ ordersFor n p, ∃ w ∈ signedCandidates n r [], IsKnot ⟨n,w⟩ ∧
          jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) :=
  reduce_thirteen_to_uncovered_profiles_withHints covered (fun _ _ => []) (by simp) certified b length knot unit

end Jones.ThirteenCrossing
