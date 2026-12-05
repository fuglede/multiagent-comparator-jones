import Proofs.ThirteenCrossingSignedCover

/-! Independently checked seed batches for the thirteen-crossing signed cover. -/

namespace Jones.ThirteenCrossing

/-- Every surviving signing of the supplied orders is detected. -/
def OrdersCovered (n : Nat) (orders : List (List Nat)) : Prop :=
  ∀ r ∈ orders, ∀ w ∈ signedCandidates n r [], IsKnot ⟨n,w⟩ →
    jonesCoefficient ⟨n,w⟩ = oneCoefficient → IsUnknot ⟨n,w⟩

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

/-- Checked profiles can be removed from the remaining detection statement. -/
theorem reduce_thirteen_to_uncovered_profiles (covered : Nat → List (List Nat))
    (certified : ∀ n p, p ∈ covered n → OrdersCovered n (ordersFor n p))
    (b : Braid) (length : b.word.length ≤ 13) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 3 ∨ n = 5) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (13-2*n), p ∉ covered n ∧
        ∃ r ∈ ordersFor n p, ∃ w ∈ signedCandidates n r [], IsKnot ⟨n,w⟩ ∧
          jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_thirteen_using_hints (fun _ _ => []) (by simp) b length knot unit with done |
    ⟨n,width,r,order,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · obtain ⟨p,profile,listed⟩ := List.mem_flatMap.mp order
    by_cases ready : p ∈ covered n
    · exact .inl (equiv.mpr (certified n p ready r listed w eligible wKnot wUnit))
    · exact .inr ⟨n,width,p,profile,ready,r,listed,w,eligible,wKnot,wUnit,equiv⟩

end Jones.ThirteenCrossing
