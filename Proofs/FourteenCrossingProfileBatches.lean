import Proofs.FourteenCrossingSignedCover
import Proofs.MatchingLaurentEvaluation
import Proofs.ThirteenCrossingProfileReplays

/-! Certification of batches of fourteen-crossing signed orders. -/

namespace Jones.FourteenCrossing

open AdjacentProjection BoundaryMatchingTransfer SingletonCut ThirteenCrossing

/-- Finish at the previous crossing bound, at the three-strand theorem, or at a removable singleton. -/
def shorteningTarget (b : Braid) : Bool :=
  decide (b.word.length ≤ 13 ∨ b.gaps ≤ 2) || (b.word.length == 14 &&
    (List.finRange b.gaps).any fun i => (b.word.map Crossing.index).count i == 1)

theorem detects_at_shorteningTarget (b : Braid) (reached : shorteningTarget b = true)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  simp only [shorteningTarget, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true] at reached
  rcases reached with (short | narrow) | ⟨fourteen,i,_,singleton⟩
  · exact detects_for_word_length_le_thirteen b short knot unit
  · exact TL₃.detectsUnknot_of_gaps_le_two b narrow unit
  · obtain ⟨small,_,less,move⟩ := collapse_singleton_at b i singleton
    exact move.trans (detects_for_word_length_le_thirteen small (by omega)
      (isKnot_of_markov move knot) ((jonesCoefficient_markov move).symm.trans unit))

/-- Check one indexed shortening per word in the given batch. -/
def checkIndexedShortenings (recipes : Array (List BraidMarkovReplay.Edit)) :
    List (BraidWord n) → List Nat → Bool
  | [], [] => true
  | w :: words, key :: keys =>
    recipes[key]?.any (BraidMarkovReplay.checkTo ⟨n,w⟩ shorteningTarget) &&
      checkIndexedShortenings recipes words keys
  | _, _ => false

theorem checkIndexedShortenings_sound (recipes : Array (List BraidMarkovReplay.Edit))
    (words : List (BraidWord n)) (keys : List Nat)
    (checked : checkIndexedShortenings recipes words keys = true)
    (w : BraidWord n) (member : w ∈ words) (knot : IsKnot ⟨n,w⟩)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : IsUnknot ⟨n,w⟩ := by
  induction words generalizing keys with
  | nil => simp at member
  | cons a words ih =>
    cases keys with
    | nil => simp [checkIndexedShortenings] at checked
    | cons key keys =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp member with rfl | later
      · cases found : recipes[key]? with
        | none => simp [found] at first
        | some edits =>
          have step : BraidMarkovReplay.checkTo ⟨n,w⟩ shorteningTarget edits = true := by
            simpa [found] using first
          obtain ⟨target,move,reached⟩ := BraidMarkovReplay.checkTo_sound step
          exact move.trans (detects_at_shorteningTarget target reached (isKnot_of_markov move knot)
            ((jonesCoefficient_markov move).symm.trans unit))
      · exact ih keys rest later

/-- Compare the exact Laurent polynomial on each width of the signed cover. -/
def exactUnitTest : (n : Nat) → BraidWord n → Bool
  | 4, w => matchingUnitTest Strands5.model w
  | 6, w => matchingUnitTest Strands7.model w
  | _, _ => true

theorem exactUnitTest_of_unit (w : BraidWord n) (width : n = 4 ∨ n = 6)
    (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) : exactUnitTest n w = true := by
  rcases width with rfl | rfl
  · exact (matchingUnitTest_eq_true_iff Strands5.model Strands5.vertical Strands5.closes_positive w).mpr unit
  · exact (matchingUnitTest_eq_true_iff Strands7.model Strands7.vertical Strands7.closes_positive w).mpr unit

/-- Every packed signing in the listed orders is detected under the given hints. -/
def PackedOrdersCovered (n : Nat) (orders : List (List Nat)) (hints : List Nat → List LoweringHint) : Prop :=
  ∀ r ∈ orders, ∀ w ∈ signedPackedCandidates n r (hints r),
    IsKnot ⟨n,w⟩ → jonesCoefficient ⟨n,w⟩ = oneCoefficient → IsUnknot ⟨n,w⟩

/-- The kernel checks replay validity separately from the packed signings. -/
def checkOrders (n : Nat) (orders : List (List Nat)) (hints : List Nat → List LoweringHint)
    (replays : List Nat → ShorteningTable n) : Bool :=
  orders.all fun r => (signedPackedCandidates n r (hints r)).all fun w =>
    listedShortening (replays r) w || !exactUnitTest n w

theorem packedOrdersCovered_of_checkOrders (n : Nat) (width : n = 4 ∨ n = 6)
    (orders : List (List Nat)) (hints : List Nat → List LoweringHint)
    (replays : List Nat → ShorteningTable n)
    (checkedReplays : ∀ r ∈ orders, checkReplayTableFor shorteningTarget (replays r) = true)
    (checkedOrders : checkOrders n orders hints replays = true) : PackedOrdersCovered n orders hints := by
  intro r listed w eligible knot unit
  have hit := List.all_eq_true.mp (List.all_eq_true.mp checkedOrders r listed) w eligible
  have there : listedShortening (replays r) w = true := by
    simpa [exactUnitTest_of_unit w width unit] using hit
  exact listedReplay_sound shorteningTarget detects_at_shorteningTarget (replays r)
    (checkedReplays r listed) w there knot unit

/-- Combine checks performed on successive pieces of the unsigned order list. -/
theorem packedOrdersCovered_append {n : Nat} {left right : List (List Nat)}
    {hints : List Nat → List LoweringHint}
    (one : PackedOrdersCovered n left hints) (two : PackedOrdersCovered n right hints) :
    PackedOrdersCovered n (left ++ right) hints := by
  intro r listed
  rcases List.mem_append.mp listed with inLeft | inRight
  · exact one r inLeft
  · exact two r inRight

/-- Certify a profile by enumerating only the leading runs of maximal length. -/
theorem packedOrdersCovered_of_maximalRunCheck (n : Nat) (width : n = 4 ∨ n = 6)
    (profile : List Nat) (hints : List Nat → List LoweringHint) (replays : List Nat → ShorteningTable n)
    (checkedReplays : ∀ r, checkReplayTableFor shorteningTarget (replays r) = true)
    (checkedOrders : checkOrders n
      (ordersFromSeeds n 2 profile (maximalRunSeeds profile 2)) hints replays = true) :
    PackedOrdersCovered n (ordersFor n profile) hints := by
  have enough : 2 ≤ n := by omega
  rw [ordersFor_eq_maximalRunSeeds n 2 profile (by decide) enough]
  exact packedOrdersCovered_of_checkOrders n width _ hints replays (fun r _ => checkedReplays r) checkedOrders

/-- Reject the five-strand signings outside a given set of certified words. -/
def checkFivePackedOrderWith (hints : List Nat → List LoweringHint) (covered : BraidWord 4 → Bool)
    (r : List Nat) : Bool :=
  packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 r)
    ((signedCandidatesWithSlots 4 r (hints r)).filter fun w => !covered w)

/-- Reject the five-strand signings that are absent from the shortening table. -/
def checkFivePackedOrder (hints : List Nat → List LoweringHint) (replays : ShorteningTable 4)
    (r : List Nat) : Bool :=
  checkFivePackedOrderWith hints (listedShortening replays) r

/-- Retain the checked lowering hints from a precomputed table. -/
def checkedFiveHints (table : List (List Nat × List LoweringHint)) (r : List Nat) : List LoweringHint :=
  ((table.lookup r).getD []).filter (checkLoweringHint (decodeIndices 4 r))

theorem checkedFiveHints_checked (table : List (List Nat × List LoweringHint)) (r : List Nat) :
    (checkedFiveHints table r).all (checkLoweringHint (decodeIndices 4 r)) = true :=
  List.all_eq_true.mpr (fun _ listed => (List.mem_filter.mp listed).2)

theorem covered_of_fivePackedOrderCheck {hints : List Nat → List LoweringHint}
    {covered : BraidWord 4 → Bool} {r : List Nat}
    (checked : checkFivePackedOrderWith hints covered r = true)
    {w : BraidWord 4} (eligible : w ∈ signedPackedCandidates 4 r (hints r)) : covered w = true := by
  cases hit : covered w with
  | true => rfl
  | false =>
    exfalso
    unfold checkFivePackedOrderWith at checked
    rw [Strands5.packedModel_eq] at checked
    change w ∈ packedUnitAtTwoForModelSparse Strands5.model (decodeIndices 4 r)
      (signedCandidatesWithSlots 4 r (hints r)) at eligible
    have passes := (mem_packedUnitAtTwoForModelSparse_iff Strands5.model Strands5.loops_le_one
      Strands5.capLoop_fixed (fun _ hw => signedCandidatesWithSlots_indices hw) w).mp eligible
    have conforms (v : BraidWord 4) (hv : v ∈ (signedCandidatesWithSlots 4 r (hints r)).filter
        (fun v => !covered v)) : v.map Crossing.index = decodeIndices 4 r :=
      signedCandidatesWithSlots_indices (List.mem_filter.mp hv).1
    have rejected := packedRejectsAllAtTwo_sound Strands5.model Strands5.loops_le_one
      Strands5.capLoop_fixed conforms checked w
    apply rejected
    exact (mem_packedUnitAtTwoForModelSparse_iff Strands5.model Strands5.loops_le_one
      Strands5.capLoop_fixed conforms w).mpr ⟨List.mem_filter.mpr ⟨passes.1,by simp [hit]⟩,passes.2⟩

theorem detects_of_fivePackedOrder {hints : List Nat → List LoweringHint}
    {replays : ShorteningTable 4} {r : List Nat}
    (validReplays : checkReplayTableFor shorteningTarget replays = true)
    (checked : checkFivePackedOrder hints replays r = true)
    {w : BraidWord 4} (eligible : w ∈ signedPackedCandidates 4 r (hints r))
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ :=
  listedReplay_sound shorteningTarget detects_at_shorteningTarget replays validReplays w
    (covered_of_fivePackedOrderCheck checked eligible) knot unit

/-- Restrict the detection problem to profiles whose packed signings still need checks. -/
theorem reduce_to_uncovered_profiles (covered : Nat → List (List Nat))
    (hints : Nat → List Nat → List Nat → List LoweringHint)
    (checked : ∀ n, (n = 4 ∨ n = 6) → ∀ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n),
      ∀ r ∈ ordersFor n p, (hints n p r).all (checkLoweringHint (decodeIndices n r)) = true)
    (certified : ∀ n p, p ∈ covered n → PackedOrdersCovered n (ordersFor n p) (hints n p))
    (b : Braid) (length : b.word.length ≤ 14) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ n, (n = 4 ∨ n = 6) ∧
      ∃ p ∈ TwelveCrossing.multiplicityProfiles n (14-2*n), p ∉ covered n ∧
      ∃ r ∈ ordersFor n p, ∃ w ∈ signedPackedCandidates n r (hints n p r), IsKnot ⟨n,w⟩ ∧
        jonesCoefficient ⟨n,w⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨n,w⟩) := by
  rcases reduce_to_packed_signings hints checked b length knot unit with done |
    ⟨n,width,p,profile,r,listed,w,eligible,wKnot,wUnit,equiv⟩
  · exact .inl done
  · by_cases verified : p ∈ covered n
    · exact .inl (equiv.mpr (certified n p verified r listed w eligible wKnot wUnit))
    · exact .inr ⟨n,width,p,profile,verified,r,listed,w,eligible,wKnot,wUnit,equiv⟩

end Jones.FourteenCrossing
