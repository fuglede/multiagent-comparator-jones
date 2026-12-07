import Proofs.TwelveCrossingSignedCover
import Proofs.FiveStrandTwelveBulkReplays

namespace Jones.TwelveCrossing

open AdjacentProjection OverlapPartition BraidRunSigns BoundaryMatchingTransfer FiveStrandTwelve

open BraidReduction

private def hintSlots (length : Nat) (hints : List LoweringHint) : List (Nat × Nat × Nat) :=
  hints.filterMap fun h => braidSlots length h.cut h.first h.second h.third

private theorem hintSlots_pass {w : BraidWord 4} {hints : List LoweringHint}
    (pass : noApplicableHints w hints = true) :
    (hintSlots w.length hints).all (fun ps => !(signsAtSlots w ps)) = true := by
  apply List.all_eq_true.mpr
  intro ps member
  obtain ⟨h,listed,computed⟩ := List.mem_filterMap.mp member
  rw [signsAtSlots_correct _ _ _ _ _ _ computed]
  exact List.all_eq_true.mp pass h listed

/-- Signed inputs to the packed matching calculation for one order. -/
def packedEligibleSignings (r : List Nat) (hints : List LoweringHint) : List (BraidWord 4) :=
  let ids := decodeIndices 4 r
  (signingsAvoidingSlots ids (hintSlots ids.length hints)).filter fun w =>
    firstPositive w && seamSigns w && checkEnds w && Strands5.Exterior.determinantTest w

def packedCandidatesWithHints (r : List Nat) (hints : List LoweringHint) : List (BraidWord 4) :=
  packedUnitAtTwoFor (decodeIndices 4 r) (packedEligibleSignings r hints)

private theorem mem_packedEligibleSignings {r : List Nat} {hints : List LoweringHint} {w : BraidWord 4}
    (member : w ∈ candidatesWithHints r hints) :
    w ∈ packedEligibleSignings r hints ∧ unitAtTwo Strands5.model w = true := by
  change w ∈ (signings (decodeIndices 4 r)).filter (fun x =>
    firstPositive x && seamSigns x && checkEnds x && noApplicableHints x hints &&
      Strands5.Exterior.determinantTest x && unitAtTwo Strands5.model x) at member
  obtain ⟨signed,test⟩ := List.mem_filter.mp member
  obtain ⟨passes, unit⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨withHint, determinant⟩ := Bool.and_eq_true_iff.mp passes
  obtain ⟨boundary, noHint⟩ := Bool.and_eq_true_iff.mp withHint
  have length := congrArg List.length (signings_indices signed)
  simp only [List.length_map] at length
  have accelerated : w ∈ signingsAvoidingSlots (decodeIndices 4 r)
      (hintSlots (decodeIndices 4 r).length hints) :=
    mem_signingsAvoidingSlots signed (length ▸ hintSlots_pass noHint)
  exact ⟨List.mem_filter.mpr ⟨accelerated,Bool.and_eq_true_iff.mpr ⟨boundary,determinant⟩⟩,unit⟩

private theorem packedEligibleSignings_indices {r : List Nat} {hints : List LoweringHint}
    {w : BraidWord 4} (listed : w ∈ packedEligibleSignings r hints) :
    w.map Crossing.index = decodeIndices 4 r :=
  signingsAvoidingSlots_indices (List.mem_filter.mp listed).1

theorem mem_packedCandidatesWithHints {r : List Nat} {hints : List LoweringHint} {w : BraidWord 4}
    (member : w ∈ candidatesWithHints r hints) : w ∈ packedCandidatesWithHints r hints := by
  obtain ⟨eligible,unit⟩ := mem_packedEligibleSignings member
  exact mem_packedUnitAtTwoFor_of_unitAtTwo
    (fun _ listed => packedEligibleSignings_indices listed) eligible unit

end Jones.TwelveCrossing

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection BoundaryMatchingTransfer FiveStrandTwelve

abbrev Entry := List Nat × List LoweringHint × List (Nat × Nat)

def hintsChecked (entry : Entry) : Bool :=
  entry.2.1.all (checkLoweringHint (decodeIndices 4 entry.1))

def survivorWords (entry : Entry) : List (BraidWord 4) :=
  entry.2.2.map fun (code,_) => replayWord (code,[])

def coverageChecked (entry : Entry) : Bool :=
  (packedCandidatesWithHints entry.1 entry.2.1).all (survivorWords entry).contains

/-- Check the trace cover using a list of signings whose eligibility has already been checked. -/
theorem coverageChecked_of_signings {entry : Entry} {words : List (BraidWord 4)}
    (eligible : packedEligibleSignings entry.1 entry.2.1 = words)
    (cover : (packedUnitAtTwoFor (decodeIndices 4 entry.1) words).all
      (survivorWords entry).contains = true) : coverageChecked entry = true := by
  simpa only [coverageChecked, packedCandidatesWithHints, eligible] using cover

abbrev SigningEntry := Entry × List Nat

private def signingWords (row : SigningEntry) : List (BraidWord 4) :=
  row.2.map fun code => replayWord (code,[])

def signingsChecked (row : SigningEntry) : Bool :=
  packedEligibleSignings row.1.1 row.1.2.1 == signingWords row

def coverageCheckedWithSignings (row : SigningEntry) : Bool :=
  (packedUnitAtTwoFor (decodeIndices 4 row.1.1) (signingWords row)).all
    (survivorWords row.1).contains

theorem coverageChecked_of_checkedSignings {rows : List SigningEntry}
    (eligible : rows.all signingsChecked = true)
    (cover : rows.all coverageCheckedWithSignings = true) :
    (rows.map Prod.fst).all coverageChecked = true := by
  apply List.all_eq_true.mpr
  intro entry member
  obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
  exact coverageChecked_of_signings
    (beq_iff_eq.mp (List.all_eq_true.mp eligible _ listed)) (List.all_eq_true.mp cover _ listed)

/-- Test whether the replay list covers every eligible signing for this order. -/
def allSigningsReplayed (row : SigningEntry) : Bool :=
  (signingWords row).all (survivorWords row.1).contains

/-- A batch whose eligible signings all have replays needs no matching trace check. -/
theorem coverageChecked_of_allSigningsReplayed {rows : List SigningEntry}
    (eligible : rows.all signingsChecked = true)
    (replayed : rows.all allSigningsReplayed = true) :
    (rows.map Prod.fst).all coverageChecked = true := by
  apply coverageChecked_of_checkedSignings eligible
  apply List.all_eq_true.mpr
  intro row listed
  apply List.all_eq_true.mpr
  intro word member
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
  exact List.all_eq_true.mp (List.all_eq_true.mp replayed row listed) entry.1
    (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp present).1)

def replayWordsChecked (entry : Entry) : Bool :=
  entry.2.2.all fun (code,idx) => modularReplayedAt idx == some (replayWord (code,[]))

private theorem certify_entry_of_cover {entry : Entry}
    (hints : hintsChecked entry = true)
    (cover : ∀ w ∈ candidatesWithHints entry.1 entry.2.1, w ∈ survivorWords entry)
    (replays : replayWordsChecked entry = true) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 entry.1)) = true ∧
        ∀ w ∈ candidatesWithHints entry.1 h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
  refine ⟨entry.2.1,hints,?_⟩
  intro w candidate knot unit
  obtain ⟨⟨code,idx⟩,member,rfl⟩ := List.mem_map.mp (cover w candidate)
  have found : modularReplayedAt idx = some (replayWord (code,[])) :=
    beq_iff_eq.mp (List.all_eq_true.mp replays _ member)
  rw [modularReplayedAt_eq] at found
  exact isUnknot_of_modularReplay (List.mem_of_getElem? found) knot unit

theorem certify_entry {entry : Entry}
    (hints : hintsChecked entry = true) (cover : coverageChecked entry = true)
    (replays : replayWordsChecked entry = true) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 entry.1)) = true ∧
        ∀ w ∈ candidatesWithHints entry.1 h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_entry_of_cover hints
    (fun _ member => List.contains_iff_mem.mp
      (List.all_eq_true.mp cover _ (mem_packedCandidatesWithHints member))) replays

/-- Every signing that passes the original filters appears among the recorded survivors. -/
def signedCover (entries : List Entry) : Prop :=
  ∀ entry ∈ entries, ∀ w ∈ candidatesWithHints entry.1 entry.2.1, w ∈ survivorWords entry

theorem signedCover_append_iff (left right : List Entry) :
    signedCover (left ++ right) ↔ signedCover left ∧ signedCover right := by
  simp only [signedCover, List.mem_append, or_imp, forall_and]

private def unreplayed (row : SigningEntry) : List (BraidWord 4) :=
  (signingWords row).filter fun w => !(survivorWords row.1).contains w

/-- Check for a matching-trace survivor only among signings without a recorded replay. -/
def unreplayedChecked (row : SigningEntry) : Bool :=
  (packedUnitAtTwoFor (decodeIndices 4 row.1.1) (unreplayed row)).isEmpty

theorem signedCover_of_checkedUnreplayed {rows : List SigningEntry}
    (eligible : rows.all signingsChecked = true)
    (cover : rows.all unreplayedChecked = true) : signedCover (rows.map Prod.fst) := by
  intro entry member w candidate
  obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
  apply Classical.byContradiction
  intro absent
  obtain ⟨valid, unit⟩ := mem_packedEligibleSignings candidate
  have exactWords : packedEligibleSignings row.1.1 row.1.2.1 = signingWords row :=
    beq_iff_eq.mp (List.all_eq_true.mp eligible _ listed)
  have inUnreplayed : w ∈ unreplayed row := List.mem_filter.mpr ⟨exactWords ▸ valid, by simp [absent]⟩
  have reaches := mem_packedUnitAtTwoFor_of_unitAtTwo (order := decodeIndices 4 row.1.1)
    (words := unreplayed row) (fun _ member => packedEligibleSignings_indices
      (exactWords.symm ▸ (List.mem_filter.mp member).1)) inUnreplayed unit
  have empty : packedUnitAtTwoFor (decodeIndices 4 row.1.1) (unreplayed row) = [] :=
    List.isEmpty_iff.mp (List.all_eq_true.mp cover _ listed)
  simp [empty] at reaches

/-- Turn a checked list of orders and signing covers into local detection certificates. -/
theorem certify_orders_of_signedCover {orders : List (List Nat)} {entries : List Entry}
    (listedOrders : orders = entries.map Prod.fst)
    (hints : entries.all hintsChecked = true)
    (checked : signedCover entries)
    (replays : entries.all replayWordsChecked = true) :
    ∀ r ∈ orders, ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
  intro r listed
  rw [listedOrders] at listed
  obtain ⟨entry,member,rfl⟩ := List.mem_map.mp listed
  exact certify_entry_of_cover (List.all_eq_true.mp hints _ member) (checked _ member)
    (List.all_eq_true.mp replays _ member)

theorem certify_profile_of_signedCover {profile : List Nat} {entries : List Entry}
    (orders : ordersFor profile = entries.map Prod.fst)
    (hints : entries.all hintsChecked = true)
    (checked : signedCover entries)
    (replays : entries.all replayWordsChecked = true) :
    ∀ r ∈ ordersFor profile, ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_orders_of_signedCover orders hints checked replays

theorem certify_profile {profile : List Nat} {entries : List Entry}
    (orders : ordersFor profile = entries.map Prod.fst)
    (hints : entries.all hintsChecked = true)
    (checked : entries.all coverageChecked = true)
    (replays : entries.all replayWordsChecked = true) :
    ∀ r ∈ ordersFor profile, ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ :=
  certify_profile_of_signedCover orders hints (fun _ listed _ member => List.contains_iff_mem.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked _ listed) _
      (mem_packedCandidatesWithHints member))) replays

end Jones.TwelveCrossing.PackedProfiles
