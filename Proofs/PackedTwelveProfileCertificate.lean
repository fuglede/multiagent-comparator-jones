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

private def eligible (r : List Nat) (hints : List LoweringHint) : List (BraidWord 4) :=
  let ids := decodeIndices 4 r
  (signingsAvoidingSlots ids (hintSlots ids.length hints)).filter fun w =>
    firstPositive w && seamSigns w && checkEnds w && noApplicableHints w hints &&
      Strands5.Exterior.determinantTest w

def packedCandidatesWithHints (r : List Nat) (hints : List LoweringHint) : List (BraidWord 4) :=
  packedUnitAtTwoFor (decodeIndices 4 r) (eligible r hints)

theorem mem_packedCandidatesWithHints {r : List Nat} {hints : List LoweringHint} {w : BraidWord 4}
    (member : w ∈ candidatesWithHints r hints) : w ∈ packedCandidatesWithHints r hints := by
  change w ∈ (signings (decodeIndices 4 r)).filter (fun x =>
    firstPositive x && seamSigns x && checkEnds x && noApplicableHints x hints &&
      Strands5.Exterior.determinantTest x && unitAtTwo Strands5.model x) at member
  obtain ⟨signed,test⟩ := List.mem_filter.mp member
  obtain ⟨passes, unit⟩ := Bool.and_eq_true_iff.mp test
  have noHint := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passes).1).2
  have length := congrArg List.length (signings_indices signed)
  simp only [List.length_map] at length
  have accelerated : w ∈ signingsAvoidingSlots (decodeIndices 4 r)
      (hintSlots (decodeIndices 4 r).length hints) :=
    mem_signingsAvoidingSlots signed (length ▸ hintSlots_pass noHint)
  exact mem_packedUnitAtTwoFor_of_unitAtTwo
    (fun _ listed => signingsAvoidingSlots_indices (List.mem_filter.mp listed).1)
    (List.mem_filter.mpr ⟨accelerated,passes⟩) unit

end Jones.TwelveCrossing

namespace Jones.TwelveCrossing.PackedProfiles

open AdjacentProjection FiveStrandTwelve

abbrev Entry := List Nat × List LoweringHint × List (Nat × Nat)

def hintsChecked (entry : Entry) : Bool :=
  entry.2.1.all (checkLoweringHint (decodeIndices 4 entry.1))

def survivorWords (entry : Entry) : List (BraidWord 4) :=
  entry.2.2.map fun (code,_) => replayWord (code,[])

def coverageChecked (entry : Entry) : Bool :=
  (packedCandidatesWithHints entry.1 entry.2.1).all (survivorWords entry).contains

def replayWordsChecked (entry : Entry) : Bool :=
  entry.2.2.all fun (code,idx) => modularReplayedAt idx == some (replayWord (code,[]))

theorem certify_entry {entry : Entry}
    (hints : hintsChecked entry = true) (cover : coverageChecked entry = true)
    (replays : replayWordsChecked entry = true) :
    ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 entry.1)) = true ∧
        ∀ w ∈ candidatesWithHints entry.1 h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
  refine ⟨entry.2.1,hints,?_⟩
  intro w candidate knot unit
  have packed := mem_packedCandidatesWithHints candidate
  have inSmall : w ∈ survivorWords entry :=
    List.contains_iff_mem.mp (List.all_eq_true.mp cover _ packed)
  obtain ⟨⟨code,idx⟩,member,rfl⟩ := List.mem_map.mp inSmall
  have found : modularReplayedAt idx = some (replayWord (code,[])) :=
    beq_iff_eq.mp (List.all_eq_true.mp replays _ member)
  rw [modularReplayedAt_eq] at found
  exact isUnknot_of_modularReplay (List.mem_of_getElem? found) knot unit

theorem certify_profile {profile : List Nat} {entries : List Entry}
    (orders : ordersFor profile = entries.map Prod.fst)
    (hints : entries.all hintsChecked = true)
    (checked : entries.all coverageChecked = true)
    (replays : entries.all replayWordsChecked = true) :
    ∀ r ∈ ordersFor profile, ∃ h : List LoweringHint,
      h.all (checkLoweringHint (decodeIndices 4 r)) = true ∧
        ∀ w ∈ candidatesWithHints r h, IsKnot ⟨4,w⟩ →
          jonesCoefficient ⟨4,w⟩ = oneCoefficient → IsUnknot ⟨4,w⟩ := by
  intro r listed
  rw [orders] at listed
  obtain ⟨entry,member,rfl⟩ := List.mem_map.mp listed
  exact certify_entry (List.all_eq_true.mp hints _ member) (List.all_eq_true.mp checked _ member)
    (List.all_eq_true.mp replays _ member)

end Jones.TwelveCrossing.PackedProfiles
