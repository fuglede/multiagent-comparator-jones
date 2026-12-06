import Proofs.FourteenCrossingFiveBandCases
import Proofs.FourteenCrossingProfiles.FiveStemBatches

/-! Partition large five-strand signing checks into smaller packed evaluations. -/

namespace Jones.FourteenCrossing.FiveBandCases

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

/-- The signings that still need the residue check after looking up their replay codes. -/
def signingsWithoutReplays (hints : List Nat → List LoweringHint)
    (entries : List (List Nat × List Nat)) (r : List Nat) : List (BraidWord 4) :=
  (signedCandidatesWithSlots 4 r (hints r)).filter fun w =>
    !((entries.lookup r).getD []).contains (replayWordCode w)

/-- Check only the signings in one slice of the remaining list. -/
def checkSigningSlice (hints : List Nat → List LoweringHint)
    (entries : List (List Nat × List Nat)) (r : List Nat) (slice : Nat × Nat) : Bool :=
  packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 r)
    (((signingsWithoutReplays hints entries r).drop slice.1).take slice.2)

theorem checkOrder_of_signingSlices {hints : List Nat → List LoweringHint}
    {entries : List (List Nat × List Nat)} {r sizes : List Nat}
    (enough : (signingsWithoutReplays hints entries r).length ≤ sizes.sum)
    (checked : (consecutiveSlices 0 sizes).all (checkSigningSlice hints entries r) = true) :
    checkOrder hints entries r = true := by
  have check_eq : checkOrder hints entries r = packedRejectsAllAtTwo Strands5.packedModel
      (decodeIndices 4 r) (signingsWithoutReplays hints entries r) := by
    unfold checkOrder signingsWithoutReplays checkFivePackedOrderWith
    cases entries.lookup r <;> rfl
  rw [check_eq, Strands5.packedModel_eq]
  have conforms (w : BraidWord 4) (member : w ∈ signingsWithoutReplays hints entries r) :
      w.map Crossing.index = decodeIndices 4 r :=
    signedCandidatesWithSlots_indices (List.mem_filter.mp member).1
  apply packedRejectsAllAtTwo_complete Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed conforms
  intro w survives
  obtain ⟨member, residue⟩ := (mem_packedUnitAtTwoForModelSparse_iff Strands5.model
    Strands5.loops_le_one Strands5.capLoop_fixed conforms w).mp survives
  let slices := consecutiveSlices 0 sizes
  let words := signingsWithoutReplays hints entries r
  let rows : Nat × Nat → List (BraidWord 4) := fun (start, width) => (words.drop start).take width
  have partition : (slices.map rows).flatten = words := by
    dsimp only [slices, rows]
    rw [consecutiveSlices_flatten, List.drop_zero]
    exact List.take_of_length_le enough
  obtain ⟨slice, selected, contained⟩ : ∃ slice ∈ slices, w ∈ rows slice := by
    change w ∈ words at member
    rw [← partition, ← List.flatMap_def] at member
    exact List.mem_flatMap.mp member
  have sliceConforms (v : BraidWord 4) (h : v ∈ rows slice) : v.map Crossing.index = decodeIndices 4 r :=
    conforms v (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have check := List.all_eq_true.mp checked _ selected
  unfold checkSigningSlice at check
  rw [Strands5.packedModel_eq] at check
  exact packedRejectsAllAtTwo_sound Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed
    sliceConforms check w ((mem_packedUnitAtTwoForModelSparse_iff Strands5.model Strands5.loops_le_one
      Strands5.capLoop_fixed sliceConforms w).mpr ⟨contained, residue⟩)

end Jones.FourteenCrossing.FiveBandCases
