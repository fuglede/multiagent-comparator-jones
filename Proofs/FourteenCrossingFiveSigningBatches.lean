import Proofs.FourteenCrossingProfileBatches
import Proofs.FourteenCrossingProfiles.FiveStemBatches

/-! Combining packed rejection checks on pieces of a five-strand order. -/

namespace Jones.FourteenCrossing

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

def unlistedFiveSignings (hints : List Nat → List LoweringHint)
    (covered : BraidWord 4 → Bool) (r : List Nat) : List (BraidWord 4) :=
  (signedCandidatesWithSlots 4 r (hints r)).filter fun w => !covered w

/-- It suffices to check residue rejection on batches that partition the
signings outside the replay table. -/
private theorem checkFivePackedOrderWith_of_signing_batches
    {hints : List Nat → List LoweringHint} {covered : BraidWord 4 → Bool}
    {r : List Nat} {batches : List (List (BraidWord 4))}
    (partition : batches.flatten = (signedCandidatesWithSlots 4 r (hints r)).filter
      (fun w => !covered w))
    (checks : batches.all (packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 r)) = true) :
    checkFivePackedOrderWith hints covered r = true := by
  have conforms : ∀ w ∈ batches.flatten, w.map Crossing.index = decodeIndices 4 r := by
    intro w member
    rw [partition] at member
    exact signedCandidatesWithSlots_indices (List.mem_filter.mp member).1
  unfold checkFivePackedOrderWith
  rw [← partition, Strands5.packedModel_eq]
  apply packedRejectsAllAtTwo_complete Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed
    conforms
  intro w member
  obtain ⟨listed, residue⟩ :=
    (mem_packedUnitAtTwoForModelSparse_iff Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed
      conforms w).mp member
  obtain ⟨batch, checkedBatch, listedInBatch⟩ := List.mem_flatten.mp listed
  have localConforms : ∀ v ∈ batch, v.map Crossing.index = decodeIndices 4 r :=
    fun v listed => conforms v (List.mem_flatten.mpr ⟨batch, checkedBatch, listed⟩)
  have checked := List.all_eq_true.mp checks batch checkedBatch
  rw [Strands5.packedModel_eq] at checked
  exact packedRejectsAllAtTwo_sound Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed
    localConforms checked w
    ((mem_packedUnitAtTwoForModelSparse_iff Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed
      localConforms w).mpr ⟨listedInBatch, residue⟩)

/-- Rejection on consecutive slices checks the full list of signings
outside the replay table. -/
theorem checkFivePackedOrderWith_of_signing_slices
    {hints : List Nat → List LoweringHint} {covered : BraidWord 4 → Bool}
    {r : List Nat} {sizes : List Nat}
    (enough : (unlistedFiveSignings hints covered r).length ≤ sizes.sum)
    (checks : (consecutiveSlices 0 sizes).all (fun slice =>
      packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 r)
        (((unlistedFiveSignings hints covered r).drop slice.1).take slice.2)) = true) :
    checkFivePackedOrderWith hints covered r = true := by
  have partition := consecutiveSlices_flatten (unlistedFiveSignings hints covered r) 0 sizes
  rw [List.drop_zero, List.take_of_length_le enough] at partition
  apply checkFivePackedOrderWith_of_signing_batches partition
  simpa only [List.all_map, Function.comp_def] using checks

/-- Apply the remaining sign checks only to the selected part of the unfiltered list. -/
def checkFiveSigningInputSlice (hints : List LoweringHint) (covered : BraidWord 4 → Bool)
    (r : List Nat) (slice : Nat × Nat) : Bool :=
  packedRejectsAllAtTwo Strands5.packedModel (decodeIndices 4 r)
    ((((signingsWithSlots 4 r hints).drop slice.1).take slice.2).filter
      (fun w => !covered w && fiveSigningChecks hints w))

/-- The initial signing list may be partitioned before applying the costly sign and residue checks. -/
theorem checkFivePackedOrderWith_of_signing_input_slices
    {hints : List Nat → List LoweringHint} {covered : BraidWord 4 → Bool}
    {r : List Nat} {sizes : List Nat}
    (enough : (signingsWithSlots 4 r (hints r)).length ≤ sizes.sum)
    (checks : (consecutiveSlices 0 sizes).all (checkFiveSigningInputSlice (hints r) covered r) = true) :
    checkFivePackedOrderWith hints covered r = true := by
  let source := signingsWithSlots 4 r (hints r)
  let slices := consecutiveSlices 0 sizes
  let blocks := slices.map (fun slice => (source.drop slice.1).take slice.2)
  let keep := fun w => !covered w && fiveSigningChecks (hints r) w
  have partition := consecutiveSlices_flatten source 0 sizes
  rw [List.drop_zero, List.take_of_length_le enough] at partition
  apply checkFivePackedOrderWith_of_signing_batches (batches := blocks.map (List.filter keep))
  · rw [← List.filter_flatten]
    change blocks.flatten = source at partition
    rw [partition, signedCandidatesWithSlots_five_eq, List.filter_filter]
  · simp only [blocks, List.all_map, Function.comp_def]
    change slices.all (checkFiveSigningInputSlice (hints r) covered r) = true
    exact checks

end Jones.FourteenCrossing
