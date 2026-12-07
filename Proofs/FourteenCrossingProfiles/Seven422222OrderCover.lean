import Proofs.FourteenCrossingProfiles.Seven422222OrderCheck0
import Proofs.FourteenCrossingProfiles.Seven422222OrderCheck1
import Proofs.FourteenCrossingProfiles.Seven422222OrderCheck2
import Proofs.FourteenCrossingProfiles.Seven422222OrderCheck3

/-! Detection of every signing of the first checked seven-strand order. -/

namespace Jones.FourteenCrossing.Seven422222Order

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) : rejects offset = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects1
  · exact rejects2
  · exact rejects3

/-- Any signing of this order in the packed cover is detected. -/
theorem detects {hints : List LoweringHint} {w : BraidWord 6}
    (member : w ∈ signedPackedCandidates 6 order hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  by_cases known : w ∈ Seven422222Signings.signings
  · exact Seven422222Signings.detects w known knot unit
  have candidate := mem_signedPackedCandidates_seven_withoutHints member
  change w ∈ packedUnitAtTwoForModelSparse Strands7.packedModel (decodeIndices 6 order)
    (signedCandidatesWithSlots 6 order []) at candidate
  rw [Strands7.packedModel_eq] at candidate
  have conforms (v : BraidWord 6) (listed : v ∈ signedCandidatesWithSlots 6 order []) :
      v.map Crossing.index = decodeIndices 6 order := signedCandidatesWithSlots_indices listed
  obtain ⟨input,passes⟩ := (mem_packedUnitAtTwoForModelSparse_iff Strands7.model
    Strands7.loops_le_one Strands7.capLoop_fixed conforms w).mp candidate
  obtain ⟨offset,listed,found⟩ := mem_batch input
  have unverified : w ∈ unchecked offset :=
    List.mem_filter.mpr ⟨found, by simp [known]⟩
  have enrolled := (mem_packedUnitAtTwoForModelSparse_iff Strands7.model Strands7.loops_le_one
    Strands7.capLoop_fixed (unchecked_indices offset) w).mpr ⟨unverified,passes⟩
  have rejected := allBatchesChecked offset listed
  unfold rejects at rejected
  rw [Strands7.packedModel_eq] at rejected
  exact (packedRejectsAllAtTwo_sound Strands7.model Strands7.loops_le_one Strands7.capLoop_fixed
    (unchecked_indices offset) rejected w enrolled).elim

end Jones.FourteenCrossing.Seven422222Order
