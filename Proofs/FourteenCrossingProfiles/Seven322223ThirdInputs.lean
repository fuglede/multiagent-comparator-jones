import Proofs.FourteenCrossingProfiles.Seven322223Representatives
import Proofs.FourteenCrossingProfileBatches

/-! Fixed-suffix batches for the third representative of the seven-strand profile. -/

namespace Jones.FourteenCrossing.Seven322223.Third

open AdjacentProjection BoundaryMatchingTransfer BraidRunSigns OverlapPartition ThirteenCrossing

private def indices := decodeIndices 6 third

def suffixes : List (BraidWord 6) := signings (indices.drop 8)

def batch (suffix : BraidWord 6) : List (BraidWord 6) :=
  (unitSigningsAtTwoEndingWith Strands7.packedModel (indices.take 8) suffix).filter fun w =>
    firstPositive w && constantRuns w

theorem mem_batch {hints : List LoweringHint} {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 third hints)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    ∃ suffix ∈ suffixes, w ∈ batch suffix := by
  have listed := mem_signedPackedCandidates_inputs (.inr rfl) eligible
  have checked := signedCandidatesWithSlots_runSigns listed
  have correct := signedCandidatesWithSlots_indices listed
  obtain ⟨positive,_⟩ := signedCandidatesWithSlots_endChecks listed
  refine ⟨w.drop 8,drop_mem_signings checked 8,?_⟩
  apply List.mem_filter.mpr
  constructor
  · have pass := unitAtTwo_of_unit Strands7.model Strands7.vertical Strands7.closes_le
      Strands7.loops_le_one w unit
    rw [← List.take_append_drop 8 w] at pass
    have member := mem_unitSigningsAtTwoEndingWith Strands7.model (w.take 8) (w.drop 8) pass
    rw [Strands7.packedModel_eq]
    simpa only [List.take_append_drop,List.map_take,correct,indices] using member
  · simp only [positive,constantRuns_of_mem_signings checked,Bool.and_self]

end Jones.FourteenCrossing.Seven322223.Third
