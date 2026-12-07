import Proofs.FourteenCrossingProfiles.Five7232OrderCheck0
import Proofs.FourteenCrossingProfiles.Five7232OrderCheck1
import Proofs.FourteenCrossingProfiles.Five7232OrderCheck2
import Proofs.FourteenCrossingProfiles.Five7232OrderCheck3

/-! The packed Jones trace rejects the full five-strand 7, 2, 3, 2 profile. -/

namespace Jones.FourteenCrossing.Five7232

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

private theorem allBatchesChecked (offset : Nat) (listed : offset ∈ offsets) :
    (batchOrders offset).all rejects = true := by
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact rejects0
  · exact rejects1
  · exact rejects2
  · exact rejects3

/-- No signing of a listed order survives the necessary Jones evaluation. -/
theorem rejects_all {r : List Nat} (listed : r ∈ ordersFor 4 [7,2,3,2]) {w : BraidWord 4} :
    w ∉ signedPackedCandidates 4 r [] := by
  intro enrolled
  obtain ⟨offset,valid,found⟩ := mem_batch listed
  have rejected := List.all_eq_true.mp (allBatchesChecked offset valid) r found
  unfold rejects at rejected
  rw [Strands5.packedModel_eq] at rejected
  exact packedRejectsAllAtTwo_sound Strands5.model Strands5.loops_le_one Strands5.capLoop_fixed
    (fun _ hw => signedCandidatesWithSlots_indices hw) rejected w enrolled

theorem covered : PackedOrdersCovered 4 (ordersFor 4 [7,2,3,2]) (fun _ => []) := by
  intro r listed w eligible _ _
  exact (rejects_all listed eligible).elim

end Jones.FourteenCrossing.Five7232
