import Proofs.FourteenCrossingProfiles.FiveStemBatches

/-! Check a stem batch by listing its rows in the expected order. -/

namespace Jones.FourteenCrossing

open ThirteenCrossing

def checkFiveStemOrderIndices (profile : List Nat) (orders : Array (List Nat))
    (slice : Nat × Nat) (indices : List Nat) : Bool :=
  indices.all (fun i => decide (i < orders.size)) &&
    (ordersFromReflectedLastSeeds 4 profile (fiveStemBatch profile slice.1 slice.2) ==
      indices.map (fun i => orders[i]?.getD []))

theorem orders_subset_of_checked_five_stem_indices {profile : List Nat} {orders : List (List Nat)}
    {sizes : List Nat} {indices : Nat × Nat → List Nat}
    (enough : (maximalRunSeedsFromTwo profile 3).length ≤ sizes.sum)
    (checked : (consecutiveSlices 0 sizes).all
      (fun slice => checkFiveStemOrderIndices profile orders.toArray slice (indices slice)) = true) :
    ordersFor 4 profile ⊆ orders := by
  intro order member
  rw [ordersFor_eq_five_stem_batches profile _ (fiveStemBatches_partition _ _ enough)] at member
  obtain ⟨batch, batchListed, orderListed⟩ := List.mem_flatMap.mp member
  obtain ⟨slice, sliceListed, rfl⟩ := List.mem_map.mp batchListed
  have thisSlice := List.all_eq_true.mp checked _ sliceListed
  unfold checkFiveStemOrderIndices at thisSlice
  obtain ⟨bounds, same⟩ := Bool.and_eq_true_iff.mp thisSlice
  rw [beq_iff_eq.mp same] at orderListed
  obtain ⟨i, listed, rfl⟩ := List.mem_map.mp orderListed
  have bound : i < orders.length := by
    simpa using List.all_eq_true.mp bounds _ listed
  simp [List.getElem?_eq_getElem bound]

end Jones.FourteenCrossing
