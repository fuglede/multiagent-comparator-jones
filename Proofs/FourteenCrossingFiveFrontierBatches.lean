import Proofs.FourteenCrossingProfiles.FiveStemBatches

/-! Bounded checks for the five-strand order and signing lists. -/

namespace Jones.FourteenCrossing

open ThirteenCrossing

/-- Compare the orders produced by one stem batch with a supplied list. -/
def checkFiveStemOrders (profile : List Nat) (orders : List (List Nat)) (slice : Nat × Nat) : Bool :=
  (ordersFromReflectedLastSeeds 4 profile (fiveStemBatch profile slice.1 slice.2)).all
    orders.contains

theorem orders_subset_of_checked_five_stems {profile : List Nat} {orders : List (List Nat)}
    {sizes : List Nat} (enough : (maximalRunSeedsFromTwo profile 3).length ≤ sizes.sum)
    (checked : (consecutiveSlices 0 sizes).all (checkFiveStemOrders profile orders) = true) :
    ordersFor 4 profile ⊆ orders := by
  intro order member
  rw [ordersFor_eq_five_stem_batches profile _ (fiveStemBatches_partition _ _ enough)] at member
  obtain ⟨batch, batchListed, orderListed⟩ := List.mem_flatMap.mp member
  obtain ⟨⟨offset, size⟩, sliceListed, rfl⟩ := List.mem_map.mp batchListed
  exact List.contains_iff_mem.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checked _ sliceListed) _ orderListed)

/-- A Boolean check of every consecutive slice checks the whole list. -/
theorem all_of_checked_five_slices {rows : List α} {sizes : List Nat} {test : α → Bool}
    (enough : rows.length ≤ sizes.sum)
    (checked : (consecutiveSlices 0 sizes).all
      (fun slice => ((rows.drop slice.1).take slice.2).all test) = true) :
    rows.all test = true := by
  have partition := consecutiveSlices_flatten rows 0 sizes
  rw [List.drop_zero, List.take_of_length_le enough] at partition
  apply List.all_eq_true.mpr
  intro row listed
  rw [← partition] at listed
  obtain ⟨batch, batchListed, rowListed⟩ := List.mem_flatten.mp listed
  obtain ⟨slice, sliceListed, rfl⟩ := List.mem_map.mp batchListed
  exact List.all_eq_true.mp (List.all_eq_true.mp checked _ sliceListed) _ rowListed

end Jones.FourteenCrossing
