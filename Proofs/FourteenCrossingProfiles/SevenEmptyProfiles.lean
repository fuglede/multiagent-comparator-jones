import Proofs.FourteenCrossingProfileBatches

/-! The seven-strand profiles with empty unsigned covers. -/

namespace Jones.FourteenCrossing

open AdjacentProjection ThirteenCrossing

private def reflectionExcluded : List (List Nat) :=
  [[2,3,2,2,2,3], [2,2,3,2,2,3], [2,2,2,3,2,3], [2,2,2,2,2,4]]

def emptySevenProfiles : List (List Nat) := [2,2,2,2,3,3] :: reflectionExcluded

private theorem reflectionExcluded_checked :
    reflectionExcluded.all (fun p => !reflectionProfilePass 6 p) = true := by
  decide +kernel

private theorem noOrders2233 : ordersFor 6 [2,2,2,2,3,3] = [] := by
  rw [ordersFor_eq_reflectedSeeds 6 2 _ (by decide) (by decide)]
  decide +kernel

theorem emptySevenProfiles_orders_eq_nil (p : List Nat) (listed : p ∈ emptySevenProfiles) :
    ordersFor 6 p = [] := by
  rcases List.mem_cons.mp listed with rfl | reflected
  · exact noOrders2233
  · have rejected := List.all_eq_true.mp reflectionExcluded_checked p reflected
    exact ordersFor_eq_nil_of_reflectionProfile 6 p (by simpa using rejected)

theorem coveredEmptySeven (p : List Nat) (listed : p ∈ emptySevenProfiles)
    (hints : List Nat → List LoweringHint) : PackedOrdersCovered 6 (ordersFor 6 p) hints := by
  intro r order
  simp [emptySevenProfiles_orders_eq_nil p listed] at order

end Jones.FourteenCrossing
