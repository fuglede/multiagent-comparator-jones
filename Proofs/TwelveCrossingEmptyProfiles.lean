import Proofs.TwelveCrossingOrderCover

/-! Twelve-crossing profiles with empty unsigned covers. -/

namespace Jones.TwelveCrossing

/-- Eight more profiles ruled out by the unsigned order tests. -/
def emptyProfiles : List (List Nat) :=
  [[3, 3, 2, 4], [3, 2, 2, 5], [2, 5, 2, 3], [2, 4, 2, 4],
   [2, 3, 3, 4], [2, 3, 2, 5], [2, 2, 4, 4], [2, 2, 3, 5]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem emptyProfiles_checked : emptyProfiles.flatMap ordersFor = [] := by
  decide +kernel

theorem ordersFor_eq_nil_of_emptyProfiles {p : List Nat} (listed : p ∈ emptyProfiles) :
    ordersFor p = [] :=
  List.flatMap_eq_nil_iff.mp emptyProfiles_checked p listed

end Jones.TwelveCrossing
