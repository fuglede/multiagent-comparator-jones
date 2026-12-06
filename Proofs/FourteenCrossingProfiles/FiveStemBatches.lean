import Proofs.FourteenCrossingProfileBatches

/-! Checking five-strand order covers in batches of three-gap stems. -/

namespace Jones.FourteenCrossing

open ThirteenCrossing

def fiveStemBatch (profile : List Nat) (offset size : Nat) : List (List Nat) :=
  ((maximalRunSeeds profile 3).drop offset).take size

theorem ordersFor_eq_five_stem_batches (profile : List Nat) (batches : List (List (List Nat)))
    (partition : batches.flatten = maximalRunSeeds profile 3) :
    ordersFor 4 profile = batches.flatMap (ordersFromReflectedLastSeeds 4 profile) := by
  rw [ordersFor_eq_reflectedSeeds 4 3 profile (by decide) (by decide)]
  change ordersFromReflectedLastSeeds 4 profile (maximalRunSeeds profile 3) = _
  rw [← partition]
  clear partition
  induction batches with
  | nil => rfl
  | cons batch rest ih =>
    rw [List.flatten_cons,List.flatMap_cons,ordersFromReflectedLastSeeds_append,ih]

theorem no_orders_of_empty_stem_batches (profile : List Nat) (batches : List (List (List Nat)))
    (partition : batches.flatten = maximalRunSeeds profile 3)
    (empty : ∀ batch ∈ batches, ordersFromReflectedLastSeeds 4 profile batch = []) :
    ordersFor 4 profile = [] := by
  rw [ordersFor_eq_five_stem_batches profile batches partition]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro order member
  obtain ⟨stem,listed,found⟩ := List.mem_flatMap.mp member
  simp [empty stem listed] at found

end Jones.FourteenCrossing
