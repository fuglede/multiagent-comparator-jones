import Proofs.FourteenCrossingSevenCyclicExclusions
import Proofs.FourteenCrossingCyclicExclusions
import Proofs.FourteenCrossingProfiles.Five2642CyclicExclusions
import Proofs.FourteenCrossingProfiles.Five3263CyclicExclusions
import Proofs.FourteenCrossingProfiles.Five3362CyclicExclusions

/-! The unsigned orders excluded by the registered cyclic-lowering certificates. -/

namespace Jones.FourteenCrossing

open AdjacentProjection

private def additionalRoutes : CyclicLoweringRoutes :=
  Five2642.cyclicRoutes ++ Five3263.cyclicRoutes ++ Five3362.cyclicRoutes

private theorem additionalRoutes_checked : checkCyclicLoweringRoutes 4 additionalRoutes = true := by
  simp only [additionalRoutes, checkCyclicLoweringRoutes_append, Five2642.cyclicRoutes_checked,
    Five3263.cyclicRoutes_checked, Five3362.cyclicRoutes_checked]
  rfl

def registeredCyclicExclusions (n : Nat) : List (List Nat) :=
  cyclicExclusions n ++
    if n = 4 then additionalRoutes.map Prod.fst
    else if n = 6 then SevenCyclic.exclusions else []

theorem cyclicExclusions_subset (n : Nat) : cyclicExclusions n ⊆ registeredCyclicExclusions n :=
  fun _ member => List.mem_append_left _ member

theorem exclusions2642_subset : Five2642.exclusions ⊆ registeredCyclicExclusions 4 := by
  intro r hr
  obtain ⟨route, member, rfl⟩ := List.mem_map.mp hr
  apply List.mem_append_right
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ member))

theorem exclusions3263_subset : Five3263.exclusions ⊆ registeredCyclicExclusions 4 := by
  intro r hr
  obtain ⟨route, member, rfl⟩ := List.mem_map.mp hr
  apply List.mem_append_right
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ member))

theorem exclusions3362_subset : Five3362.exclusions ⊆ registeredCyclicExclusions 4 := by
  intro r hr
  obtain ⟨route, member, rfl⟩ := List.mem_map.mp hr
  apply List.mem_append_right
  exact List.mem_map_of_mem (List.mem_append_right _ member)

theorem not_least_of_registeredCyclicExclusion (w : BraidWord n)
    (listed : unsigned w ∈ registeredCyclicExclusions n) : ¬ IsLeastNormal w := by
  rcases List.mem_append.mp listed with original | additional
  · exact not_least_of_cyclicExclusion w original
  by_cases width : n = 4
  · subst n
    exact not_least_of_cyclicLoweringRoute w additionalRoutes_checked (by simpa using additional)
  · by_cases seven : n = 6
    · subst n
      exact SevenCyclic.not_least_of_exclusion w (by simpa using additional)
    · simp [width, seven] at additional

end Jones.FourteenCrossing
