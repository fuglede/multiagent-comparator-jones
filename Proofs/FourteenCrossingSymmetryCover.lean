import Proofs.FourteenCrossingProfileBatches

/-! Assemble a packed signing cover from checked unsigned symmetry routes. -/

namespace Jones.FourteenCrossing

open AdjacentProjection

structure SymmetryRoute where
  source : List Nat
  steps : List SymmetryMove
  target : List Nat

def SymmetryRoute.check (n : Nat) (representatives : List (List Nat)) (route : SymmetryRoute) : Bool :=
  (route.source.all (fun i => decide (i < n)) && decide (route.source.length ≤ 14)) &&
    replaySymmetry n route.steps route.source == some route.target && representatives.contains route.target

/-- Every signing in the source orders can use a certificate at its routed representative. -/
theorem reduce_to_symmetry_representatives (width : n = 4 ∨ n = 6)
    {routes : List SymmetryRoute} {representatives : List (List Nat)}
    (checked : routes.all (SymmetryRoute.check n representatives) = true)
    {r : List Nat} (listed : r ∈ routes.map SymmetryRoute.source)
    {hints : List LoweringHint} {w : BraidWord n} (eligible : w ∈ signedPackedCandidates n r hints)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    IsUnknot ⟨n,w⟩ ∨ ∃ target ∈ representatives, ∃ v ∈ signedPackedCandidates n target [],
      IsKnot ⟨n,v⟩ ∧ jonesCoefficient ⟨n,v⟩ = oneCoefficient ∧ (IsUnknot ⟨n,w⟩ ↔ IsUnknot ⟨n,v⟩) := by
  obtain ⟨⟨source,steps,target⟩,route,rfl⟩ := List.mem_map.mp listed
  have accepted := List.all_eq_true.mp checked _ route
  simp only [SymmetryRoute.check,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨bounded,length⟩,replayed⟩,representative⟩ := accepted
  have bound : ∀ i ∈ source, i < n :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp bounded i hi)
  rcases transport_packedSigning_by_symmetry width bound (of_decide_eq_true length)
      (beq_iff_eq.mp replayed) eligible knot unit with done | candidate
  · exact .inl done
  · exact .inr ⟨target,List.contains_iff_mem.mp representative,candidate⟩

theorem packedOrdersCovered_of_symmetryRoutes (width : n = 4 ∨ n = 6)
    {routes : List SymmetryRoute} {representatives : List (List Nat)}
    {hints : List Nat → List LoweringHint}
    (checked : routes.all (SymmetryRoute.check n representatives) = true)
    (covered : PackedOrdersCovered n representatives (fun _ => [])) :
    PackedOrdersCovered n (routes.map SymmetryRoute.source) hints := by
  intro r listed w eligible knot unit
  rcases reduce_to_symmetry_representatives width checked listed eligible knot unit with done |
    ⟨target,member,v,signed,vKnot,vUnit,equiv⟩
  · exact done
  · exact equiv.mpr (covered target member v signed vKnot vUnit)

end Jones.FourteenCrossing
