import Proofs.CyclicProjectionReplay

/-! Check lower normal orders reached by symmetry followed by exposed cycles. -/

namespace Jones.AdjacentProjection

open SignedArtin SingletonCut

structure SymmetricCyclicRoute where
  source : List Nat
  symmetries : List SymmetryMove
  cycles : List (Nat × Bool)

/-- Apply the symmetries, normalize, and replay the exposed cycles. -/
def SymmetricCyclicRoute.check (n : Nat) (route : SymmetricCyclicRoute) : Bool :=
  ((replaySymmetry n route.symmetries route.source).bind fun mid =>
    replayExposedCycles n route.cycles (normalOrder n mid)).any fun target =>
      orderCode n (normalOrder n target) < orderCode n route.source

/-- A checked route contradicts minimality among words with the same detection data. -/
theorem not_minimum_of_symmetricCyclicRoute (w : BraidWord n) {route : SymmetricCyclicRoute}
    (source : route.source = unsigned w) (checked : route.check n = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ¬ IsLeastDetectionOrder w := by
  intro minimum
  unfold SymmetricCyclicRoute.check at checked
  rw [source] at checked
  cases first : replaySymmetry n route.symmetries (unsigned w) with
  | none => simp [first] at checked
  | some mid =>
    obtain ⟨u,indices,size,uKnot,uUnit,equiv⟩ := replaySymmetry_sound _ w mid first knot unit
    obtain ⟨normalU,normalIndices,normalPerm,toNormal⟩ := normalOrder_lift u
    rw [indices] at normalIndices
    cases rest : replayExposedCycles n route.cycles (unsigned normalU) with
    | none => simp [first, ← normalIndices, rest] at checked
    | some target =>
      obtain ⟨v,targetIndices,perm,toTarget⟩ := replayExposedCycles_sound _ normalU rest
      obtain ⟨z,zIndices,zPerm,finish⟩ := normalOrder_lift v
      have move := toNormal.markov.trans (toTarget.trans finish.markov)
      have bounded : ∀ i ∈ unsigned v, i < n := by
        intro i listed
        obtain ⟨c,_,rfl⟩ := List.mem_map.mp listed
        exact c.index.isLt
      have normalZ : IsNormal z := by
        unfold IsNormal
        rw [zIndices, normalOrder_idem n _ bounded]
      have data : SameDetectionData w z :=
        ⟨zPerm.length_eq.trans (perm.length_eq.trans (normalPerm.length_eq.trans size)),
          isKnot_of_markov move uKnot, (jonesCoefficient_markov move).symm.trans (uUnit.trans unit.symm),
          equiv.trans ⟨move.symm.trans, move.trans⟩⟩
      have notLower := minimum z data normalZ
      rw [zIndices, targetIndices] at notLower
      have smaller : orderCode n (normalOrder n target) < orderCode n (unsigned w) := by
        simpa [first, ← normalIndices, rest] using checked
      omega

theorem not_minimum_of_symmetricCyclicRoutes (w : BraidWord n) {routes : List SymmetricCyclicRoute}
    (listed : unsigned w ∈ routes.map SymmetricCyclicRoute.source)
    (checked : routes.all (SymmetricCyclicRoute.check n) = true)
    (knot : IsKnot ⟨n,w⟩) (unit : jonesCoefficient ⟨n,w⟩ = oneCoefficient) :
    ¬ IsLeastDetectionOrder w := by
  obtain ⟨route, member, source⟩ := List.mem_map.mp listed
  exact not_minimum_of_symmetricCyclicRoute w source (List.all_eq_true.mp checked _ member) knot unit

end Jones.AdjacentProjection
