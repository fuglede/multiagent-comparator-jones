import Proofs.ProjectionSymmetryReplay

/-! Check lower normal orders reached by cycling exposed crossings. -/

namespace Jones.AdjacentProjection

open SignedArtin

/-- Move a specified crossing to either end using distant commutations, then cycle it. -/
def exposedCycle (n : Nat) (order : List Nat) (position : Nat) (toEnd : Bool) : Option (List Nat) := do
  let i ← order[position]?
  let rest := order.eraseIdx position
  let rearranged := if toEnd then i :: rest else rest ++ [i]
  let cut := if toEnd then 1 else rest.length
  let cycled ← replaySymmetry n [.commute rearranged, .rotate cut] order
  return normalOrder n cycled

private theorem exposedCycle_sound (w : BraidWord n) {position : Nat} {toEnd : Bool} {target : List Nat}
    (checked : exposedCycle n (unsigned w) position toEnd = some target) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.Perm w ∧ MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ := by
  unfold exposedCycle at checked
  cases read : (unsigned w)[position]? with
  | none => simp [read] at checked
  | some i =>
    simp only [read, bind, Option.bind] at checked
    let rest := (unsigned w).eraseIdx position
    let rearranged := if toEnd then i :: rest else rest ++ [i]
    let cut := if toEnd then 1 else rest.length
    change Option.bind (replaySymmetry n [.commute rearranged, .rotate cut] (unsigned w))
      (fun r => some (normalOrder n r)) = some target at checked
    cases step : replaySymmetry n [.commute rearranged, .rotate cut] (unsigned w) with
    | none => simp [step] at checked
    | some cycled =>
      have orderEq : normalOrder n cycled = target := by simpa [step] using checked
      obtain ⟨u,form,perm,move⟩ := replaySymmetry_markov _ w (by trivial) step
      obtain ⟨v,normal,laterPerm,laterMove⟩ := normalOrder_lift u
      rw [form,orderEq] at normal
      exact ⟨v,normal,laterPerm.trans perm,move.trans laterMove.markov⟩

/-- A path through adjacent projection normal orders. A true direction moves the crossing to the end. -/
def replayExposedCycles (n : Nat) : List (Nat × Bool) → List Nat → Option (List Nat)
  | [], order => some order
  | (position,toEnd) :: rest, order => (exposedCycle n order position toEnd).bind (replayExposedCycles n rest)

theorem replayExposedCycles_sound (path : List (Nat × Bool)) (w : BraidWord n) {target : List Nat}
    (checked : replayExposedCycles n path (unsigned w) = some target) :
    ∃ v : BraidWord n, unsigned v = target ∧ v.Perm w ∧ MarkovEquivalent ⟨n,w⟩ ⟨n,v⟩ := by
  induction path generalizing w with
  | nil => exact ⟨w,Option.some.inj checked,.refl _, .refl _⟩
  | cons step path ih =>
    obtain ⟨position,toEnd⟩ := step
    cases first : exposedCycle n (unsigned w) position toEnd with
    | none => simp [replayExposedCycles,first] at checked
    | some middle =>
      obtain ⟨u,form,perm,move⟩ := exposedCycle_sound w first
      rw [replayExposedCycles,first,← form] at checked
      obtain ⟨v,order,laterPerm,laterMove⟩ := ih u checked
      exact ⟨v,order,laterPerm.trans perm,move.trans laterMove⟩

def lowersByExposedCycles (n : Nat) (order : List Nat) (path : List (Nat × Bool)) : Bool :=
  (replayExposedCycles n path order).any fun target =>
    orderCode n (normalOrder n target) < orderCode n order

theorem not_least_of_exposedCycles (w : BraidWord n) (path : List (Nat × Bool))
    (checked : lowersByExposedCycles n (unsigned w) path = true) : ¬ IsLeastNormal w := by
  intro least
  unfold lowersByExposedCycles at checked
  cases result : replayExposedCycles n path (unsigned w) with
  | none => simp [result] at checked
  | some target =>
    obtain ⟨u,form,perm,move⟩ := replayExposedCycles_sound path w result
    obtain ⟨v,normal,laterPerm,laterMove⟩ := normalOrder_lift u
    have bounded : ∀ i ∈ unsigned u, i < n := by
      intro i member
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
      exact c.index.isLt
    have normalV : IsNormal v := by
      unfold IsNormal
      rw [normal, normalOrder_idem n _ bounded]
    have lower := least v (move.trans laterMove.markov) (laterPerm.length_eq.trans perm.length_eq) normalV
    rw [normal,form] at lower
    have smaller : orderCode n (normalOrder n target) < orderCode n (unsigned w) := by
      simpa [result] using checked
    omega

abbrev CyclicLoweringRoutes := List (List Nat × List (Nat × Bool))

def checkCyclicLoweringRoutes (n : Nat) (routes : CyclicLoweringRoutes) : Bool :=
  routes.all fun (order, path) => lowersByExposedCycles n order path

theorem checkCyclicLoweringRoutes_append (n : Nat) (left right : CyclicLoweringRoutes) :
    checkCyclicLoweringRoutes n (left ++ right) =
      (checkCyclicLoweringRoutes n left && checkCyclicLoweringRoutes n right) := by
  simp only [checkCyclicLoweringRoutes, List.all_append]

theorem not_least_of_cyclicLoweringRoute (w : BraidWord n) {routes : CyclicLoweringRoutes}
    (checked : checkCyclicLoweringRoutes n routes = true) (listed : unsigned w ∈ routes.map Prod.fst) :
    ¬ IsLeastNormal w := by
  obtain ⟨⟨source,path⟩,member,same⟩ := List.mem_map.mp listed
  change source = unsigned w at same
  have accepted := List.all_eq_true.mp checked (source,path) member
  exact not_least_of_exposedCycles w path (same ▸ accepted)

end Jones.AdjacentProjection
