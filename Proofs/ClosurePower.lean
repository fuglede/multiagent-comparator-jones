import Proofs.ClosurePermutation

/-! Passing to a positive power cannot join cycles of a strand permutation. -/

namespace Jones.ClosurePermutation

open ComponentGraph

private theorem sameCycle_step (indices : List (Fin n)) (x : Nat) (hx : x < n+1) :
    SameCycle indices x (follow indices x) := by
  apply Connected.edge
  change ((0,x),(0,follow indices x)) ∈
    (List.range (n+1)).map (fun c => ((0,c),(0,follow indices c)))
  exact List.mem_map_of_mem (List.mem_range.mpr hx)

private theorem follow_append (u v : List (Fin n)) (x : Nat) :
    follow (u++v) x = follow v (follow u x) := List.foldl_append ..

private theorem sameCycle_power_step (indices : List (Fin n)) (m x : Nat) (hx : x < n+1) :
    SameCycle indices x (follow ((List.replicate m indices).flatten) x) := by
  induction m generalizing x with
  | zero => exact .refl _
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, follow_append]
    exact (sameCycle_step indices x hx).trans (ih _ (follow_valid indices x hx))

/-- The power of a permutation preserves each of the original cycles. -/
theorem sameCycle_of_power (indices : List (Fin n)) (m x y : Nat)
    (h : SameCycle ((List.replicate m indices).flatten) x y) : SameCycle indices x y := by
  unfold SameCycle at h ⊢
  refine h.map id _ _ ?_
  intro edge member
  change edge ∈ (List.range (n+1)).map (fun c => ((0,c),
    (0,follow ((List.replicate m indices).flatten) c))) at member
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
  exact sameCycle_power_step indices m c (List.mem_range.mp hc)

private theorem indices_power (w : BraidWord n) (m : Nat) :
    ((List.replicate m w).flatten).map Crossing.index =
      (List.replicate m (w.map Crossing.index)).flatten := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.flatten_cons, List.map_append, ih]

/-- If a power closes to a knot then the base word also closes to a knot. -/
theorem isKnot_of_power (w : BraidWord n) (m : Nat)
    (knot : IsKnot ⟨n,(List.replicate m w).flatten⟩) : IsKnot ⟨n,w⟩ := by
  rw [isKnot_iff_singleCycle] at knot ⊢
  intro x y
  apply sameCycle_of_power (w.map Crossing.index) m
  rw [← indices_power w m]
  exact knot x y

end Jones.ClosurePermutation
