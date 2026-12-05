import Proofs.JonesStabilization

/-!
# Horizontal reflection of an entire braid diagram

Reversing the column order preserves the crossing signs and reflects each
smoothing graph. This identifies left stabilization with right stabilization
in the state sum.
-/

namespace Jones.HorizontalReflection

open ComponentGraph ResolutionComponents
open StabilizationSmoothing (Rows)

def reflectRow (row : Fin n × Routing) : Fin n × Routing := (row.1.rev, row.2)

/-- Reverse the order of the strands, keeping the crossing sign. -/
def reflectCrossing (c : Crossing n) : Crossing n := ⟨c.index.rev, c.sign⟩

private def reflectVertex (n : Nat) (v : Vertex) : Vertex := (v.1, n - v.2)

private theorem reflectVertex_valid (n m : Nat) (v : Vertex) (hv : v ∈ closedVertices n m) :
    reflectVertex n v ∈ closedVertices n m := by
  obtain ⟨hr, _⟩ := mem_closedVertices.mp hv
  exact mem_closedVertices.mpr ⟨hr, Nat.sub_le ..⟩

private theorem reflectVertex_twice (n m : Nat) (v : Vertex) (hv : v ∈ closedVertices n m) :
    reflectVertex n (reflectVertex n v) = v := by
  have hc := (mem_closedVertices.mp hv).2
  obtain ⟨r,c⟩ := v
  change (r, n - (n - c)) = (r,c)
  congr 1
  change c ≤ n at hc
  omega

private theorem reflect_rowEdge (r : Nat) (i : Fin n) (route : Routing) (e : Edge)
    (he : e ∈ rowEdges r i route) :
    Connected (rowEdges r i.rev route) (reflectVertex n e.1) (reflectVertex n e.2) := by
  have bound := i.isLt
  have low : n - (i.val + 1) = i.rev.val := rfl
  have high : n - i.val = i.rev.val + 1 := by rw [← low]; omega
  simp only [rowEdges, List.mem_append] at he
  rcases he with pair | other
  · cases route <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at pair <;>
      rcases pair with rfl | rfl <;> simp only [reflectVertex, high, low] <;>
      first
      | (apply Connected.edge; simp [rowEdges]; done)
      | (apply Connected.symm; apply Connected.edge; simp [rowEdges]; done)
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp other
    have hc' := List.mem_range.mp (List.mem_filter.mp hc).1
    have apart : c ≠ i.val ∧ c ≠ i.val + 1 := by simpa using (List.mem_filter.mp hc).2
    have ne : n - c ≠ i.rev.val := by rw [← low]; omega
    have ne' : n - c ≠ i.rev.val + 1 := by rw [← high]; omega
    apply Connected.edge
    change ((r,n-c),(r+1,n-c)) ∈ rowEdges r i.rev route
    simp only [rowEdges, List.mem_append]
    exact .inr (List.mem_map.mpr ⟨n - c,
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa only [Bool.and_eq_true, bne_iff_ne] using And.intro ne ne'⟩, rfl⟩)

private theorem reflect_closedEdge (rows : Rows n) (e : Edge) (he : e ∈ closedEdges rows) :
    Connected (closedEdges (rows.map reflectRow)) (reflectVertex n e.1) (reflectVertex n e.2) := by
  rcases List.mem_append.mp he with body | closure
  · obtain ⟨⟨⟨i, route⟩, r⟩, hr, hm⟩ := List.mem_flatMap.mp body
    have hr' : ((i.rev, route), r) ∈ (rows.map reflectRow).zipIdx := by
      rw [List.zipIdx_map]
      exact List.mem_map_of_mem hr
    have path := reflect_rowEdge r i route e hm
    exact path.map id _ _ (fun edge h => .edge
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hr', h⟩)))
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp closure
    have hc' := List.mem_range.mp hc
    exact .edge (List.mem_append_right _ (List.mem_map.mpr ⟨n - c,
      List.mem_range.mpr (by omega), by simp [reflectVertex]⟩))

private theorem reflectRows_twice (rows : Rows n) :
    (rows.map reflectRow).map reflectRow = rows := by
  calc
    _ = rows.map id := by
      rw [List.map_map]
      apply List.map_congr_left
      rintro ⟨i, r⟩ _
      simp [reflectRow]
    _ = rows := List.map_id _

theorem componentCount_reflect (rows : Rows n) :
    componentCount (rows.map reflectRow) = componentCount rows := by
  symm
  rw [← closedComponents_length, ← closedComponents_length]
  apply graphComponentCount_eq_of_projection _ _
    (closedEdges rows) (closedEdges (rows.map reflectRow))
    (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    (fun _ => closedEdges_endpoints) (fun _ => closedEdges_endpoints)
    (reflectVertex n) ?_ ?_ ?_ (reflect_closedEdge rows) ?_
  · intro v hv
    simpa only [List.length_map] using reflectVertex_valid _ _ v hv
  · intro v hv
    rw [List.length_map] at hv
    exact ⟨reflectVertex n v, reflectVertex_valid _ _ v hv, reflectVertex_twice _ _ v hv⟩
  · intro x hx y hy eq
    have same := congrArg (reflectVertex n) eq
    rw [reflectVertex_twice _ _ _ hx, reflectVertex_twice _ _ _ hy] at same
    subst y
    exact .refl _
  · intro e he
    have ⟨hx,hy⟩ := closedEdges_endpoints he
    rw [List.length_map] at hx hy
    refine ⟨reflectVertex n e.1, reflectVertex_valid _ _ _ hx, reflectVertex n e.2,
      reflectVertex_valid _ _ _ hy, reflectVertex_twice _ _ _ hx, reflectVertex_twice _ _ _ hy, ?_⟩
    simpa only [reflectRows_twice] using reflect_closedEdge (rows.map reflectRow) e he

private theorem bracketStates_reflect (w : BraidWord n) :
    bracketStates (w.map reflectCrossing) =
      (bracketStates w).map fun (rows, s) => (rows.map reflectRow, s) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [List.map_cons, bracketStates, ih, List.flatMap_map, List.map_flatMap, List.map_nil,
      reflectCrossing, reflectRow]

theorem jonesCoefficient_reflect (w : BraidWord n) :
    jonesCoefficient ⟨n, w.map reflectCrossing⟩ = jonesCoefficient ⟨n, w⟩ := by
  funext e
  simp only [jonesCoefficient, bracketStates_reflect, List.map_map, Function.comp_def,
    componentCount_reflect]
  rfl

/-- Adding the leftmost strand and crossing it once also preserves the
exact Jones coefficients, for either sign of the crossing. -/
theorem jonesCoefficient_left_stabilize (w : BraidWord n) (s : Sign) :
    jonesCoefficient ⟨n+1, w.map (fun c => ⟨c.index.succ, c.sign⟩) ++ [⟨0, s⟩]⟩ =
      jonesCoefficient ⟨n, w⟩ := by
  let shifted : BraidWord (n+1) := w.map (fun c => ⟨c.index.succ, c.sign⟩) ++ [⟨0, s⟩]
  have slide : shifted.map reflectCrossing =
      (w.map reflectCrossing).map Crossing.widen ++ [⟨Fin.last n, s⟩] := by
    simp [shifted, List.map_append, List.map_map, Function.comp_def, reflectCrossing, Crossing.widen, Fin.rev_succ]
  calc
    jonesCoefficient ⟨n+1, shifted⟩ = jonesCoefficient ⟨n+1, shifted.map reflectCrossing⟩ :=
      (jonesCoefficient_reflect shifted).symm
    _ = jonesCoefficient ⟨n, w.map reflectCrossing⟩ := by
      rw [slide, Jones.jonesCoefficient_stabilize]
    _ = jonesCoefficient ⟨n, w⟩ := jonesCoefficient_reflect w

end Jones.HorizontalReflection
