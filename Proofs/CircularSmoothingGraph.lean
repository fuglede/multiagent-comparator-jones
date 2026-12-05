import Proofs.GraphComponentProjection
import Proofs.ResolutionComponents
import Init.Data.List.Nat.Range

/-!
# Moving the cut of a closed smoothing

Contracting the closure arcs identifies the top row with the bottom
row. The resulting graph has a cyclic row index. Advancing the cut
then simply permutes rows, with every local smoothing unchanged.
-/

namespace Jones.CircularSmoothingGraph

open ComponentGraph ResolutionComponents
open DirectedCutComponents (graphComponentCount)

private abbrev Rows (n : Nat) := List (Fin n × Routing)

private def moveRow (f : Nat → Nat) (v : Vertex) : Vertex := (f v.1, v.2)
private def moveEdge (f : Nat → Nat) (e : Edge) : Edge := (moveRow f e.1, moveRow f e.2)

private def wrap (m r : Nat) : Nat := if r = m then 0 else r

private def circularVertices (n m : Nat) : List Vertex := closedVertices n (m - 1)

private def circularEdges (rows : Rows n) : List Edge :=
  rows.zipIdx.flatMap fun ((i, route), row) => (rowEdges row i route).map (moveEdge (wrap rows.length))

private theorem wrap_bound (m r : Nat) (h : r ≤ m) : wrap m r ≤ m - 1 := by
  by_cases eq : r = m <;> simp [wrap, eq] <;> omega

private theorem wrapped_vertex (n m : Nat) (v : Vertex) (hv : v ∈ closedVertices n m) :
    moveRow (wrap m) v ∈ circularVertices n m := by
  have ⟨hr, hc⟩ := mem_closedVertices.mp hv
  exact mem_closedVertices.mpr ⟨wrap_bound m v.1 hr, hc⟩

private theorem wrap_surjects (n m : Nat) (v : Vertex) (hv : v ∈ circularVertices n m) :
    ∃ u ∈ closedVertices n m, moveRow (wrap m) u = v := by
  rcases v with ⟨r, c⟩
  have ⟨hr, hc⟩ := mem_closedVertices.mp hv
  refine ⟨(r, c), mem_closedVertices.mpr ⟨by omega, hc⟩, ?_⟩
  by_cases r = m <;> simp [moveRow, wrap, *] <;> omega

private theorem closure_edge (rows : Rows n) (c : Nat) (hc : c ≤ n) :
    ((rows.length, c), (0, c)) ∈ closedEdges rows := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩

private theorem wrap_fiber (rows : Rows n) (u v : Vertex)
    (hu : u ∈ closedVertices n rows.length) (hv : v ∈ closedVertices n rows.length)
    (same : moveRow (wrap rows.length) u = moveRow (wrap rows.length) v) :
    Connected (closedEdges rows) u v := by
  rcases u with ⟨r, a⟩
  rcases v with ⟨s, b⟩
  have column := congrArg Prod.snd same
  change a = b at column
  subst b
  have row := congrArg Prod.fst same
  change wrap rows.length r = wrap rows.length s at row
  have ca := (mem_closedVertices.mp hu).2
  by_cases hr : r = rows.length <;> by_cases hs : s = rows.length
  · rw [hr, hs]; exact .refl _
  · simp only [wrap, hr, hs, ↓reduceIte] at row
    rw [hr, ← row]
    exact .edge (closure_edge rows _ ca)
  · simp only [wrap, hr, hs, ↓reduceIte] at row
    rw [hs, row]
    exact (Connected.edge (closure_edge rows _ ca)).symm
  · simp only [wrap, hr, hs, ↓reduceIte] at row
    rw [row]
    exact .refl _

private theorem circular_edge_lift {rows : Rows n} {e : Edge} (he : e ∈ circularEdges rows) :
    ∃ f ∈ closedEdges rows, moveEdge (wrap rows.length) f = e := by
  obtain ⟨⟨⟨i, route⟩, r⟩, hr, hm⟩ := List.mem_flatMap.mp he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  exact ⟨f, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hr, hf⟩), rfl⟩

private theorem circular_edges_valid {rows : Rows n} {e : Edge} (he : e ∈ circularEdges rows) :
    e.1 ∈ circularVertices n rows.length ∧ e.2 ∈ circularVertices n rows.length := by
  obtain ⟨f, hf, rfl⟩ := circular_edge_lift he
  exact ⟨wrapped_vertex _ _ _ (closedEdges_endpoints hf).1,
    wrapped_vertex _ _ _ (closedEdges_endpoints hf).2⟩

private theorem wrapped_edge {rows : Rows n} {e : Edge} (he : e ∈ closedEdges rows) :
    Connected (circularEdges rows) (moveRow (wrap rows.length) e.1) (moveRow (wrap rows.length) e.2) := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨⟨⟨i, route⟩, r⟩, hr, hm⟩ := List.mem_flatMap.mp he
    exact .edge (List.mem_flatMap.mpr ⟨_, hr, List.mem_map_of_mem hm⟩)
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
    simp [moveRow, wrap]
    exact .refl _

private theorem componentCount_circular (rows : Rows n) :
    componentCount rows = graphComponentCount (circularVertices n rows.length) (circularEdges rows) := by
  rw [← closedComponents_length]
  apply graphComponentCount_eq_of_projection _ _ _ _ (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    (fun _ => closedEdges_endpoints) (fun _ => circular_edges_valid)
    (moveRow (wrap rows.length)) (wrapped_vertex _ _) (wrap_surjects _ _) (fun u hu v hv => wrap_fiber rows u v hu hv)
    (fun _ => wrapped_edge)
  intro e he
  obtain ⟨f, hf, rfl⟩ := circular_edge_lift he
  obtain ⟨hx, hy⟩ := closedEdges_endpoints hf
  exact ⟨f.1, hx, f.2, hy, rfl, rfl, .edge hf⟩

private def rotate (m r : Nat) : Nat := if r = 0 then m - 1 else r - 1

private theorem rotate_range (m r : Nat) (hr : r ≤ m - 1) : rotate m r ≤ m - 1 := by
  by_cases r = 0 <;> simp [rotate, *] <;> omega

private theorem rotate_injective (m r s : Nat) (hr : r ≤ m - 1) (hs : s ≤ m - 1)
    (eq : rotate m r = rotate m s) : r = s := by
  by_cases r = 0 <;> by_cases s = 0 <;> simp [rotate, *] at eq ⊢ <;> omega

private theorem rotate_surjects (m r : Nat) (hr : r ≤ m - 1) :
    ∃ s ≤ m - 1, rotate m s = r := by
  by_cases eq : r = m - 1
  · exact ⟨0, by omega, by simp [rotate, eq]⟩
  · exact ⟨r + 1, by omega, by simp [rotate]⟩

private theorem rotate_wrap_start (m r : Nat) (hr : r < m) :
    rotate m (wrap m r) = wrap m (rotate m r) := by
  have ne : r ≠ m := by omega
  have ne' : rotate m r ≠ m := by
    have := rotate_range m r (by omega)
    omega
  simp [wrap, ne, ne']

private theorem rotate_wrap_end (m r : Nat) (hr : r < m) :
    rotate m (wrap m (r + 1)) = wrap m (rotate m r + 1) := by
  by_cases base : r = 0
  · subst r
    have near : m - 1 + 1 = m := by omega
    by_cases edge : m = 1
    · subst m; rfl
    · simp [rotate, wrap, near, Ne.symm edge]
  · have step : r - 1 + 1 = r := by omega
    have endNe : r ≠ m := by omega
    by_cases edge : r + 1 = m <;> simp [rotate, wrap, step, base, edge, endNe] <;> omega

private theorem row_edges_map (f g : Nat → Nat) (r s : Nat) (i : Fin n) (route : Routing)
    (initial : f r = g s) (final : f (r + 1) = g (s + 1)) :
    (rowEdges r i route).map (moveEdge f) = (rowEdges s i route).map (moveEdge g) := by
  cases route <;> simp [rowEdges, moveEdge, moveRow, List.map_map, Function.comp_def, initial, final]

private theorem rotated_row (m r : Nat) (hr : r < m) (row : Fin n × Routing) :
    ((rowEdges r row.1 row.2).map (moveEdge (wrap m))).map (moveEdge (rotate m)) =
      (rowEdges (rotate m r) row.1 row.2).map (moveEdge (wrap m)) := by
  rw [List.map_map]
  exact row_edges_map (rotate m ∘ wrap m) (wrap m) r (rotate m r) row.1 row.2
    (rotate_wrap_start m r hr) (rotate_wrap_end m r hr)

private theorem rotated_edges (first : Fin n × Routing) (rest : Rows n) :
    ((circularEdges (first :: rest)).map (moveEdge (rotate (rest.length + 1)))).Perm
      (circularEdges (rest ++ [first])) := by
  let m := rest.length + 1
  have head : rotate m 0 = rest.length := by simp [rotate, m]
  have tail : ((rest.zipIdx 1).flatMap fun (row, r) =>
      ((rowEdges r row.1 row.2).map (moveEdge (wrap m))).map (moveEdge (rotate m))) =
      (rest.zipIdx.flatMap fun (row, r) => (rowEdges r row.1 row.2).map (moveEdge (wrap m))) := by
    rw [show rest.zipIdx 1 = (rest.zipIdx).map (fun (row, r) => (row, r + 1)) from List.zipIdx_succ,
      List.flatMap_map]
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    rintro ⟨row,r⟩ hr
    have lt := (List.mem_zipIdx' hr).1
    change ((rowEdges (r + 1) row.1 row.2).map (moveEdge (wrap m))).map (moveEdge (rotate m)) =
      (rowEdges r row.1 row.2).map (moveEdge (wrap m))
    rw [rotated_row m (r + 1) (by dsimp [m]; omega)]
    simp [rotate]
  simp only [circularEdges, List.length_cons, List.length_append]
  change (((first :: rest).zipIdx).flatMap fun (row, r) =>
      (rowEdges r row.1 row.2).map (moveEdge (wrap m))).map (moveEdge (rotate m)) |>.Perm
      (((rest ++ [first]).zipIdx).flatMap fun (row, r) => (rowEdges r row.1 row.2).map (moveEdge (wrap m)))
  rw [List.map_flatMap, List.zipIdx_cons, List.flatMap_cons, rotated_row m 0 (by dsimp [m]; omega), head, tail,
    List.zipIdx_append, Nat.zero_add, List.flatMap_append]
  simpa only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    (List.perm_append_comm (l₁ := _) (l₂ := _))

/-- Moving a smoothing row from the top to the bottom preserves the
number of circles in the closure. -/
theorem componentCount_cons_append (first : Fin n × Routing) (rest : Rows n) :
    componentCount (first :: rest) = componentCount (rest ++ [first]) := by
  let m := rest.length + 1
  rw [componentCount_circular, componentCount_circular]
  have length₁ : (first :: rest).length = m := rfl
  have length₂ : (rest ++ [first]).length = m := by simp [m]
  rw [length₁, length₂]
  have perm := rotated_edges first rest
  apply graphComponentCount_eq_of_projection _ _ _ _ (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    ?_ ?_ (moveRow (rotate m)) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simpa only [length₁, circularVertices] using circular_edges_valid he
  · intro e he
    simpa only [length₂, circularVertices] using circular_edges_valid he
  · intro v hv
    have ⟨r, c⟩ := mem_closedVertices.mp hv
    exact mem_closedVertices.mpr ⟨rotate_range _ _ r, c⟩
  · rintro ⟨r,c⟩ hv
    have ⟨hr,hc⟩ := mem_closedVertices.mp hv
    obtain ⟨s,hs,eq⟩ := rotate_surjects m r hr
    exact ⟨(s,c), mem_closedVertices.mpr ⟨hs,hc⟩, by simp [moveRow, eq]⟩
  · rintro ⟨r,c⟩ hx ⟨s,d⟩ hy eq
    have hr := (mem_closedVertices.mp hx).1
    have hs := (mem_closedVertices.mp hy).1
    change r ≤ m - 1 at hr
    change s ≤ m - 1 at hs
    change (rotate m r, c) = (rotate m s, d) at eq
    obtain ⟨rows, cols⟩ := Prod.mk.inj eq
    rw [rotate_injective _ _ _ hr hs rows, cols]
    exact .refl _
  · intro e he
    exact .edge (perm.mem_iff.mp (List.mem_map_of_mem he))
  · intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr he)
    have ⟨hx,hy⟩ := circular_edges_valid hf
    exact ⟨f.1, by simpa only [length₁, circularVertices] using hx, f.2, by simpa only [length₁, circularVertices] using hy, rfl, rfl, .edge hf⟩

end Jones.CircularSmoothingGraph
