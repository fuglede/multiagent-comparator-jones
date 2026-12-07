import Proofs.GraphComponentProjection
import Proofs.ResolutionComponents
import Proofs.ResolutionLabelDegree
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

private theorem wrap_fixed (n m : Nat) {v : Vertex} (h : v ∈ circularVertices n m) :
    moveRow (wrap m) v = v := by
  have hr := (mem_closedVertices.mp h).1
  by_cases zero : m = 0
  · subst m
    have vz : v.1 = 0 := by omega
    exact Prod.ext (by simp [moveRow, wrap, vz]) rfl
  · have ne : v.1 ≠ m := by omega
    simp [moveRow, wrap, ne]

private theorem circular_in_closed {n m : Nat} {v : Vertex} (h : v ∈ circularVertices n m) :
    v ∈ closedVertices n m := by
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp h
  exact mem_closedVertices.mpr ⟨by omega,hc⟩

private theorem to_wrapped (rows : Rows n) {v : Vertex} (hv : v ∈ closedVertices n rows.length) :
    Connected (closedEdges rows) v (moveRow (wrap rows.length) v) := by
  have map := wrapped_vertex _ _ _ hv
  exact wrap_fiber rows v _ hv (circular_in_closed map) (wrap_fixed _ _ map).symm

private theorem circular_edge_path {rows : Rows n} {e : Edge} (he : e ∈ circularEdges rows) :
    Connected (closedEdges rows) e.1 e.2 := by
  obtain ⟨f,hf,rfl⟩ := circular_edge_lift he
  obtain ⟨hu,hv⟩ := closedEdges_endpoints hf
  exact (to_wrapped rows hu).symm.trans ((Connected.edge hf).trans (to_wrapped rows hv))

private theorem wrap_connected_iff (rows : Rows n) {u v : Vertex}
    (hu : u ∈ closedVertices n rows.length) (hv : v ∈ closedVertices n rows.length) :
    Connected (circularEdges rows) (moveRow (wrap rows.length) u) (moveRow (wrap rows.length) v) ↔
      Connected (closedEdges rows) u v := by
  refine ⟨fun path => ?_,fun path => path.map _ _ _ (fun _ => wrapped_edge)⟩
  have lifted := path.map id _ _ (fun _ => circular_edge_path)
  exact (to_wrapped rows hu).trans (lifted.trans (to_wrapped rows hv).symm)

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

private def advance (m r : Nat) : Nat := if r + 1 = m then 0 else r + 1

private theorem advance_range (m r : Nat) (positive : 0 < m) (hr : r ≤ m - 1) : advance m r ≤ m - 1 := by
  by_cases last : r + 1 = m <;> simp [advance, last] <;> omega

private theorem advance_rotate (m r : Nat) (positive : 0 < m) (hr : r ≤ m - 1) :
    advance m (rotate m r) = r := by
  by_cases zero : r = 0
  · subst r
    simp [rotate, advance, show m - 1 + 1 = m by omega]
  · simp [rotate, advance, zero, show r - 1 + 1 = r by omega, show r ≠ m by omega]

private theorem rotate_advance (m r : Nat) (positive : 0 < m) (hr : r ≤ m - 1) :
    rotate m (advance m r) = r := by
  by_cases last : r + 1 = m <;> simp [advance, rotate, last] <;> omega

/-- Present a vertex at its closed-braid row, identifying bottom with top. -/
def wrapVertex (m : Nat) (v : Vertex) : Vertex := moveRow (wrap m) v

@[simp] theorem wrapVertex_top (m c : Nat) : wrapVertex m (0,c) = (0,c) := by
  by_cases h : 0 = m <;> simp [wrapVertex, moveRow, wrap, h]

/-- Move a vertex one cut forward around a closure with `m` rows. -/
def afterCut (m : Nat) (v : Vertex) : Vertex := moveRow (rotate m) (wrapVertex m v)

/-- Moving a cut past the first row decreases each interior row index by one. -/
theorem afterCut_inner_succ {m r : Nat} (hr : r + 1 < m) (c : Nat) :
    afterCut m (r + 1,c) = (r,c) := by
  simp [afterCut, wrapVertex, moveRow, wrap, rotate, Nat.ne_of_lt hr]

/-- Move a vertex back to the preceding cut. -/
def beforeCut (m : Nat) (v : Vertex) : Vertex := moveRow (advance m) (wrapVertex m v)

private theorem afterCut_mem_circular (m n : Nat) {v : Vertex} (hv : v ∈ closedVertices n m) :
    afterCut m v ∈ circularVertices n m := by
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  exact mem_closedVertices.mpr ⟨rotate_range _ _ (wrap_bound _ _ hr),hc⟩

private theorem beforeCut_mem_circular (m n : Nat) (positive : 0 < m) {v : Vertex} (hv : v ∈ closedVertices n m) :
    beforeCut m v ∈ circularVertices n m := by
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  exact mem_closedVertices.mpr ⟨advance_range _ _ positive (wrap_bound _ _ hr),hc⟩

theorem afterCut_mem (m n : Nat) {v : Vertex} (hv : v ∈ closedVertices n m) :
    afterCut m v ∈ closedVertices n m := circular_in_closed (afterCut_mem_circular m n hv)

theorem beforeCut_mem (m n : Nat) (positive : 0 < m) {v : Vertex} (hv : v ∈ closedVertices n m) :
    beforeCut m v ∈ closedVertices n m := circular_in_closed (beforeCut_mem_circular m n positive hv)

theorem wrapVertex_connected (rows : Rows n) {v : Vertex} (hv : v ∈ closedVertices n rows.length) :
    Connected (closedEdges rows) v (wrapVertex rows.length v) := to_wrapped rows hv

theorem before_after (m n : Nat) (positive : 0 < m) {v : Vertex} (hv : v ∈ closedVertices n m) :
    beforeCut m (afterCut m v) = wrapVertex m v := by
  unfold beforeCut
  rw [show wrapVertex m (afterCut m v) = afterCut m v from wrap_fixed _ _ (afterCut_mem_circular m n hv)]
  have hr := (mem_closedVertices.mp hv).1
  simp [afterCut, wrapVertex, moveRow, advance_rotate _ _ positive (wrap_bound _ _ hr)]

theorem after_before (m n : Nat) (positive : 0 < m) {v : Vertex} (hv : v ∈ closedVertices n m) :
    afterCut m (beforeCut m v) = wrapVertex m v := by
  unfold afterCut
  rw [show wrapVertex m (beforeCut m v) = beforeCut m v from wrap_fixed _ _ (beforeCut_mem_circular m n positive hv)]
  have hr := (mem_closedVertices.mp hv).1
  simp [beforeCut, wrapVertex, moveRow, rotate_advance _ _ positive (wrap_bound _ _ hr)]

/-- New crossing number of an old row after cycling the first crossing. -/
def cutRow (m r : Nat) : Nat := rotate m r

@[simp] theorem cutRow_zero (m : Nat) : cutRow m 0 = m - 1 := rfl

@[simp] theorem cutRow_succ (m r : Nat) : cutRow m (r + 1) = r := by simp [cutRow, rotate]

theorem afterCut_rowStart (m r c : Nat) (hr : r < m) :
    afterCut m (r,c) = wrapVertex m (cutRow m r,c) :=
  Prod.ext (rotate_wrap_start m r hr) rfl

theorem afterCut_rowEnd (m r c : Nat) (hr : r < m) :
    afterCut m (r+1,c) = wrapVertex m (cutRow m r+1,c) :=
  Prod.ext (rotate_wrap_end m r hr) rfl

private theorem rotate_path (first : Fin n × Routing) (rest : Rows n) {u v : Vertex}
    (hu : u ∈ circularVertices n (rest.length + 1)) (hv : v ∈ circularVertices n (rest.length + 1)) :
    Connected (circularEdges (rest ++ [first])) (moveRow (rotate (rest.length + 1)) u)
      (moveRow (rotate (rest.length + 1)) v) ↔ Connected (circularEdges (first :: rest)) u v := by
  let m := rest.length + 1
  have perm := rotated_edges first rest
  have inv (x : Vertex) (hx : x ∈ circularVertices n m) :
      moveRow (advance m) (moveRow (rotate m) x) = x := by
    have hr := (mem_closedVertices.mp hx).1
    simp [moveRow, advance_rotate _ _ (by simp [m]) hr]
  have lift (e : Edge) (he : e ∈ circularEdges (rest ++ [first])) :
      Connected (circularEdges (first :: rest)) (moveRow (advance m) e.1) (moveRow (advance m) e.2) := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr he)
    obtain ⟨hl,hr⟩ := circular_edges_valid hf
    change Connected _ (moveRow (advance m) (moveRow (rotate m) f.1)) (moveRow (advance m) (moveRow (rotate m) f.2))
    rw [inv _ hl, inv _ hr]
    exact .edge hf
  constructor
  · intro path
    have lifted : Connected (circularEdges (first :: rest)) (moveRow (advance m) (moveRow (rotate m) u))
        (moveRow (advance m) (moveRow (rotate m) v)) := path.map _ _ _ lift
    simpa only [inv u hu, inv v hv] using lifted
  · exact fun path => path.map _ _ _ (fun _ he => .edge (perm.mem_iff.mp (List.mem_map_of_mem he)))

/-- The vertex rotation identifies the connectivity of the two closed
smoothing graphs after identifying the duplicated closure endpoints. -/
theorem afterCut_connected_iff (first : Fin n × Routing) (rest : Rows n) {u v : Vertex}
    (hu : u ∈ closedVertices n (rest.length + 1)) (hv : v ∈ closedVertices n (rest.length + 1)) :
    Connected (closedEdges (rest ++ [first])) (afterCut (rest.length + 1) u) (afterCut (rest.length + 1) v) ↔
      Connected (closedEdges (first :: rest)) u v := by
  let m := rest.length + 1
  have lengthEq : (rest ++ [first]).length = m := by simp [m]
  have hcu := afterCut_mem_circular m n hu
  have hcv := afterCut_mem_circular m n hv
  have htu : afterCut m u ∈ closedVertices n (rest ++ [first]).length := by
    rw [lengthEq]; exact circular_in_closed hcu
  have htv : afterCut m v ∈ closedVertices n (rest ++ [first]).length := by
    rw [lengthEq]; exact circular_in_closed hcv
  have wrapTarget := wrap_connected_iff (rest ++ [first]) htu htv
  rw [lengthEq, wrap_fixed _ _ hcu, wrap_fixed _ _ hcv] at wrapTarget
  exact wrapTarget.symm.trans ((rotate_path first rest (wrapped_vertex _ _ _ hu) (wrapped_vertex _ _ _ hv)).trans
    (wrap_connected_iff (first :: rest) hu hv))

/-- Pulling a path back through the moving cut gives a path in the
original closed resolution. -/
theorem beforeCut_connected (first : Fin n × Routing) (rest : Rows n) {u v : Vertex}
    (hu : u ∈ closedVertices n (rest.length + 1)) (hv : v ∈ closedVertices n (rest.length + 1))
    (path : Connected (closedEdges (rest ++ [first])) u v) :
    Connected (closedEdges (first :: rest)) (beforeCut (rest.length + 1) u) (beforeCut (rest.length + 1) v) := by
  let m := rest.length + 1
  have positive : 0 < m := by simp [m]
  have lengthEq : (rest ++ [first]).length = m := by simp [m]
  have sourceU := beforeCut_mem m n positive hu
  have sourceV := beforeCut_mem m n positive hv
  apply (afterCut_connected_iff first rest sourceU sourceV).mp
  rw [after_before m n positive hu, after_before m n positive hv]
  have hu' : u ∈ closedVertices n (rest ++ [first]).length := by simpa only [lengthEq] using hu
  have hv' : v ∈ closedVertices n (rest ++ [first]).length := by simpa only [lengthEq] using hv
  have left := wrapVertex_connected (rest ++ [first]) hu'
  have right := wrapVertex_connected (rest ++ [first]) hv'
  rw [lengthEq] at left right
  exact left.symm.trans (path.trans right)

open Khovanov.ResolutionLabelDegree (totalWeight totalWeight_projection)
open CutPermutation (Coloring)

/-- Rotating a coloring with its cut preserves the total circle weight. -/
theorem totalWeight_afterCut (first : Fin n × Routing) (rest : Rows n) (u v : Vertex → Bool)
    (color : Coloring (closedEdges (rest ++ [first])) v)
    (agree : ∀ x ∈ closedVertices n (rest.length + 1), u x = v (afterCut (rest.length + 1) x)) :
    totalWeight (closedComponents (first :: rest)) u = totalWeight (closedComponents (rest ++ [first])) v := by
  let m := rest.length + 1
  let target := rest ++ [first]
  have lengthEq : target.length = m := by simp [target, m]
  have positive : 0 < m := by simp [m]
  have color' : Coloring (circularEdges target) v := by
    intro x y path
    exact color (path.map id _ _ (fun _ => circular_edge_path))
  have valid (e : Edge) (he : e ∈ circularEdges target) :
      e.1 ∈ circularVertices n m ∧ e.2 ∈ circularVertices n m := by
    simpa only [lengthEq] using circular_edges_valid he
  have surj (y : Vertex) (hy : y ∈ circularVertices n m) :
      ∃ x ∈ closedVertices n m, afterCut m x = y := by
    have grid := circular_in_closed hy
    exact ⟨beforeCut m y,beforeCut_mem m n positive grid,
      (after_before m n positive grid).trans (wrap_fixed _ _ hy)⟩
  have rel (x : Vertex) (hx : x ∈ closedVertices n m) (y : Vertex) (hy : y ∈ closedVertices n m) :
      Connected (closedEdges (first :: rest)) x y ↔ Connected (circularEdges target) (afterCut m x) (afterCut m y) := by
    have hxa := afterCut_mem_circular m n hx
    have hya := afterCut_mem_circular m n hy
    have hxt : afterCut m x ∈ closedVertices n target.length := by rw [lengthEq]; exact circular_in_closed hxa
    have hyt : afterCut m y ∈ closedVertices n target.length := by rw [lengthEq]; exact circular_in_closed hya
    have conn := wrap_connected_iff target hxt hyt
    rw [lengthEq, wrap_fixed _ _ hxa, wrap_fixed _ _ hya] at conn
    exact (afterCut_connected_iff first rest hx hy).symm.trans conn.symm
  have firstWeight := totalWeight_projection (closedVertices n m) (circularVertices n m)
    (closedEdges (first :: rest)) (circularEdges target) (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    (fun _ => closedEdges_endpoints) valid (afterCut m) (fun _ => afterCut_mem_circular _ _) surj rel u v color' agree
  have secondWeight := totalWeight_projection (closedVertices n target.length) (circularVertices n target.length)
    (closedEdges target) (circularEdges target) (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    (fun _ => closedEdges_endpoints) (fun _ => circular_edges_valid) (wrapVertex target.length)
    (wrapped_vertex _ _) (wrap_surjects _ _) (fun _ hx _ hy => (wrap_connected_iff target hx hy).symm)
    v v color' (fun _ hx => color (to_wrapped target hx))
  have compare : totalWeight (closedComponents target) v =
      totalWeight (Khovanov.ResolutionLabelDegree.componentsOf (circularVertices n m) (circularEdges target)) v := by
    rw [← lengthEq]
    exact secondWeight
  exact firstWeight.trans compare.symm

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
