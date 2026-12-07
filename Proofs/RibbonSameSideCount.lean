import Proofs.RibbonSmoothingReturns

/-!
# Counts for saddle bands on one side of a smoothing

The augmented ribbon graph projects to the old smoothing plus one
diagonal edge for each selected saddle. Its Euler equality determines
the exact switched circle count when the selected bands have one tag.
-/

namespace Jones.RibbonGraph.SmoothingEmbedding

open ComponentGraph DirectedCutComponents ResolutionComponents
open SaddleTile (augmentedBands tagRows tagRows_at tagRows_length switchTag face_count_two_smoothings)
open Cylinder (darts rotation)

def saddleDiagonal (rows : Rows n) (r : Fin rows.length) : Edge :=
  (diagonalCorner rows r false,diagonalCorner rows r true)

def augmentedEdges (rows : Rows n) (selected : List (Fin rows.length)) : List Edge :=
  closedEdges (routed rows) ++ selected.map (saddleDiagonal rows)

def augmentedGraph (rows : Rows n) (selected : List (Fin rows.length)) : List Edge :=
  (rotation n (3*rows.length)).graphEdges (augmentedBands rows selected)

theorem diagonal_valid (rows : Rows n) (r : Fin rows.length) (side : Bool) :
    diagonalCorner rows r side ∈ closedVertices n rows.length := by
  have row := r.isLt
  have col := rows[r.val].1.isLt
  cases side <;> simp only [diagonalCorner,Bool.false_eq_true,ite_false,ite_true,mem_closedVertices] <;> omega

private theorem augmented_edges_valid {rows : Rows n} {selected : List (Fin rows.length)} {e : Edge}
    (mem : e ∈ augmentedEdges rows selected) : e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length := by
  rcases List.mem_append.mp mem with old | new
  · simpa only [List.length_map] using closedEdges_endpoints old
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp new
    exact ⟨diagonal_valid rows r false,diagonal_valid rows r true⟩

private theorem augmented_graph_valid {rows : Rows n} {selected : List (Fin rows.length)} (nd : selected.Nodup)
    {e : Edge} (mem : e ∈ augmentedGraph rows selected) :
    e.1 ∈ darts n (3*rows.length) ∧ e.2 ∈ darts n (3*rows.length) := by
  rcases List.mem_append.mp mem with turn | band
  · exact smoothing_edge_valid (List.mem_append_left _ turn)
  · exact (embedded_matching nd).1.ends e band

private theorem embed_old_path {rows : Rows n} {selected : List (Fin rows.length)} {a b : Vertex}
    (h : Connected (smoothingGraph rows) a b) : Connected (augmentedGraph rows selected) a b := by
  apply h.map id _ _
  intro e mem
  apply Connected.edge
  rcases List.mem_append.mp mem with turn | band
  · exact List.mem_append_left _ turn
  · exact List.mem_append_right _ (List.mem_append_right _ band)

private theorem add_old_path {rows : Rows n} {selected : List (Fin rows.length)} {a b : Vertex}
    (h : Connected (closedEdges (routed rows)) a b) : Connected (augmentedEdges rows selected) a b :=
  h.map id _ _ (fun _ mem => .edge (List.mem_append_left _ mem))

private theorem project_added_edge {rows : Rows n} {selected : List (Fin rows.length)} {e : Edge}
    (mem : e ∈ augmentedGraph rows selected) :
    Connected (augmentedEdges rows selected) (project e.1) (project e.2) := by
  rcases List.mem_append.mp mem with turn | band
  · exact add_old_path (project_edge (List.mem_append_left _ turn))
  · rcases List.mem_append.mp band with new | old
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
      have left := add_old_path (selected := selected) (projected_end_connected rows r false)
      have right := add_old_path (selected := selected) (projected_end_connected rows r true)
      have step : Connected (augmentedEdges rows selected) (diagonalCorner rows r false) (diagonalCorner rows r true) :=
        .edge (List.mem_append_right _ (List.mem_map_of_mem (f := saddleDiagonal rows) hr))
      exact left.trans (step.trans right.symm)
    · exact add_old_path (project_edge (List.mem_append_right _ old))

private theorem lift_added_edge {rows : Rows n} {selected : List (Fin rows.length)} {e : Edge}
    (mem : e ∈ augmentedEdges rows selected) : Connected (augmentedGraph rows selected) (lift e.1) (lift e.2) := by
  rcases List.mem_append.mp mem with old | new
  · exact embed_old_path (lift_connected (.edge old))
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
    have access (side : Bool) :
        Connected (augmentedGraph rows selected) (saddleEnd rows r side) (lift (diagonalCorner rows r side)) :=
      embed_old_path ((dart_to_lift (saddleEnd_valid rows r side)).trans
        (lift_connected (projected_end_connected rows r side)))
    have band : Connected (augmentedGraph rows selected) (saddleEnd rows r false) (saddleEnd rows r true) :=
      .edge (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (f := saddleBand rows) hr)))
    exact (access false).symm.trans (band.trans (access true))

/-- The selected saddle bands join the components of the original
smoothing exactly as their diagonal edges do. -/
theorem augmented_component_count (rows : Rows n) {selected : List (Fin rows.length)} (nd : selected.Nodup) :
    (rotation n (3*rows.length)).componentCount (augmentedBands rows selected) =
      graphComponentCount (closedVertices n rows.length) (augmentedEdges rows selected) := by
  change graphComponentCount _ (augmentedGraph rows selected) = _
  apply graphComponentCount_eq_of_projection _ _ _ _ (rotation n (3*rows.length)).nodup
    (closedVertices_nodup _ _) (fun _ => augmented_graph_valid nd) (fun _ => augmented_edges_valid) project
  · exact fun _ => projection_valid
  · intro p hp
    exact ⟨lift p,lift_valid hp,project_lift p⟩
  · intro a ha b hb eq
    have left := dart_to_lift ha
    have right := dart_to_lift hb
    rw [eq] at left
    exact embed_old_path (left.trans right.symm)
  · exact fun _ => project_added_edge
  · intro e he
    obtain ⟨left,right⟩ := augmented_edges_valid he
    exact ⟨lift e.1,lift_valid left,lift e.2,lift_valid right,project_lift _,project_lift _,lift_added_edge he⟩

def flippedRows (rows : Rows n) (selected : List (Fin rows.length)) : Rows n :=
  List.ofFn fun r => (rows[r.val].1,rows[r.val].2 != selected.contains r)

@[simp] theorem flippedRows_length (rows : Rows n) (selected : List (Fin rows.length)) :
    (flippedRows rows selected).length = rows.length := List.length_ofFn

theorem flippedRows_at (rows : Rows n) (selected : List (Fin rows.length)) (r : Fin rows.length) :
    (flippedRows rows selected)[r.val]? = some (rows[r.val].1,rows[r.val].2 != selected.contains r) := by
  rw [List.getElem?_eq_getElem (by simp [r.isLt])]
  simp [flippedRows]

def saddleTag (rows : Rows n) (r : Fin rows.length) : Bool :=
  switchTag rows[r.val].1.val rows[r.val].2

private theorem tagRows_unchanged (rows : Rows n) (selected : List (Fin rows.length)) (tag : Bool)
    (none : ∀ r ∈ selected, saddleTag rows r ≠ tag) : tagRows rows selected tag = rows := by
  apply List.ext_getElem?
  intro i
  by_cases row : i < rows.length
  · let r : Fin rows.length := ⟨i,row⟩
    change (tagRows rows selected tag)[r.val]? = rows[r.val]?
    rw [tagRows_at,List.getElem?_eq_getElem row]
    have off : (selected.contains r && (saddleTag rows r == tag)) = false := by
      apply Bool.eq_false_iff.mpr
      intro occurs
      have h := Bool.and_eq_true_iff.mp occurs
      exact none r (List.contains_iff_mem.mp h.1) (beq_iff_eq.mp h.2)
    change some (rows[r.val].1,rows[r.val].2 != (selected.contains r && (saddleTag rows r == tag))) =
      some rows[r.val]
    rw [off]
    cases rows[r.val] with
    | mk i cap => cases cap <;> rfl
  · have beyond := Nat.le_of_not_gt row
    rw [List.getElem?_eq_none (by simpa only [tagRows_length] using beyond),List.getElem?_eq_none beyond]

private theorem tagRows_all (rows : Rows n) (selected : List (Fin rows.length)) (tag : Bool)
    (same : ∀ r ∈ selected, saddleTag rows r = tag) : tagRows rows selected tag = flippedRows rows selected := by
  apply List.ext_getElem?
  intro i
  by_cases row : i < rows.length
  · let r : Fin rows.length := ⟨i,row⟩
    change (tagRows rows selected tag)[r.val]? = (flippedRows rows selected)[r.val]?
    rw [tagRows_at,flippedRows_at]
    have effect : (selected.contains r && (saddleTag rows r == tag)) = selected.contains r := by
      cases h : selected.contains r
      · simp
      · simp [same r (List.contains_iff_mem.mp h)]
    simpa only [saddleTag] using congrArg (fun flag => some (rows[r.val].1,rows[r.val].2 != flag)) effect
  · have beyond := Nat.le_of_not_gt row
    rw [List.getElem?_eq_none (by simpa only [tagRows_length] using beyond),
      List.getElem?_eq_none (by simpa only [flippedRows_length] using beyond)]

/-- An empty selection has two identical boundary copies of the old
smoothing. Euler equality consequently makes the base band count equal
to the number of grid vertices. -/
private theorem smoothing_band_count (rows : Rows n) :
    (smoothingBands rows).length = (rotation n (3*rows.length)).vertexCount := by
  have empty := face_count_two_smoothings rows (selected := []) List.Pairwise.nil
  rw [tagRows_unchanged rows [] true (by simp), tagRows_unchanged rows [] false (by simp)] at empty
  have ec : (rotation n (3*rows.length)).faceCount (smoothingBands rows) = _ := empty
  have zero := (embedded_matching (rows := rows) (selected := []) List.Pairwise.nil).2
  change (rotation n (3*rows.length)).deficit (smoothingBands rows) = 0 at zero
  unfold Rotation.deficit at zero
  rw [smoothing_count, ec] at zero
  omega

/-- The same-tag switch count needs neither adequacy nor parallelism.
The old smoothing graph with the selected saddle diagonals gives the
component count that occurs in the Euler formula. -/
theorem same_side_switch_count (rows : Rows n) {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (tag : Bool) (same : ∀ r ∈ selected, saddleTag rows r = tag) :
    componentCount (routed (flippedRows rows selected)) + componentCount (routed rows) =
      2 * graphComponentCount (closedVertices n rows.length) (augmentedEdges rows selected) + selected.length := by
  have length : (augmentedBands rows selected).length = selected.length + (smoothingBands rows).length := by
    simp [augmentedBands]
  have zero : (rotation n (3*rows.length)).deficit (augmentedBands rows selected) = 0 := (embedded_matching nd).2
  unfold Rotation.deficit at zero
  rw [length, augmented_component_count rows nd, smoothing_band_count rows] at zero
  have faces := face_count_two_smoothings rows nd
  have untouched (r : Fin rows.length) (hr : r ∈ selected) : saddleTag rows r ≠ !tag := by
    rw [same r hr]
    cases tag <;> decide
  cases tag
  · rw [tagRows_unchanged rows selected true (fun r hr => untouched r hr),
      tagRows_all rows selected false same] at faces
    omega
  · rw [tagRows_all rows selected true same, tagRows_unchanged rows selected false (fun r hr => untouched r hr)] at faces
    omega

/-- If every selected band is a loop in the state graph, the graph
component count stays fixed. All same-tag loop switches therefore split. -/
theorem same_side_loop_switch_count (rows : Rows n) {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (tag : Bool) (same : ∀ r ∈ selected, saddleTag rows r = tag)
    (loops : ∀ r ∈ selected, Connected (closedEdges (routed rows))
      (diagonalCorner rows r false) (diagonalCorner rows r true)) :
    componentCount (routed (flippedRows rows selected)) = componentCount (routed rows) + selected.length := by
  have old : graphComponentCount (closedVertices n rows.length) (closedEdges (routed rows)) =
      componentCount (routed rows) := by
    rw [← closedComponents_length, closedComponents, List.length_map]
    rfl
  have unchanged : graphComponentCount (closedVertices n rows.length) (augmentedEdges rows selected) =
      graphComponentCount (closedVertices n rows.length) (closedEdges (routed rows)) := by
    apply graphComponentCount_congr _ _ _ (closedVertices_nodup _ _)
      (fun _ => augmented_edges_valid) (fun _ h => by simpa only [List.length_map] using closedEdges_endpoints h)
    intro x y
    refine ⟨?_, add_old_path⟩
    intro path
    apply path.map id _ _
    intro e mem
    rcases List.mem_append.mp mem with old | new
    · exact .edge old
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp new
      exact loops r hr
  have count := same_side_switch_count rows nd tag same
  rw [unchanged,old] at count
  omega

private theorem count_append_one_le (vs : List Vertex) (edges : List Edge) (e : Edge)
    (nd : vs.Nodup) (valid : ∀ f ∈ edges, f.1 ∈ vs ∧ f.2 ∈ vs)
    (left : e.1 ∈ vs) (right : e.2 ∈ vs) :
    graphComponentCount vs (edges ++ [e]) ≤ graphComponentCount vs edges := by
  by_cases path : Connected edges e.1 e.2
  · have eq := graphComponentCount_congr vs (edges ++ [e]) edges nd (fun f mem => by
        rcases List.mem_append.mp mem with old | new
        · exact valid f old
        · have same := List.mem_singleton.mp new
          exact same.symm ▸ ⟨left,right⟩) valid (fun x y => by
        refine ⟨Connected.map id _ _ ?_,Connected.map id _ _ (fun _ hm => .edge (List.mem_append_left _ hm))⟩
        intro f mem
        rcases List.mem_append.mp mem with old | new
        · exact .edge old
        · have same := List.mem_singleton.mp new
          exact same.symm ▸ path)
    omega
  · have count := graphComponentCount_append_bridge vs edges nd valid left right path
    change graphComponentCount vs (edges ++ [e]) + 1 = graphComponentCount vs edges at count
    omega

private theorem count_append_le (vs : List Vertex) (edges more : List Edge)
    (nd : vs.Nodup) (valid : ∀ f ∈ edges ++ more, f.1 ∈ vs ∧ f.2 ∈ vs) :
    graphComponentCount vs (edges ++ more) ≤ graphComponentCount vs edges := by
  induction more generalizing edges with
  | nil => simp
  | cons e more ih =>
    obtain ⟨left,right⟩ := valid e (List.mem_append_right _ List.mem_cons_self)
    have one := count_append_one_le vs edges e nd (fun f hf => valid f (List.mem_append_left _ hf)) left right
    have assoc : (edges ++ [e]) ++ more = edges ++ e :: more := by simp [List.append_assoc]
    have rest := ih (edges ++ [e]) (by rwa [assoc])
    rw [assoc] at rest
    exact Nat.le_trans rest one

/-- Among selections on one side, maximal circle growth occurs
exactly when every chosen crossing is a loop in the original smoothing. -/
theorem same_side_switch_max_iff_loops (rows : Rows n) {selected : List (Fin rows.length)} (nd : selected.Nodup)
    (tag : Bool) (same : ∀ r ∈ selected, saddleTag rows r = tag) :
    componentCount (routed (flippedRows rows selected)) = componentCount (routed rows) + selected.length ↔
      ∀ r ∈ selected, Connected (closedEdges (routed rows))
        (diagonalCorner rows r false) (diagonalCorner rows r true) := by
  refine ⟨?_,same_side_loop_switch_count rows nd tag same⟩
  intro full r hr
  by_cases path : Connected (closedEdges (routed rows)) (diagonalCorner rows r false) (diagonalCorner rows r true)
  · exact path
  · exfalso
    let vs := closedVertices n rows.length
    let es := closedEdges (routed rows)
    let extra := selected.map (saddleDiagonal rows)
    let e := saddleDiagonal rows r
    have mem : e ∈ extra := List.mem_map_of_mem hr
    have ord : extra.Perm (e :: extra.erase e) := List.perm_cons_erase mem
    let more := extra.erase e
    have perm : (es ++ extra).Perm ((es ++ [e]) ++ more) := by
      exact (ord.append_left es).trans (by simp [more,List.append_assoc])
    have oldValid (f : Edge) (hf : f ∈ es) : f.1 ∈ vs ∧ f.2 ∈ vs := by
      simpa only [vs,List.length_map] using closedEdges_endpoints hf
    have valid (f : Edge) (hf : f ∈ es ++ extra) : f.1 ∈ vs ∧ f.2 ∈ vs :=
      augmented_edges_valid hf
    have lower := graphComponentCount_append_bridge vs es (closedVertices_nodup _ _) oldValid
      (diagonal_valid rows r false) (diagonal_valid rows r true) path
    change graphComponentCount vs (es ++ [e]) + 1 = graphComponentCount vs es at lower
    have graphOld : graphComponentCount vs es = componentCount (routed rows) := by
      rw [← closedComponents_length,closedComponents,List.length_map]
      rfl
    have allCount := count_append_le vs (es ++ [e]) more (closedVertices_nodup _ _)
      (fun f hf => valid f (perm.mem_iff.mpr hf))
    have equality := graphComponentCount_perm vs (closedVertices_nodup _ _) valid perm
    have ribbon := same_side_switch_count rows nd tag same
    change componentCount (routed (flippedRows rows selected)) + componentCount (routed rows) =
      2 * graphComponentCount vs (es ++ extra) + selected.length at ribbon
    omega

end Jones.RibbonGraph.SmoothingEmbedding
