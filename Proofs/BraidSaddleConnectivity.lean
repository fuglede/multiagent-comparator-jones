import Proofs.BraidFaceQuotient
import Proofs.ResolutionBridgeDegree

/-!
# Connectivity of a single braid saddle

Removing the outgoing edges at the two sources gives a cut graph.
One smoothing has the cut graph's connectivity. The other smoothing
adds a bridge between the two distinct cut components.
-/

namespace Jones.Khovanov.BraidSaddleConnectivity

open SmoothingOrientation ResolutionComponents ComponentGraph
open DirectedCutComponents ResolutionLabelDegree

def graph (rows : List (SmoothRow n)) : List Edge :=
  closedEdges (rows.map toRouting)

private theorem source_mem {r col n m : Nat} (hr : r < m) (hc : col ≤ n) :
    source r col ∈ closedVertices n m := by
  apply mem_closedVertices.mpr
  unfold source
  split <;> (constructor <;> dsimp <;> omega)

def switchBridge (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) : Bridge where
  vertices := closedVertices n rows.length
  edges := cutEdges (closedVertices n rows.length) (successor rows)
    (source r i.val) (source r (i.val + 1))
  a := source r i.val
  b := source r (i.val + 1)
  nodup := closedVertices_nodup _ _
  valid := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    have hv := (List.mem_filter.mp hx).1
    exact ⟨hv, mem_closedVertices.mpr (successor_in_grid rows (mem_closedVertices.mp hv))⟩
  a_mem := source_mem (List.getElem?_eq_some_iff.mp spec).1 (Nat.le_of_lt i.isLt)
  b_mem := source_mem (List.getElem?_eq_some_iff.mp spec).1 i.isLt
  separate := by
    have ha := source_mem (List.getElem?_eq_some_iff.mp spec).1 (Nat.le_of_lt i.isLt)
    have hb := source_mem (List.getElem?_eq_some_iff.mp spec).1 i.isLt
    have ne : source r i.val ≠ source r (i.val + 1) := by
      intro h
      have hh := congrArg Prod.snd h
      simp only [source_column] at hh
      omega
    exact (swap_connectivity (closedVertices n rows.length) (successor rows) _ _
      (closedVertices_nodup _ _) (successor_vertices_perm rows) ha hb ne).1

/-- The two resolutions are the cut and bridge partitions in some order. -/
theorem switch_connectivity (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) :
    let b := switchBridge rows spec
    let changed := rows.set r (i,!p)
    (((∀ x y, Connected (graph rows) x y ↔ Connected b.edges x y) ∧
        (∀ x y, Connected (graph changed) x y ↔ Connected b.joined x y)) ∨
      ((∀ x y, Connected (graph rows) x y ↔ Connected b.joined x y) ∧
        (∀ x y, Connected (graph changed) x y ↔ Connected b.edges x y))) := by
  let b := switchBridge rows spec
  let changed := rows.set r (i,!p)
  let f := successor rows
  let g := successor changed
  let restored := b.edges ++ [(b.a,f b.a),(b.b,f b.b)]
  let swapped := b.edges ++ [(b.a,f b.b),(b.b,f b.a)]
  have ne : b.a ≠ b.b := fun eq => b.separate (eq ▸ .refl _)
  have oldPerm : restored.Perm (successorEdges rows) :=
    restore_edges_perm b.vertices f f b.a b.b b.nodup b.a_mem b.b_mem ne (by intros; rfl)
  have switch (v : Vertex) (hv : v ∈ b.vertices) :
      g v = f (BraidFaceQuotient.exchangeSources b.a b.b v) :=
    BraidFaceQuotient.successor_toggle rows spec v (mem_closedVertices.mp hv)
  have hA : g b.a = f b.b := by
    rw [switch _ b.a_mem]
    simp [BraidFaceQuotient.exchangeSources]
  have hB : g b.b = f b.a := by
    rw [switch _ b.b_mem]
    simp [BraidFaceQuotient.exchangeSources, Ne.symm ne]
  have agree (v : Vertex) (hv : v ∈ b.vertices) (h1 : v ≠ b.a) (h2 : v ≠ b.b) :
      f v = g v := by
    rw [switch _ hv]
    simp [BraidFaceQuotient.exchangeSources, h1, h2]
  have newPerm : swapped.Perm (successorEdges changed) := by
    have h := restore_edges_perm b.vertices f g b.a b.b b.nodup b.a_mem b.b_mem ne agree
    rw [hA, hB] at h
    change swapped.Perm ((closedVertices n changed.length).map (fun v => (v,g v)))
    rw [show changed.length = rows.length from List.length_set]
    exact h
  have old (x y : Vertex) : Connected (graph rows) x y ↔ Connected restored x y :=
    (connected_iff_successorEdges rows x y).trans (BraidFaceQuotient.Face.connected_perm oldPerm.symm x y)
  have new (x y : Vertex) : Connected (graph changed) x y ↔ Connected swapped x y :=
    (connected_iff_successorEdges changed x y).trans (BraidFaceQuotient.Face.connected_perm newPerm.symm x y)
  obtain ⟨_,cut | cut⟩ := swap_connectivity b.vertices f b.a b.b b.nodup
    (successor_vertices_perm rows) b.a_mem b.b_mem ne
  · exact .inl ⟨fun x y => (old x y).trans (cut.1 x y), fun x y => (new x y).trans (cut.2 x y)⟩
  · exact .inr ⟨fun x y => (old x y).trans (cut.2 x y), fun x y => (new x y).trans (cut.1 x y)⟩

private theorem row_connected (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) {x y : Vertex}
    (edge : (x,y) ∈ rowEdges r i (toRouting (i,p)).2) : Connected (graph rows) x y := by
  apply Connected.edge
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨(toRouting (i,p),r), List.mk_mem_zipIdx_iff_getElem?.mpr ?_, edge⟩
  simp [List.getElem?_map, spec]

private theorem connected_rebase {edges : List Edge} {a b x y : Vertex}
    (first : Connected edges a x) (second : Connected edges b y) :
    Connected edges a b ↔ Connected edges x y :=
  ⟨fun h => first.symm.trans (h.trans second), fun h => first.trans (h.trans second.symm)⟩

/-- The two sources lie on the two diagonal arcs, in one of the two orders. -/
theorem sources_match_diagonal (rows : List (SmoothRow n))
    {r : Nat} {i : Fin n} {p : Bool} (spec : rows[r]? = some (i,p)) :
    (Connected (graph rows) (source r i.val) (r,i.val) ∧
      Connected (graph rows) (source r (i.val+1)) (r+1,i.val+1)) ∨
    (Connected (graph rows) (source r i.val) (r+1,i.val+1) ∧
      Connected (graph rows) (source r (i.val+1)) (r,i.val)) := by
  by_cases even : i.val % 2 = 0
  · have odd : (i.val+1) % 2 ≠ 0 := by omega
    simpa [source, even, odd] using Or.inl ⟨Connected.refl _, Connected.refl _⟩
  · have nextEven : (i.val+1) % 2 = 0 := by omega
    simp only [source, even, nextEven, ite_true, ite_false]
    cases p with
    | false =>
      have a : Connected (graph rows) (r,i.val) (r+1,i.val) :=
        row_connected rows spec (by simp [toRouting, rowEdges])
      have b : Connected (graph rows) (r,i.val+1) (r+1,i.val+1) :=
        row_connected rows spec (by simp [toRouting, rowEdges])
      exact .inl ⟨a.symm,b⟩
    | true =>
      have a : Connected (graph rows) (r,i.val) (r,i.val+1) :=
        row_connected rows spec (by simp [toRouting, rowEdges])
      have b : Connected (graph rows) (r+1,i.val) (r+1,i.val+1) :=
        row_connected rows spec (by simp [toRouting, rowEdges])
      exact .inr ⟨b,a.symm⟩

private theorem source_connected_iff_diagonal (rows : List (SmoothRow n))
    {r : Nat} {i : Fin n} {p : Bool} (spec : rows[r]? = some (i,p)) :
    Connected (graph rows) (source r i.val) (source r (i.val+1)) ↔
      Connected (graph rows) (r,i.val) (r+1,i.val+1) := by
  rcases sources_match_diagonal rows spec with ⟨a,b⟩ | ⟨a,b⟩
  · exact connected_rebase a b
  · exact (connected_rebase a b).trans ⟨Connected.symm, Connected.symm⟩

private theorem graph_count (rows : List (SmoothRow n)) :
    graphComponentCount (closedVertices n rows.length) (graph rows) =
      componentCount (rows.map toRouting) := by
  rw [← closedComponents_length]
  simp only [graphComponentCount, graph, closedComponents, List.length_map]

/-- A smoothing switch merges two circles exactly when the two
opposite corners of the crossing row are in distinct circles. -/
theorem switch_merges_iff_separate (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) :
    componentCount ((rows.set r (i,!p)).map toRouting) + 1 = componentCount (rows.map toRouting) ↔
      ¬ Connected (graph rows) (r,i.val) (r+1,i.val+1) := by
  let b := switchBridge rows spec
  let changed := rows.set r (i,!p)
  have countChange := graphComponentCount_append_bridge b.vertices b.edges b.nodup b.valid
    b.a_mem b.b_mem b.separate
  change graphComponentCount b.vertices b.joined + 1 = graphComponentCount b.vertices b.edges at countChange
  have validOld (e : Edge) (he : e ∈ graph rows) : e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices := by
    simpa [b, switchBridge, graph] using closedEdges_endpoints he
  have validNew (e : Edge) (he : e ∈ graph changed) : e.1 ∈ b.vertices ∧ e.2 ∈ b.vertices := by
    simpa [b, switchBridge, graph, changed] using closedEdges_endpoints he
  have oldCount : graphComponentCount b.vertices (graph rows) = componentCount (rows.map toRouting) :=
    graph_count rows
  have newCount : graphComponentCount b.vertices (graph changed) =
      componentCount (changed.map toRouting) := by
    rw [← graph_count changed]
    simp [b, switchBridge, changed]
  rw [← source_connected_iff_diagonal rows spec, ← oldCount, ← newCount]
  change _ ↔ ¬ Connected (graph rows) b.a b.b
  rcases switch_connectivity rows spec with ⟨old, new⟩ | ⟨old, new⟩
  · rw [graphComponentCount_congr b.vertices _ b.edges b.nodup validOld b.valid old,
      graphComponentCount_congr b.vertices _ b.joined b.nodup validNew (fun _ => b.joined_valid) new,
      old b.a b.b]
    exact ⟨fun _ => b.separate, fun _ => countChange⟩
  · rw [graphComponentCount_congr b.vertices _ b.joined b.nodup validOld (fun _ => b.joined_valid) old,
      graphComponentCount_congr b.vertices _ b.edges b.nodup validNew b.valid new,
      old b.a b.b]
    exact ⟨fun h => (by omega : False).elim, fun h => (h b.connected_join).elim⟩

/-- A merging switch preserves old paths and joins the two old
circles incident to the crossing. -/
theorem merging_switch_connectivity (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p))
    (separate : ¬ Connected (graph rows) (r,i.val) (r+1,i.val+1)) :
    let changed := rows.set r (i,!p)
    (∀ x y, Connected (graph rows) x y → Connected (graph changed) x y) ∧
      Connected (graph changed) (r,i.val) (r+1,i.val+1) := by
  let b := switchBridge rows spec
  let changed := rows.set r (i,!p)
  have newSpec : changed[r]? = some (i,!p) := List.getElem?_set_self (List.getElem?_eq_some_iff.mp spec).1
  rcases switch_connectivity rows spec with ⟨old, new⟩ | ⟨old, _⟩
  · refine ⟨fun x y h => (new x y).mpr (b.lift ((old x y).mp h)), ?_⟩
    exact (source_connected_iff_diagonal changed newSpec).mp ((new b.a b.b).mpr b.connected_join)
  · exact (separate ((source_connected_iff_diagonal rows spec).mp
      ((old b.a b.b).mpr b.connected_join))).elim

end Jones.Khovanov.BraidSaddleConnectivity
