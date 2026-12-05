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

end Jones.Khovanov.BraidSaddleConnectivity
