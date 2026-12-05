import Proofs.SmoothingBlockReduction

/-! Inserting a complete row of through strands does not change the closure. -/

namespace Jones.SmoothingBlockReduction

open ComponentGraph ResolutionComponents
open DirectedCutComponents (graphComponentCount)

/-- Straight boundary paths in all columns. -/
def identityDiagram (n : Nat) : List Edge :=
  (List.range (n+1)).map fun c => ((0,c),(1,c))

private def lowerRow (v : Vertex) : Vertex := (v.1 - 1,v.2)
private def lowerEdge (e : Edge) : Edge := (lowerRow e.1,lowerRow e.2)

private theorem lower_rowEdges (r : Nat) (i : Fin n) (route : Routing) :
    (rowEdges (r+1) i route).map lowerEdge = rowEdges r i route := by
  cases route <;> simp [rowEdges, lowerEdge, lowerRow, List.map_map]

private theorem lower_openEdges (r : Nat) (rows : Rows n) :
    (openEdges (r+1) rows).map lowerEdge = openEdges r rows := by
  induction rows generalizing r with
  | nil => rfl
  | cons row rows ih =>
    change ((rowEdges (r+1) row.1 row.2 ++ openEdges (r+1+1) rows).map lowerEdge) =
      rowEdges r row.1 row.2 ++ openEdges (r+1) rows
    rw [List.map_append, lower_rowEdges, ih]

private theorem lower_contextEdges (tail : Rows n) :
    (Reduction.contextEdges tail).map lowerEdge = closedEdges tail := by
  change (openEdges (0+1) tail ++ closeEdges n (1+tail.length)).map lowerEdge =
    openEdges 0 tail ++ closeEdges n tail.length
  rw [List.map_append, lower_openEdges]
  simp [closeEdges, lowerEdge, lowerRow, List.map_map, Nat.add_comm]

private theorem identityEdge_valid (n r : Nat) (e : Edge) (he : e ∈ identityDiagram n) :
    e.1 ∈ closedVertices n (1+r) ∧ e.2 ∈ closedVertices n (1+r) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
  have hc' := Nat.le_of_lt_succ (List.mem_range.mp hc)
  exact ⟨mem_closedVertices.mpr ⟨by simp,hc'⟩,mem_closedVertices.mpr ⟨by simp,hc'⟩⟩

theorem contextEdge_valid (tail : Rows n) (e : Edge) (he : e ∈ Reduction.contextEdges tail) :
    e.1 ∈ closedVertices n (1+tail.length) ∧ e.2 ∈ closedVertices n (1+tail.length) := by
  rcases List.mem_append.mp he with body | closure
  · obtain ⟨⟨⟨i,route⟩,r⟩,hr,hm⟩ := List.mem_flatMap.mp body
    have lt := List.snd_lt_add_of_mem_zipIdx hr
    obtain ⟨hx,hy⟩ := rowEdge_bounds r i route e hm
    exact ⟨mem_closedVertices.mpr ⟨by omega,hx.2.2⟩,mem_closedVertices.mpr ⟨by omega,hy.2.2⟩⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp closure
    have hc' := Nat.le_of_lt_succ (List.mem_range.mp hc)
    exact ⟨mem_closedVertices.mpr ⟨by simp,hc'⟩,mem_closedVertices.mpr ⟨by simp,hc'⟩⟩

/-- A straight boundary diagram has the same closure count as the suffix alone. -/
theorem identityDiagram_count (tail : Rows n) : diagramCount (identityDiagram n) tail = componentCount tail := by
  rw [← closedComponents_length]
  change graphComponentCount (closedVertices n (1+tail.length))
      (identityDiagram n ++ Reduction.contextEdges tail) =
    graphComponentCount (closedVertices n tail.length) (closedEdges tail)
  apply graphComponentCount_eq_of_projection _ _ _ _ (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    ?_ (fun _ => closedEdges_endpoints) lowerRow ?_ ?_ ?_ ?_ ?_
  · intro e he
    exact (List.mem_append.mp he).elim (identityEdge_valid _ _ e) (contextEdge_valid tail e)
  · rintro ⟨r,c⟩ hv
    obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
    exact mem_closedVertices.mpr ⟨by dsimp [lowerRow] at *; omega,hc⟩
  · rintro ⟨r,c⟩ hv
    obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
    refine ⟨(r+1,c),mem_closedVertices.mpr ⟨by dsimp at *; omega,hc⟩,by simp [lowerRow]⟩
  · rintro ⟨r,c⟩ hx ⟨s,d⟩ hy eq
    change (r-1,c) = (s-1,d) at eq
    obtain ⟨row,rfl⟩ := Prod.mk.inj eq
    have cases : r = s ∨ (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) := by omega
    rcases cases with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .refl _
    · have h := (mem_closedVertices.mp hx).2
      exact .edge (List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_range.mpr (by dsimp at h; omega),rfl⟩))
    · have h := (mem_closedVertices.mp hx).2
      exact (Connected.edge (List.mem_append_left _
        (List.mem_map.mpr ⟨c,List.mem_range.mpr (by dsimp at h; omega),rfl⟩))).symm
  · intro e he
    rcases List.mem_append.mp he with straight | suffix
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp straight
      exact .refl _
    · have mem := List.mem_map_of_mem (f := lowerEdge) suffix
      rw [lower_contextEdges] at mem
      exact .edge mem
  · intro e he
    rw [← lower_contextEdges tail] at he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    obtain ⟨hx,hy⟩ := contextEdge_valid tail f hf
    exact ⟨f.1,hx,f.2,hy,rfl,rfl,.edge (List.mem_append_right _ hf)⟩

end Jones.SmoothingBlockReduction
