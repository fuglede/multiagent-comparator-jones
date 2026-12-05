import Proofs.SmoothingBlockReduction
import Proofs.ResolutionLabelDegree

/-! Inserting a complete row of through strands does not change the closure. -/

namespace Jones.SmoothingBlockReduction

open ComponentGraph ResolutionComponents
open DirectedCutComponents (graphComponentCount graphComponentCount_congr)

/-- Straight boundary paths in all columns. -/
def identityDiagram (n : Nat) : List Edge :=
  (List.range (n+1)).map fun c => ((0,c),(1,c))

def lowerRow (v : Vertex) : Vertex := (v.1 - 1,v.2)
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

open CutPermutation (Coloring)
open Khovanov.ResolutionLabelDegree (totalWeight totalWeight_projection)

/-- A vertical smoothing gives one through edge in each grid column. -/
theorem vertical_edge (r : Nat) (i : Fin n) (c : Nat) (within : c ≤ n) :
    ((r,c),(r+1,c)) ∈ rowEdges r i .vertical := by
  by_cases lo : c = i.val
  · subst c; simp [rowEdges]
  · by_cases hi : c = i.val+1
    · subst c; simp [rowEdges]
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [lo, hi]⟩,rfl⟩

private theorem closedEdges_vertical (i : Fin n) (tail : Rows n) :
    closedEdges ((i,.vertical) :: tail) = rowEdges 0 i .vertical ++ Reduction.contextEdges tail := by
  change (rowEdges 0 i .vertical ++ openEdges 1 tail) ++ closeEdges n (tail.length + 1) = _
  simp [Reduction.contextEdges, List.append_assoc, Nat.add_comm]

theorem lowerRow_mem {m n : Nat} {x : Vertex} (hx : x ∈ closedVertices n (m+1)) :
    lowerRow x ∈ closedVertices n m := by
  have ⟨hr,hc⟩ := mem_closedVertices.mp hx
  exact mem_closedVertices.mpr ⟨by change x.1-1 ≤ m; omega,hc⟩

private theorem lowerRow_onto (n m : Nat) (x : Vertex) (hx : x ∈ closedVertices n m) :
    ∃ y ∈ closedVertices n (m+1), lowerRow y = x := by
  rcases x with ⟨r,c⟩
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hx
  exact ⟨(r+1,c),mem_closedVertices.mpr ⟨Nat.succ_le_succ hr,hc⟩,by simp [lowerRow]⟩

private theorem lowerRow_fiber (i : Fin n) (tail : Rows n) {x y : Vertex}
    (hx : x ∈ closedVertices n (tail.length+1)) (h : lowerRow x = lowerRow y) :
    Connected (closedEdges ((i,.vertical) :: tail)) x y := by
  rw [closedEdges_vertical]
  rcases x with ⟨r,c⟩
  rcases y with ⟨s,d⟩
  obtain ⟨rows,rfl⟩ := Prod.mk.inj h
  change r - 1 = s - 1 at rows
  have col := (mem_closedVertices.mp hx).2
  have which : r = s ∨ (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) := by omega
  rcases which with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .refl _
  · exact .edge (List.mem_append_left _ (vertical_edge 0 i c col))
  · exact (Connected.edge (List.mem_append_left _ (vertical_edge 0 i c col))).symm

private theorem lowerRow_edges (i : Fin n) (tail : Rows n) (e : Edge)
    (he : e ∈ closedEdges ((i,.vertical) :: tail)) : Connected (closedEdges tail) (lowerRow e.1) (lowerRow e.2) := by
  rw [closedEdges_vertical] at he
  rcases List.mem_append.mp he with first | rest
  · rw [rowEdges] at first
    rcases List.mem_append.mp first with near | outside
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at near
      rcases near with rfl | rfl <;> exact .refl _
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp outside
      exact .refl _
  · exact .edge (lower_contextEdges tail ▸ List.mem_map_of_mem (f := lowerEdge) rest)

private theorem lowerRow_lifts (i : Fin n) (tail : Rows n) (e : Edge) (he : e ∈ closedEdges tail) :
    ∃ x ∈ closedVertices n (tail.length+1), ∃ y ∈ closedVertices n (tail.length+1),
      lowerRow x = e.1 ∧ lowerRow y = e.2 ∧ Connected (closedEdges ((i,.vertical) :: tail)) x y := by
  rw [← lower_contextEdges tail] at he
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  obtain ⟨hx,hy⟩ := contextEdge_valid tail f hf
  rw [closedEdges_vertical]
  exact ⟨f.1,by simpa only [Nat.add_comm] using hx,f.2,by simpa only [Nat.add_comm] using hy,
    rfl,rfl,.edge (List.mem_append_right _ hf)⟩

/-- Removing a vertical prefix row identifies the connected components. -/
theorem lowerRow_connected_iff (i : Fin n) (tail : Rows n) {x y : Vertex}
    (hx : x ∈ closedVertices n (tail.length+1)) (hy : y ∈ closedVertices n (tail.length+1)) :
    Connected (closedEdges ((i,.vertical) :: tail)) x y ↔ Connected (closedEdges tail) (lowerRow x) (lowerRow y) :=
  ⟨fun path => path.map lowerRow _ _ (lowerRow_edges i tail),
    connected_of_projected _ _ _ _ lowerRow (fun _ => closedEdges_endpoints) (fun _ => lowerRow_mem)
      (lowerRow_onto n tail.length) (fun _ ux _ _ => lowerRow_fiber i tail ux) (lowerRow_lifts i tail) hx hy⟩

theorem lowerRow_totalWeight (i : Fin n) (tail : Rows n) (u v : Vertex → Bool)
    (color : Coloring (closedEdges tail) v)
    (agrees : ∀ x ∈ closedVertices n (tail.length+1), u x = v (lowerRow x)) :
    totalWeight (closedComponents ((i,.vertical) :: tail)) u = totalWeight (closedComponents tail) v :=
  totalWeight_projection _ _ _ _ (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    (fun _ => closedEdges_endpoints) (fun _ => closedEdges_endpoints) lowerRow (fun _ => lowerRow_mem)
    (lowerRow_onto n tail.length) (fun _ hx _ hy => lowerRow_connected_iff i tail hx hy) u v color agrees

private theorem mem_vertical_row (i : Fin n) (e : Edge) :
    e ∈ rowEdges 0 i .vertical ↔ e ∈ identityDiagram n := by
  have bound := i.isLt
  constructor
  · intro hm
    rcases List.mem_append.mp hm with localPair | other
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at localPair
      rcases localPair with rfl | rfl
      · exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩
      · exact List.mem_map.mpr ⟨i.val+1, List.mem_range.mpr (by omega), rfl⟩
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp other
      exact List.mem_map.mpr ⟨c,(List.mem_filter.mp hc).1,rfl⟩
  · intro hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    by_cases first : c = i.val
    · subst c
      exact List.mem_append_left _ List.mem_cons_self
    by_cases second : c = i.val+1
    · subst c
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨c,List.mem_filter.mpr ⟨hc,by simp [first,second]⟩,rfl⟩)

/-- Inserting a vertical smoothing at the front preserves the closure count. -/
theorem componentCount_vertical_cons (i : Fin n) (tail : Rows n) :
    componentCount ((i,.vertical) :: tail) = componentCount tail := by
  rw [← identityDiagram_count tail, ← closedComponents_length]
  change graphComponentCount (closedVertices n (tail.length + 1))
      ((rowEdges 0 i .vertical ++ openEdges 1 tail) ++ closeEdges n (tail.length + 1)) =
    graphComponentCount (closedVertices n (1+tail.length))
      (identityDiagram n ++ Reduction.contextEdges tail)
  rw [Nat.add_comm tail.length 1, List.append_assoc]
  change graphComponentCount _ (rowEdges 0 i .vertical ++ Reduction.contextEdges tail) = _
  have same (e : Edge) : e ∈ rowEdges 0 i .vertical ++ Reduction.contextEdges tail ↔
      e ∈ identityDiagram n ++ Reduction.contextEdges tail := by
    simp only [List.mem_append,mem_vertical_row]
  have valid (e : Edge) (he : e ∈ identityDiagram n ++ Reduction.contextEdges tail) :
      e.1 ∈ closedVertices n (1+tail.length) ∧ e.2 ∈ closedVertices n (1+tail.length) :=
    (List.mem_append.mp he).elim (identityEdge_valid n _ e) (contextEdge_valid tail e)
  refine graphComponentCount_congr _ _ _ (closedVertices_nodup _ _)
    (fun e he => valid e ((same e).mp he)) valid (fun _ _ => ?_)
  exact ⟨Connected.map id _ _ (fun e he => .edge ((same e).mp he)),
    Connected.map id _ _ (fun e he => .edge ((same e).mpr he))⟩

end Jones.SmoothingBlockReduction
