import Proofs.BraidSaddleConnectivity
import Proofs.DisjointGraphCount
import Proofs.ResolutionColumnInterval

/-!
# Circle counts at a singleton cut

The vertical resolution separates two column intervals. Each interval
contains a narrower diagram padded by vertical rows from the other interval.
-/

namespace Jones.SingletonCut

open ClosureRowEdges ComponentGraph DirectedCutComponents ResolutionColumnInterval ResolutionComponents

def seam (left right : Nat) : Fin (left + right + 1) :=
  ⟨left, by omega⟩

def lowRow {left right : Nat} : Fin left × Routing → Fin (left + right + 1) × Routing :=
  liftRow 0 (by omega)

def highRow {left right : Nat} : Fin right × Routing → Fin (left + right + 1) × Routing :=
  liftRow (left+1) (by omega)

def rows (routing : Routing) (low : Rows left) (high : Rows right) : Rows (left + right + 1) :=
  (seam left right, routing) :: (low.map lowRow ++ high.map highRow)

private theorem vertical_spec (low : Rows left) (high : Rows right) :
    ∀ row ∈ rows .vertical low high,
      Neutral 0 left row ∨ (0 ≤ row.1.val ∧ row.1.val+1 ≤ 0+left) := by
  intro row h
  simp only [rows, List.mem_cons, List.mem_append] at h
  rcases h with rfl | inLow | inHigh
  · exact .inl (.inl rfl)
  · obtain ⟨small, _, rfl⟩ := List.mem_map.mp inLow
    have := small.1.isLt
    exact .inr ⟨Nat.zero_le _, by dsimp [lowRow, liftRow]; omega⟩
  · obtain ⟨small, _, rfl⟩ := List.mem_map.mp inHigh
    exact .inl (.inr (.inr (by dsimp [highRow, liftRow]; omega)))

private theorem complement (left right c : Nat) (hc : c ≤ left + right + 1) :
    (!inColumns 0 left c) = inColumns (left+1) right c := by
  by_cases h : c ≤ left
  · have notHigh : ¬ left + 1 ≤ c := by omega
    simp [inColumns, h, notHigh]
  · have lo : left + 1 ≤ c := by omega
    have hi : c ≤ left + 1 + right := by omega
    simp [inColumns, h, lo, hi]

/-- At the vertical resolution of the cut crossing, the total circle count
is the sum of the circle counts of the two interval closures. -/
theorem count_vertical (low : Rows left) (high : Rows right) :
    componentCount (rows .vertical low high) = componentCount low + componentCount high := by
  let wide := rows .vertical low high
  have countLow : graphComponentCount (vertices 0 left (left + right + 1) wide.length)
      (edges 0 left wide) = componentCount low := by
    have eq : placed 0 (by omega : 0 + left ≤ left + right + 1) [(seam left right, .vertical)]
        (high.map highRow) low = wide := rfl
    have count := count_placed 0 (by omega : 0 + left ≤ left + right + 1)
      [(seam left right, .vertical)] (high.map highRow) low
      (by intro row hr; cases List.mem_singleton.mp hr; exact .inl rfl)
      (by
        intro row hr
        obtain ⟨small, _, rfl⟩ := List.mem_map.mp hr
        exact .inr (.inr (by dsimp [highRow, liftRow]; omega)))
    rwa [eq] at count
  have countHigh : graphComponentCount (vertices (left+1) right (left + right + 1) wide.length)
      (edges (left+1) right wide) = componentCount high := by
    have eq : placed (left+1) (by omega : left+1+right ≤ left+right+1)
        ((seam left right, .vertical) :: low.map lowRow) [] high = wide := by
      simp only [placed, List.cons_append, List.append_nil]
      rfl
    have count := count_placed (left+1) (by omega : left+1+right ≤ left+right+1)
      ((seam left right, .vertical) :: low.map lowRow) [] high
      (by
        intro row hr
        rcases List.mem_cons.mp hr with rfl | hm
        · exact .inl rfl
        · obtain ⟨small, _, rfl⟩ := List.mem_map.mp hm
          have := small.1.isLt
          exact .inr (.inl (by dsimp [lowRow, liftRow]; omega)))
      (by simp)
    rwa [eq] at count
  have partitions := graphComponentCount_partition (closedVertices (left+right+1) wide.length)
    (closedEdges wide) (fun v => inColumns 0 left v.2)
    (closedVertices_nodup _ _) (fun _ => closedEdges_endpoints)
    (fun _ he => closed_mem_columns (vertical_spec low high) he)
  have vs : (closedVertices (left+right+1) wide.length).filter (not ∘ fun v => inColumns 0 left v.2) =
      vertices (left+1) right (left+right+1) wide.length := by
    apply List.filter_congr
    intro x hx
    exact complement left right x.2 (mem_closedVertices.mp hx).2
  have es : (closedEdges wide).filter (fun e => !inColumns 0 left e.1.2) = edges (left+1) right wide := by
    apply List.filter_congr
    intro e he
    exact complement left right e.1.2 (mem_closedVertices.mp (closedEdges_endpoints he).1).2
  rw [vs, es] at partitions
  rw [← closedComponents_length]
  refine partitions.trans ?_
  rw [← countLow, countHigh]
  rfl

private theorem paths_same_side {es : List Edge} {p : Vertex → Bool}
    (invariant : ∀ e ∈ es, p e.1 = p e.2) {x y : Vertex} (path : Connected es x y) :
    p x = p y := by
  induction path with
  | refl => rfl
  | edge h => exact invariant _ h
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem separated (low : Rows left) (high : Rows right) (a b : Nat) :
    ¬ Connected (closedEdges (rows .vertical low high)) (a,left) (b,left+1) := by
  intro path
  have confined := paths_same_side (p := fun v => inColumns 0 left v.2)
    (fun _ he => closed_mem_columns (vertical_spec low high) he) path
  simp [inColumns] at confined
  omega

open SmoothingOrientation Khovanov.BraidSaddleConnectivity Khovanov.ResolutionLabelDegree

private theorem saddle_count_of_separate (word : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (present : word[r]? = some (i,p))
    (different : ¬ Connected (graph word) (source r i.val) (source r (i.val+1))) :
    componentCount ((word.set r (i,!p)).map toRouting) + 1 = componentCount (word.map toRouting) := by
  let bridge := switchBridge word present
  let changed := word.set r (i,!p)
  have oldValid : ∀ e ∈ graph word, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices := by
    intro e he
    simpa only [bridge, switchBridge, List.length_map] using closedEdges_endpoints he
  have newValid : ∀ e ∈ graph changed, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices := by
    intro e he
    simpa only [bridge, switchBridge, changed, List.length_map, List.length_set] using closedEdges_endpoints he
  have count (w : List (SmoothRow n)) :
      componentCount (w.map toRouting) = graphComponentCount (closedVertices n w.length) (graph w) := by
    rw [← closedComponents_length]
    simp only [closedComponents, graph, graphComponentCount, List.length_map]
  rcases switch_connectivity word present with ⟨old, new⟩ | ⟨old, _⟩
  · have oldCount := graphComponentCount_congr bridge.vertices (graph word) bridge.edges bridge.nodup
      oldValid bridge.valid old
    have newCount := graphComponentCount_congr bridge.vertices (graph changed) bridge.joined bridge.nodup
      newValid (fun _ => bridge.joined_valid) new
    have switchCount := graphComponentCount_append_bridge bridge.vertices bridge.edges bridge.nodup
      bridge.valid bridge.a_mem bridge.b_mem bridge.separate
    rw [count, count, List.length_set]
    change graphComponentCount bridge.vertices (graph changed) + 1 = graphComponentCount bridge.vertices (graph word)
    rw [newCount, oldCount]
    exact switchCount
  · exact (different ((old bridge.a bridge.b).mpr bridge.connected_join)).elim

private def smoothRows (p : Bool) (low : List (SmoothRow left)) (high : List (SmoothRow right)) :
    List (SmoothRow (left + right + 1)) :=
  (seam left right, p) ::
    (low.map (fun x => ((lowRow (x.1, .vertical)).1, x.2)) ++
      high.map (fun x => ((highRow (x.1, .vertical)).1, x.2)))

private theorem rows_of_smooth (p : Bool) (low : List (SmoothRow left)) (high : List (SmoothRow right)) :
    (smoothRows p low high).map toRouting =
      rows (if p then .capCup else .vertical) (low.map toRouting) (high.map toRouting) := by
  simp only [smoothRows, rows, List.map_cons, List.map_append, List.map_map]
  rfl

/-- At the cap-and-cup resolution of the cut crossing, the two selected
circles join, reducing the combined count by one. -/
theorem count_capCup (low : List (SmoothRow left)) (high : List (SmoothRow right)) :
    componentCount (rows .capCup (low.map toRouting) (high.map toRouting)) + 1 =
      componentCount (low.map toRouting) + componentCount (high.map toRouting) := by
  let word := smoothRows false low high
  have present : word[0]? = some (seam left right, false) := rfl
  have different : ¬ Connected (graph word) (source 0 left) (source 0 (left+1)) := by
    change ¬ Connected (closedEdges ((smoothRows false low high).map toRouting)) (source 0 left) (source 0 (left+1))
    rw [rows_of_smooth]
    have a : source 0 left = ((source 0 left).1, left) := Prod.ext rfl (source_column _ _)
    have b : source 0 (left+1) = ((source 0 (left+1)).1, left+1) := Prod.ext rfl (source_column _ _)
    rw (occs := .pos [1]) [a]
    rw (occs := .pos [1]) [b]
    exact separated _ _ _ _
  have smaller := saddle_count_of_separate word present different
  change componentCount ((smoothRows true low high).map toRouting) + 1 =
    componentCount ((smoothRows false low high).map toRouting) at smaller
  rw [rows_of_smooth, rows_of_smooth] at smaller
  change componentCount (rows .capCup (low.map toRouting) (high.map toRouting)) + 1 =
    componentCount (rows .vertical (low.map toRouting) (high.map toRouting)) at smaller
  exact smaller.trans (count_vertical _ _)

end Jones.SingletonCut
