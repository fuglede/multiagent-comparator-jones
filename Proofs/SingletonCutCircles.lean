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

private def joinedAtCut (low : Rows left) (high : Rows right) : List Edge :=
  closedEdges (rows .vertical low high) ++ [((0,left),(0,left+1))]

private theorem crossed_edge_in_joined (low : Rows left) (high : Rows right) (e : Edge)
    (he : e ∈ closedEdges (rows .crossed low high)) :
    Connected (joinedAtCut low high) e.1 e.2 := by
  have old {e : Edge} (he : e ∈ closedEdges (rows .vertical low high)) :
      Connected (joinedAtCut low high) e.1 e.2 := .edge (List.mem_append_left _ he)
  rcases (closed_edge_cases _).mp he with ⟨r, hr, hRow⟩ | ⟨c, hc, rfl⟩
  · cases r with
    | zero =>
      change e ∈ rowEdges 0 (seam left right) .crossed at hRow
      have vertical (c : Nat) (h : through 0 c ∈ rowEdges 0 (seam left right) .vertical) :
          Connected (joinedAtCut low high) (0,c) (1,c) :=
        old (has_row_edge _ (r := 0) (by simp [rows]) h)
      have join : Connected (joinedAtCut low high) (0,left) (0,left+1) :=
        .edge (List.mem_append_right _ List.mem_cons_self)
      rcases (row_mem_iff _ _ _).mp hRow with pair | ⟨c, hc, n₁, n₂, rfl⟩
      · simp only [localPair, seam, List.mem_cons, List.not_mem_nil, or_false] at pair
        rcases pair with rfl | rfl
        · exact join.trans (vertical (left+1) ((row_mem_iff _ _ _).mpr (.inl (by simp [localPair, seam]))))
        · exact join.symm.trans (vertical left ((row_mem_iff _ _ _).mpr (.inl (by simp [localPair, seam]))))
      · exact vertical c ((row_mem_iff _ _ _).mpr (.inr ⟨c,hc,n₁,n₂,rfl⟩))
    | succ r =>
      have hr' : r + 1 < (rows .vertical low high).length := hr
      have hRow' : e ∈ rowEdges (r+1) (rows .vertical low high)[r+1].1 (rows .vertical low high)[r+1].2 := hRow
      exact old (has_row_edge _ hr' hRow')
  · exact old (has_closure _ hc)

/-- A closed diagram with one component connects every pair of its vertices. -/
theorem closed_connected_of_count_one (rows : Rows n) (single : componentCount rows = 1)
    {x y : Vertex} (hx : x ∈ closedVertices n rows.length) (hy : y ∈ closedVertices n rows.length) :
    Connected (closedEdges rows) x y := by
  obtain ⟨b, singleton⟩ := List.length_eq_one_iff.mp ((closedComponents_length rows).trans single)
  have covers (v : Vertex) : v ∈ (closedComponents rows).flatten ↔ v ∈ closedVertices n rows.length :=
    (closedComponents_flatten_perm rows).mem_iff
  have hx' : x ∈ b := by simpa [singleton] using (covers x).mpr hx
  have hy' : y ∈ b := by simpa [singleton] using (covers y).mpr hy
  exact (closedComponents_connected rows hx).mp ⟨b, by simp [singleton], hx', hy'⟩

/-- If the closed diagram at a crossed seam has just one component, then
each of the two interval closures has just one component. -/
theorem counts_one_of_crossed (low : Rows left) (high : Rows right)
    (single : componentCount (rows .crossed low high) = 1) :
    componentCount low = 1 ∧ componentCount high = 1 := by
  let vs := closedVertices (left+right+1) (rows .vertical low high).length
  have a : (0,left) ∈ vs := mem_closedVertices.mpr ⟨by omega, by omega⟩
  have b : (0,left+1) ∈ vs := mem_closedVertices.mpr ⟨by omega, by omega⟩
  have q : ∀ x ∈ vs, ∀ y ∈ vs, Connected (joinedAtCut low high) x y := by
    intro x hx y hy
    exact Connected.map id _ _ (crossed_edge_in_joined low high)
      (closed_connected_of_count_one _ single hx hy)
  have valid (e : Edge) (he : e ∈ joinedAtCut low high) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    rcases List.mem_append.mp he with edge | bridge
    · exact closedEdges_endpoints edge
    · cases List.mem_singleton.mp bridge
      exact ⟨a,b⟩
  have count : graphComponentCount vs (joinedAtCut low high) = 1 := by
    change graphComponentCount vs (joinedAtCut low high) = graphComponentCount [(0,left)] []
    apply graphComponentCount_eq_of_projection _ _ _ _ (closedVertices_nodup _ _) (by simp)
      valid (by simp) (fun _ => (0,left))
    · simp
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      exact ⟨_, a, rfl⟩
    · intro x hx y hy _
      exact q x hx y hy
    · intros
      exact .refl _
    · simp
  have bridge := graphComponentCount_append_bridge vs (closedEdges (rows .vertical low high))
    (closedVertices_nodup _ _) (fun _ => closedEdges_endpoints) a b (separated low high 0 0)
  change graphComponentCount vs (joinedAtCut low high) + 1 =
    (closedComponents (rows .vertical low high)).length at bridge
  rw [count, closedComponents_length, count_vertical] at bridge
  obtain ⟨u, hu, _⟩ := marked_vertex_unique_block low
  obtain ⟨v, hv, _⟩ := marked_vertex_unique_block high
  have positiveLow : 0 < componentCount low := (closedComponents_length low) ▸ List.length_pos_of_mem hu
  have positiveHigh : 0 < componentCount high := (closedComponents_length high) ▸ List.length_pos_of_mem hv
  omega

end Jones.SingletonCut
