import Proofs.ComponentProjection
import Proofs.ResolutionComponents

/-!
# Resolutions at a singleton outer crossing

Use a connected-fiber projection to delete the crossing row and the
outer column. The vertical smoothing contributes an extra isolated
component. In the cap-and-cup smoothing, the outer column is contracted
to the adjacent endpoint at the deleted row.
-/

namespace Jones.OuterResolution

open ComponentGraph DirectedCutComponents ResolutionComponents

inductive Side where
  | left
  | right

def offset : Side → Nat
  | .left => 1
  | .right => 0

def extraColumn (side : Side) (n : Nat) : Nat :=
  match side with
  | .left => 0
  | .right => n + 1

def borderColumn (side : Side) (n : Nat) : Nat :=
  match side with
  | .left => 0
  | .right => n

def outerIndex (side : Side) (n : Nat) : Fin (n+1) :=
  match side with
  | .left => 0
  | .right => Fin.last n

def liftIndex (side : Side) (i : Fin n) : Fin (n+1) :=
  ⟨i.val + offset side, by
    have := i.isLt
    cases side <;> simp [offset] <;> omega⟩

abbrev Rows (n : Nat) := List (Fin n × Routing)

def liftRow (side : Side) (row : Fin n × Routing) : Fin (n+1) × Routing :=
  (liftIndex side row.1, row.2)

private def through (r c : Nat) : Edge := ((r, c), (r + 1, c))

private def closure (m c : Nat) : Edge := ((m, c), (0, c))

private def localPair (r i : Nat) : Routing → List Edge
  | .crossed => [((r, i), (r+1, i+1)), ((r, i+1), (r+1, i))]
  | .vertical => [through r i, through r (i+1)]
  | .capCup => [((r, i), (r, i+1)), ((r+1, i), (r+1, i+1))]

private theorem row_mem_iff {e : Edge} (r : Nat) (i : Fin n) (routing : Routing) :
    e ∈ rowEdges r i routing ↔ e ∈ localPair r i.val routing ∨
      ∃ c, c ≤ n ∧ c ≠ i.val ∧ c ≠ i.val + 1 ∧ through r c = e := by
  change e ∈ localPair r i.val routing ++ _ ↔ _
  rw [List.mem_append]
  refine or_congr Iff.rfl ?_
  simp only [through, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, Nat.lt_succ_iff]
  constructor
  · rintro ⟨c, ⟨h, p, q⟩, eq⟩
    exact ⟨c, h, p, q, eq⟩
  · rintro ⟨c, h, p, q, eq⟩
    exact ⟨c, ⟨h, p, q⟩, eq⟩

private theorem its_column (side : Side) (n c : Nat) (hc : c ≤ n+1) :
    c = extraColumn side n ∨ ∃ j, j ≤ n ∧ c = j + offset side := by
  cases side
  · cases c with
    | zero => exact .inl rfl
    | succ j => exact .inr ⟨j, by omega, rfl⟩
  · by_cases h : c = n+1
    · exact .inl h
    · exact .inr ⟨c, by omega, rfl⟩

private theorem lifted_column_ne_extra (side : Side) (n c : Nat) (hc : c ≤ n) :
    c + offset side ≠ extraColumn side n := by
  cases side <;> simp [offset, extraColumn] <;> omega

private theorem lifted_column_bound (side : Side) (n c : Nat) (hc : c ≤ n) :
    c + offset side ≤ n+1 := by
  cases side <;> simp [offset] <;> omega

private theorem extra_column_bound (side : Side) (n : Nat) : extraColumn side n ≤ n+1 := by
  cases side <;> simp [extraColumn]

private theorem border_column_bound (side : Side) (n : Nat) : borderColumn side n ≤ n := by
  cases side <;> simp [borderColumn]

private def liftPoint (side : Side) (r big : Nat) (v : Vertex) : Vertex :=
  (if v.1 = r then big else big+1, v.2 + offset side)

private def liftEdge (side : Side) (r big : Nat) (e : Edge) : Edge :=
  (liftPoint side r big e.1, liftPoint side r big e.2)

private theorem localPair_lift (side : Side) (r big i : Nat) (routing : Routing) :
    (localPair r i routing).map (liftEdge side r big) =
      localPair big (i + offset side) routing := by
  cases routing <;> simp [localPair, through, liftEdge, liftPoint, Nat.add_right_comm]

private theorem lift_through (side : Side) (r big c : Nat) :
    liftEdge side r big (through r c) = through big (c + offset side) := by
  simp [liftEdge, liftPoint, through]

private theorem row_edges_lifted (side : Side) {e : Edge} (r big : Nat) (i : Fin n)
    (routing : Routing) :
    e ∈ rowEdges big (liftIndex side i) routing ↔
      e = through big (extraColumn side n) ∨
        ∃ small ∈ rowEdges r i routing, liftEdge side r big small = e := by
  rw [row_mem_iff]
  have hi := i.isLt
  have far₁ := lifted_column_ne_extra side n i.val (by omega)
  have far₂ := lifted_column_ne_extra side n (i.val+1) (by omega)
  have hc := extra_column_bound side n
  change
    e ∈ localPair big (i.val + offset side) routing ∨
      (∃ c, c ≤ n+1 ∧ c ≠ i.val + offset side ∧ c ≠ i.val + offset side + 1 ∧ through big c = e) ↔ _
  constructor
  · rintro (pair | ⟨c, bound, h₁, h₂, eq⟩)
    · rw [← localPair_lift side r big i.val routing] at pair
      obtain ⟨small, member, rfl⟩ := List.mem_map.mp pair
      exact .inr ⟨small, (row_mem_iff r i routing).mpr (.inl member), rfl⟩
    · rcases its_column side n c bound with he | ⟨j, hj, he⟩
      · exact .inl (eq.symm.trans (congrArg (through big) he))
      · refine .inr ⟨through r j, (row_mem_iff r i routing).mpr (.inr ⟨j, hj, ?_, ?_, rfl⟩), ?_⟩
        · omega
        · omega
        · rw [lift_through, ← he, eq]
  · rintro (rfl | ⟨small, member, rfl⟩)
    · exact .inr ⟨extraColumn side n, hc, far₁.symm, by
        simpa only [Nat.add_right_comm] using far₂.symm, rfl⟩
    · rcases (row_mem_iff r i routing).mp member with pair | ⟨c, bound, h₁, h₂, rfl⟩
      · exact .inl (by rw [← localPair_lift side r big i.val routing]; exact List.mem_map_of_mem pair)
      · rw [lift_through]
        exact .inr ⟨c + offset side, lifted_column_bound side _ _ bound, by omega, by omega, rfl⟩

private theorem row_edge_positions {e : Edge} (r : Nat) (i : Fin n) (routing : Routing)
    (member : e ∈ rowEdges r i routing) :
    (e.1.1 = r ∨ e.1.1 = r+1) ∧ e.1.2 ≤ n ∧
      (e.2.1 = r ∨ e.2.1 = r+1) ∧ e.2.2 ≤ n := by
  have hi := i.isLt
  rcases (row_mem_iff r i routing).mp member with pair | ⟨c, hc, _, _, rfl⟩
  · cases routing <;> simp only [localPair, List.mem_cons, List.not_mem_nil, or_false] at pair <;>
      rcases pair with rfl | rfl <;> simp [through] <;> omega
  · exact ⟨.inl rfl, hc, .inr rfl, hc⟩

private theorem closed_edge_cases (rows : Rows n) {e : Edge} :
    e ∈ closedEdges rows ↔
      (∃ r, ∃ hr : r < rows.length, e ∈ rowEdges r rows[r].1 rows[r].2) ∨
        ∃ c, c ≤ n ∧ closure rows.length c = e := by
  unfold closedEdges
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨⟨i, routing⟩, r⟩, member, he⟩
      obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp member
      have bound : k < rows.length := by simpa using hk
      simp only [List.getElem_zipIdx, Nat.zero_add] at eq
      have rowEq : rows[k] = (i, routing) := congrArg Prod.fst eq
      have indexEq : k = r := congrArg Prod.snd eq
      subst r
      exact ⟨k, bound, by simpa only [rowEq] using he⟩
    · rintro ⟨r, hr, he⟩
      refine ⟨(rows[r], r), List.mem_iff_getElem.mpr ⟨r, by simpa using hr, ?_⟩, he⟩
      simp
  · simp only [closure, List.mem_map, List.mem_range, Nat.lt_succ_iff]

private theorem has_row_edge (rows : Rows n) {r : Nat} (hr : r < rows.length)
    {e : Edge} (he : e ∈ rowEdges r rows[r].1 rows[r].2) : e ∈ closedEdges rows :=
  (closed_edge_cases rows).mpr (.inl ⟨r, hr, he⟩)

private theorem has_closure (rows : Rows n) {c : Nat} (hc : c ≤ n) :
    closure rows.length c ∈ closedEdges rows :=
  (closed_edge_cases rows).mpr (.inr ⟨c, hc, rfl⟩)

private def pivotRouting (cap : Bool) : Routing := if cap then .capCup else .vertical

/-- The state with one outer generator between the lifted prefix and suffix. -/
def insertOuter (side : Side) (u v : Rows n) (cap : Bool) : Rows (n+1) :=
  u.map (liftRow side) ++ (outerIndex side n, pivotRouting cap) :: v.map (liftRow side)

@[simp] private theorem wide_length (side : Side) (u v : Rows n) (cap : Bool) :
    (insertOuter side u v cap).length = (u ++ v).length + 1 := by
  simp [insertOuter]
  omega

private def collapseRow (r k : Nat) : Nat := if k ≤ r then k else k-1

private def expandRow (r k : Nat) : Nat := if k < r then k else k+1

private theorem collapse_expand (r k : Nat) :
    collapseRow r (expandRow r k) = k := by
  unfold collapseRow expandRow
  split <;> (split <;> omega)

private theorem collapse_expand_succ (r k : Nat) :
    collapseRow r (expandRow r k + 1) = k+1 := by
  unfold collapseRow expandRow
  split <;> (split <;> omega)

private theorem expand_collapse (r k : Nat) (hne : k ≠ r) :
    expandRow r (collapseRow r k) = k := by
  unfold collapseRow expandRow
  split <;> (split <;> omega)

private theorem collapse_pivot_succ (r : Nat) : collapseRow r (r+1) = r := by
  unfold collapseRow
  split <;> omega

private theorem collapse_zero (r : Nat) : collapseRow r 0 = 0 := by
  simp [collapseRow]

private theorem collapsed_length (u v : Rows n) (side : Side) (cap : Bool) :
    collapseRow u.length (insertOuter side u v cap).length = (u ++ v).length := by
  simp only [collapseRow, wide_length, List.length_append]
  split <;> omega

private theorem collapse_bound (r m k : Nat) (hk : k ≤ m+1) (hr : r ≤ m) :
    collapseRow r k ≤ m := by
  unfold collapseRow
  split <;> omega

private theorem collapse_index_bound (r m k : Nat) (hk : k < m+1) (hr : r ≤ m) (ne : k ≠ r) :
    collapseRow r k < m := by
  unfold collapseRow
  split <;> omega

private theorem expand_bound (r m k : Nat) (hk : k < m) :
    expandRow r k < m+1 := by
  unfold expandRow
  split <;> omega

private theorem wide_at_pivot (side : Side) (u v : Rows n) (cap : Bool) :
    (insertOuter side u v cap)[u.length]'(by simp; omega) =
      (outerIndex side n, pivotRouting cap) := by
  unfold insertOuter
  rw [List.getElem_append_right (as := u.map (liftRow side)) (by simp)]
  simp

private theorem wide_at_small (side : Side) (u v : Rows n) (cap : Bool) (k : Nat)
    (hk : k < (u ++ v).length) :
    (insertOuter side u v cap)[expandRow u.length k]'(by
      rw [wide_length]
      exact expand_bound _ _ _ hk) = liftRow side (u ++ v)[k] := by
  by_cases before : k < u.length
  · simp only [expandRow, ite_eq_left before, insertOuter]
    rw [List.getElem_append_left (as := u.map (liftRow side)) (by simp [before]),
      List.getElem_append_left (as := u) before, List.getElem_map]
  · have diff : k+1 - u.length = (k - u.length)+1 := by omega
    simp only [expandRow, ite_eq_right before, insertOuter]
    rw [List.getElem_append_right (as := u.map (liftRow side)) (by
      simp only [List.length_map]; omega), List.getElem_append_right (as := u) (by omega)]
    simp only [List.length_map, diff, List.getElem_cons_succ, List.getElem_map]

private def extraTarget (side : Side) (n r : Nat) (cap : Bool) : Vertex :=
  if cap then (r, borderColumn side n) else (0, n+1)

private def project (side : Side) (n r : Nat) (cap : Bool) (vertex : Vertex) : Vertex :=
  if vertex.2 = extraColumn side n then extraTarget side n r cap
  else (collapseRow r vertex.1, vertex.2 - offset side)

private def targetVertices (n m : Nat) (cap : Bool) : List Vertex :=
  closedVertices n m ++ if cap then [] else [(0,n+1)]

private theorem target_nodup (n m : Nat) (cap : Bool) : (targetVertices n m cap).Nodup := by
  cases cap
  · rw [targetVertices, ite_eq_right (by decide : ¬ false = true), List.nodup_append]
    refine ⟨closedVertices_nodup _ _, by simp, ?_⟩
    intro x hx y hy same
    have eq := List.mem_singleton.mp hy
    subst y
    subst x
    have bound := (mem_closedVertices.mp hx).2
    omega
  · simpa [targetVertices] using closedVertices_nodup n m

private theorem project_plain (side : Side) (n r k c : Nat) (cap : Bool) (hc : c ≤ n) :
    project side n r cap (k, c + offset side) = (collapseRow r k, c) := by
  simp [project, lifted_column_ne_extra side n c hc]

private theorem project_extra (side : Side) (n r k : Nat) (cap : Bool) :
    project side n r cap (k, extraColumn side n) = extraTarget side n r cap := by
  simp [project]

private theorem project_lift_point (side : Side) (n r k : Nat) (cap : Bool)
    (v : Vertex) (hvRow : v.1 = k ∨ v.1 = k+1) (hvCol : v.2 ≤ n) :
    project side n r cap (liftPoint side k (expandRow r k) v) = v := by
  obtain ⟨row, col⟩ := v
  change row = k ∨ row = k+1 at hvRow
  rcases hvRow with rfl | rfl
  · simp [liftPoint, project_plain side n r _ col cap hvCol, collapse_expand]
  · simp [liftPoint, project_plain side n r _ col cap hvCol, collapse_expand_succ]

private theorem in_target_of_grid {n m : Nat} {cap : Bool} {v : Vertex}
    (hv : v ∈ closedVertices n m) : v ∈ targetVertices n m cap :=
  List.mem_append.mpr (.inl hv)

private theorem map_vertex_small (side : Side) (u v : Rows n) (cap : Bool) (x : Vertex)
    (hx : x ∈ closedVertices (n+1) (insertOuter side u v cap).length) :
    project side n u.length cap x ∈ targetVertices n (u ++ v).length cap := by
  rcases x with ⟨r, col⟩
  have ⟨rBound, colBound⟩ := mem_closedVertices.mp hx
  rcases its_column side n col colBound with eq | ⟨k, hk, eq⟩
  · subst col
    rw [project_extra]
    cases cap
    · simp [extraTarget, targetVertices]
    · apply in_target_of_grid
      exact mem_closedVertices.mpr ⟨by simp [extraTarget], border_column_bound side n⟩
  · subst col
    rw [project_plain side n u.length r k cap hk]
    apply in_target_of_grid
    exact mem_closedVertices.mpr ⟨collapse_bound _ _ _ (by simpa only [wide_length] using rBound)
      (by simp), hk⟩

private theorem lift_vertex_small (side : Side) (u v : Rows n) (cap : Bool) (y : Vertex)
    (hy : y ∈ targetVertices n (u ++ v).length cap) :
    ∃ x ∈ closedVertices (n+1) (insertOuter side u v cap).length,
      project side n u.length cap x = y := by
  rw [targetVertices, List.mem_append] at hy
  rcases hy with hGrid | hExtra
  · obtain ⟨r, col⟩ := y
    have ⟨rBound, colBound⟩ := mem_closedVertices.mp hGrid
    let row := if r ≤ u.length then r else r+1
    have eq : collapseRow u.length row = r := by
      unfold row collapseRow
      split <;> first | rfl | (split <;> omega)
    have bound : row ≤ (insertOuter side u v cap).length := by
      rw [wide_length]
      unfold row
      split <;> omega
    refine ⟨(row, col + offset side),
      mem_closedVertices.mpr ⟨bound, lifted_column_bound side n col colBound⟩, ?_⟩
    rw [project_plain side n u.length row col cap colBound, eq]
  · cases cap
    · have eq : y = (0,n+1) := by simpa using hExtra
      subst y
      exact ⟨(0, extraColumn side n), mem_closedVertices.mpr ⟨by omega, extra_column_bound _ _⟩,
        project_extra side n u.length 0 false⟩
    · simp at hExtra

private theorem project_pivot_vertical (side : Side) (n r col : Nat) (cap : Bool) (hc : col ≤ n+1) :
    project side n r cap (r, col) = project side n r cap (r+1, col) := by
  rcases its_column side n col hc with rfl | ⟨c, bound, rfl⟩
  · simp only [project_extra]
  · rw [project_plain side n r r c cap bound,
      project_plain side n r (r+1) c cap bound, collapse_pivot_succ]
    simp [collapseRow]

private theorem project_cap_pair (side : Side) (n r t : Nat) (ht : t = r ∨ t = r+1) :
    project side n r true (t, (outerIndex side n).val) =
      project side n r true (t, (outerIndex side n).val+1) := by
  have same : collapseRow r t = r := by
    rcases ht with rfl | rfl
    · simp [collapseRow]
    · exact collapse_pivot_succ r
  cases side
  · change project .left n r true (t, extraColumn .left n) =
      project .left n r true (t, borderColumn .left n + offset .left)
    rw [project_extra, project_plain .left n r _ _ true (border_column_bound _ _), same]
    rfl
  · change project .right n r true (t, borderColumn .right n + offset .right) =
      project .right n r true (t, extraColumn .right n)
    rw [project_plain .right n r _ _ true (border_column_bound _ _), project_extra, same]
    rfl

private theorem project_pivot_edge (side : Side) (n r : Nat) (cap : Bool) (e : Edge)
    (he : e ∈ rowEdges r (outerIndex side n) (pivotRouting cap)) :
    project side n r cap e.1 = project side n r cap e.2 := by
  have hi := (outerIndex side n).isLt
  rcases (row_mem_iff _ _ _).mp he with hp | ⟨c, bound, _, _, rfl⟩
  · cases cap
    · simp only [pivotRouting, Bool.false_eq_true, ite_false, localPair, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact project_pivot_vertical side n r _ false (by omega)
    · simp only [pivotRouting, ite_true, localPair, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact project_cap_pair side n r r (.inl rfl)
      · exact project_cap_pair side n r (r+1) (.inr rfl)
  · exact project_pivot_vertical side n r c cap bound

private theorem lift_row_edge (side : Side) (u v : Rows n) (cap : Bool) {k : Nat}
    (hk : k < (u ++ v).length) {e : Edge} (he : e ∈ rowEdges k (u ++ v)[k].1 (u ++ v)[k].2) :
    liftEdge side k (expandRow u.length k) e ∈ closedEdges (insertOuter side u v cap) := by
  have bound : expandRow u.length k < (insertOuter side u v cap).length := by
    rw [wide_length]
    exact expand_bound _ _ _ hk
  apply has_row_edge _ bound
  rw [wide_at_small side u v cap k hk]
  exact (row_edges_lifted side k _ (u ++ v)[k].1 (u ++ v)[k].2).mpr (.inr ⟨e, he, rfl⟩)

private theorem project_lift_row_edge (side : Side) (r k : Nat) (cap : Bool)
    (i : Fin n) (routing : Routing) (e : Edge) (he : e ∈ rowEdges k i routing) :
    let large := liftEdge side k (expandRow r k) e
    project side n r cap large.1 = e.1 ∧ project side n r cap large.2 = e.2 := by
  obtain ⟨r₁, c₁, r₂, c₂⟩ := row_edge_positions k i routing he
  exact ⟨project_lift_point side n r k cap _ r₁ c₁, project_lift_point side n r k cap _ r₂ c₂⟩

private theorem project_map_edge (side : Side) (u v : Rows n) (cap : Bool)
    (e : Edge) (he : e ∈ closedEdges (insertOuter side u v cap)) :
    Connected (closedEdges (u ++ v)) (project side n u.length cap e.1)
      (project side n u.length cap e.2) := by
  let wide := insertOuter side u v cap
  rcases (closed_edge_cases wide).mp he with ⟨k, hk, row⟩ | ⟨c, hc, rfl⟩
  · by_cases pivot : k = u.length
    · subst k
      change e ∈ rowEdges u.length (insertOuter side u v cap)[u.length].1
        (insertOuter side u v cap)[u.length].2 at row
      rw [wide_at_pivot] at row
      exact (project_pivot_edge side n u.length cap e row) ▸ Connected.refl _
    · let j := collapseRow u.length k
      have jBound : j < (u ++ v).length := collapse_index_bound _ _ _
        (by simpa only [wide, wide_length] using hk) (by simp) pivot
      have expanded := expand_collapse u.length k pivot
      have bound : expandRow u.length j < (insertOuter side u v cap).length := by
        simpa only [j, expanded] using hk
      have expandedRow : e ∈ rowEdges (expandRow u.length j)
          ((insertOuter side u v cap)[expandRow u.length j]'bound).1
          ((insertOuter side u v cap)[expandRow u.length j]'bound).2 := by
        simpa only [j, expanded] using row
      rw [wide_at_small side u v cap j jBound] at expandedRow
      rcases (row_edges_lifted side j (expandRow u.length j) (u ++ v)[j].1
        (u ++ v)[j].2).mp expandedRow with rfl | ⟨small, member, rfl⟩
      · change Connected (closedEdges (u ++ v))
          (project side n u.length cap (_, extraColumn side n))
          (project side n u.length cap (_, extraColumn side n))
        rw [project_extra, project_extra]
        exact .refl _
      · obtain ⟨proj₁, proj₂⟩ := project_lift_row_edge side u.length j cap _ _ small member
        rw [proj₁, proj₂]
        exact .edge (has_row_edge _ jBound member)
  · rcases its_column side n c hc with rfl | ⟨col, hcol, rfl⟩
    · change Connected (closedEdges (u ++ v))
        (project side n u.length cap (_, extraColumn side n))
        (project side n u.length cap (_, extraColumn side n))
      rw [project_extra, project_extra]
      exact .refl _
    · change Connected (closedEdges (u ++ v))
        (project side n u.length cap (wide.length, col + offset side))
        (project side n u.length cap (0, col + offset side))
      rw [project_plain side n u.length _ col cap hcol, project_plain side n u.length _ col cap hcol,
        collapse_zero, show collapseRow u.length wide.length = (u ++ v).length from
          collapsed_length u v side cap]
      exact .edge (has_closure _ hcol)

private theorem project_lift_edge (side : Side) (u v : Rows n) (cap : Bool)
    (e : Edge) (he : e ∈ closedEdges (u ++ v)) :
    ∃ x ∈ closedVertices (n+1) (insertOuter side u v cap).length,
      ∃ y ∈ closedVertices (n+1) (insertOuter side u v cap).length,
        project side n u.length cap x = e.1 ∧ project side n u.length cap y = e.2 ∧
          Connected (closedEdges (insertOuter side u v cap)) x y := by
  let wide := insertOuter side u v cap
  rcases (closed_edge_cases (u ++ v)).mp he with ⟨k, hk, row⟩ | ⟨col, hcol, rfl⟩
  · let lift := liftEdge side k (expandRow u.length k) e
    have mem : lift ∈ closedEdges wide := lift_row_edge side u v cap hk row
    obtain ⟨vx, vy⟩ := closedEdges_endpoints mem
    obtain ⟨px, py⟩ := project_lift_row_edge side u.length k cap _ _ e row
    exact ⟨lift.1, vx, lift.2, vy, px, py, .edge mem⟩
  · let lift := closure wide.length (col + offset side)
    have mem : lift ∈ closedEdges wide := has_closure _ (lifted_column_bound side n col hcol)
    obtain ⟨vx, vy⟩ := closedEdges_endpoints mem
    refine ⟨lift.1, vx, lift.2, vy, ?_, ?_, .edge mem⟩
    · change project side n u.length cap (wide.length, col + offset side) = ((u ++ v).length, col)
      rw [project_plain side n u.length _ col cap hcol,
        show collapseRow u.length wide.length = (u ++ v).length from collapsed_length u v side cap]
    · change project side n u.length cap (0, col + offset side) = (0, col)
      rw [project_plain side n u.length _ col cap hcol, collapse_zero]

private theorem extra_step (side : Side) (u v : Rows n) (cap : Bool) (k : Nat)
    (hk : k < (insertOuter side u v cap).length) (ne : k ≠ u.length) :
    Connected (closedEdges (insertOuter side u v cap)) (k, extraColumn side n)
      (k+1, extraColumn side n) := by
  let j := collapseRow u.length k
  have jBound : j < (u ++ v).length := collapse_index_bound _ _ _
    (by simpa only [wide_length] using hk) (by simp) ne
  have ex := expand_collapse u.length k ne
  have bigBound : expandRow u.length j < (insertOuter side u v cap).length := by
    simpa only [j, ex] using hk
  have member : through (expandRow u.length j) (extraColumn side n) ∈
      rowEdges (expandRow u.length j) (insertOuter side u v cap)[expandRow u.length j].1
        (insertOuter side u v cap)[expandRow u.length j].2 := by
    rw [wide_at_small side u v cap j jBound]
    exact (row_edges_lifted side j _ (u ++ v)[j].1 (u ++ v)[j].2).mpr (.inl rfl)
  have he := has_row_edge _ bigBound member
  exact .edge (by simpa only [through, j, ex] using he)

private theorem column_path (edges : List Edge) (c lo hi : Nat) (hle : lo ≤ hi)
    (steps : ∀ k, lo ≤ k → k < hi → Connected edges (k,c) (k+1,c)) :
    Connected edges (lo,c) (hi,c) := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    subst lo
    exact .refl _
  | succ hi ih =>
    by_cases h : lo ≤ hi
    · exact (ih h (fun k hl hk => steps k hl (by omega))).trans (steps hi h (by omega))
    · have : lo = hi+1 := by omega
      subst lo
      exact .refl _

private theorem extra_to_top (side : Side) (u v : Rows n) (cap : Bool) (k : Nat)
    (hk : k ≤ (insertOuter side u v cap).length) :
    Connected (closedEdges (insertOuter side u v cap)) (k, extraColumn side n)
      (0, extraColumn side n) := by
  let wide := insertOuter side u v cap
  by_cases before : k ≤ u.length
  · exact (column_path (closedEdges wide) (extraColumn side n) 0 k (by omega)
      (fun r _ hr => extra_step side u v cap r (by omega) (by omega))).symm
  · exact (column_path (closedEdges wide) (extraColumn side n) k wide.length hk
      (fun r h₁ h₂ => extra_step side u v cap r h₂ (by omega))).trans
      (.edge (has_closure wide (extra_column_bound side n)))

private theorem cap_connector (side : Side) (u v : Rows n) (k : Nat)
    (position : k = u.length ∨ k = u.length+1) :
    Connected (closedEdges (insertOuter side u v true))
      (k, borderColumn side n + offset side) (k, extraColumn side n) := by
  let i := outerIndex side n
  have bound : u.length < (insertOuter side u v true).length := by simp; omega
  have member : ((k,i.val),(k,i.val+1)) ∈ closedEdges (insertOuter side u v true) := by
    apply has_row_edge _ bound
    rw [wide_at_pivot]
    apply (row_mem_iff _ _ _).mpr
    left
    rcases position with rfl | rfl <;> simp [pivotRouting, localPair, i]
  cases side
  · exact (Connected.edge member).symm
  · exact .edge member

private theorem pivot_through (side : Side) (u v : Rows n) (cap : Bool) (col : Nat)
    (bound : col ≤ n+1)
    (off : cap = true → col ≠ (outerIndex side n).val ∧ col ≠ (outerIndex side n).val+1) :
    Connected (closedEdges (insertOuter side u v cap)) (u.length,col) (u.length+1,col) := by
  let i := outerIndex side n
  have rowBound : u.length < (insertOuter side u v cap).length := by simp; omega
  apply Connected.edge
  apply has_row_edge _ rowBound
  rw [wide_at_pivot]
  apply (row_mem_iff _ _ _).mpr
  change through u.length col ∈ localPair u.length i.val (pivotRouting cap) ∨ _
  cases cap
  · by_cases eq₁ : col = i.val
    · exact .inl (by simp [pivotRouting, localPair, eq₁])
    · by_cases eq₂ : col = i.val+1
      · exact .inl (by simp [pivotRouting, localPair, eq₂])
      · exact .inr ⟨col, bound, eq₁, eq₂, rfl⟩
  · exact .inr ⟨col, bound, (off rfl).1, (off rfl).2, rfl⟩

private theorem ordinary_across_pivot (side : Side) (u v : Rows n) (cap : Bool) (col : Nat)
    (bound : col ≤ n) :
    Connected (closedEdges (insertOuter side u v cap))
      (u.length, col + offset side) (u.length+1, col + offset side) := by
  by_cases atBorder : col = borderColumn side n
  · cases cap
    · exact pivot_through side u v false _ (lifted_column_bound side n col bound)
        (by intro h; cases h)
    · subst col
      have too : u.length+1 ≤ (insertOuter side u v true).length := by simp
      have first := cap_connector side u v u.length (.inl rfl)
      have second := cap_connector side u v (u.length+1) (.inr rfl)
      exact first.trans ((extra_to_top side u v true u.length (by omega)).trans
        (extra_to_top side u v true (u.length+1) too).symm) |>.trans second.symm
  · apply pivot_through side u v cap _ (lifted_column_bound side n col bound)
    intro _
    cases side <;> simp [borderColumn, offset, outerIndex] at atBorder ⊢ <;> omega

private theorem collapse_eq_same_or_pivot (r x y : Nat) (eq : collapseRow r x = collapseRow r y) :
    x = y ∨ (x = r ∧ y = r+1) ∨ (x = r+1 ∧ y = r) := by
  unfold collapseRow at eq
  split at eq <;> split at eq <;> omega

private theorem projected_fiber_connected (side : Side) (u v : Rows n) (cap : Bool)
    (x : Vertex) (hx : x ∈ closedVertices (n+1) (insertOuter side u v cap).length)
    (y : Vertex) (hy : y ∈ closedVertices (n+1) (insertOuter side u v cap).length)
    (eq : project side n u.length cap x = project side n u.length cap y) :
    Connected (closedEdges (insertOuter side u v cap)) x y := by
  let wide := insertOuter side u v cap
  have extra (a b : Nat) (ha : a ≤ wide.length) (hb : b ≤ wide.length) :
      Connected (closedEdges wide) (a, extraColumn side n) (b, extraColumn side n) :=
    (extra_to_top side u v cap a ha).trans (extra_to_top side u v cap b hb).symm
  have mixed (a b c : Nat) (ha : a ≤ wide.length) (hb : b ≤ wide.length) (hc : c ≤ n)
      (equal : project side n u.length cap (a, extraColumn side n) =
        project side n u.length cap (b, c + offset side)) :
      Connected (closedEdges wide) (a, extraColumn side n) (b, c + offset side) := by
    rw [project_extra, project_plain side n u.length b c cap hc] at equal
    cases cap
    · have impossible : n+1 = c := congrArg Prod.snd equal
      omega
    · have eqCol : borderColumn side n = c := congrArg Prod.snd equal
      have eqRow : u.length = collapseRow u.length b := congrArg Prod.fst equal
      have atPivot : b = u.length ∨ b = u.length+1 := by
        unfold collapseRow at eqRow
        split at eqRow <;> omega
      subst c
      exact (extra a b ha hb).trans (cap_connector side u v b atPivot).symm
  obtain ⟨a, aCol⟩ := x
  obtain ⟨b, bCol⟩ := y
  obtain ⟨ha, haCol⟩ := mem_closedVertices.mp hx
  obtain ⟨hb, hbCol⟩ := mem_closedVertices.mp hy
  rcases its_column side n aCol haCol with rfl | ⟨i, hi, rfl⟩
  · rcases its_column side n bCol hbCol with rfl | ⟨j, hj, rfl⟩
    · exact extra a b ha hb
    · exact mixed a b j ha hb hj eq
  · rcases its_column side n bCol hbCol with rfl | ⟨j, hj, rfl⟩
    · exact (mixed b a i hb ha hi eq.symm).symm
    · rw [project_plain side n u.length a i cap hi,
        project_plain side n u.length b j cap hj] at eq
      have eqCol : i = j := congrArg Prod.snd eq
      have eqRow : collapseRow u.length a = collapseRow u.length b := congrArg Prod.fst eq
      subst j
      rcases collapse_eq_same_or_pivot u.length a b eqRow with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .refl _
      · exact ordinary_across_pivot side u v cap i hi
      · exact (ordinary_across_pivot side u v cap i hi).symm

/-- At the outer crossing, the vertical smoothing has one extra circle.
The cap-and-cup smoothing has the same circle count as the narrow word. -/
theorem componentCount_insertOuter (side : Side) (u v : Rows n) (cap : Bool) :
    componentCount (insertOuter side u v cap) = componentCount (u ++ v) + if cap then 0 else 1 := by
  let wide := insertOuter side u v cap
  let small := u ++ v
  have p : Projection (closedVertices (n+1) wide.length) (targetVertices n small.length cap)
      (closedEdges wide) (closedEdges small) (project side n u.length cap) :=
    ⟨map_vertex_small side u v cap, lift_vertex_small side u v cap,
      project_map_edge side u v cap, project_lift_edge side u v cap,
      projected_fiber_connected side u v cap⟩
  have count := p.count_eq (closedVertices_nodup _ _) (target_nodup _ _ _)
    (fun _ => closedEdges_endpoints) (fun _ he =>
      ⟨in_target_of_grid (closedEdges_endpoints he).1, in_target_of_grid (closedEdges_endpoints he).2⟩)
  change (closedComponents wide).length = graphComponentCount (targetVertices n small.length cap)
    (closedEdges small) at count
  rw [closedComponents_length] at count
  cases cap
  · have absent : (0,n+1) ∉ closedVertices n small.length := fun h => by
      have bound := (mem_closedVertices.mp h).2
      omega
    rw [show targetVertices n small.length false = closedVertices n small.length ++ [(0,n+1)]
        from rfl, graphComponentCount_append_isolated _ _ _ absent
          (fun _ => closedEdges_endpoints)] at count
    exact count.trans (by
      change (closedComponents small).length + 1 = componentCount small + 1
      rw [closedComponents_length])
  · have verticesEq : targetVertices n small.length true = closedVertices n small.length := by
      simp [targetVertices]
    rw [verticesEq] at count
    exact count.trans (by
      change (closedComponents small).length = componentCount small + 0
      rw [closedComponents_length, Nat.add_zero])

end Jones.OuterResolution
