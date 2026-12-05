import Proofs.ComponentGraph

namespace Jones.ResolutionComponents

open ComponentGraph

/-- Vertices of a closure with n gaps and m rows. -/
def closedVertices (n m : Nat) : List Vertex :=
  (List.range (m + 1)).flatMap fun row =>
    (List.range (n + 1)).map fun col => (row, col)

theorem mem_closedVertices {n m : Nat} {v : Vertex} :
    v ∈ closedVertices n m ↔ v.1 ≤ m ∧ v.2 ≤ n := by
  rcases v with ⟨row, col⟩
  simp only [closedVertices, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨r, hr, c, hc, rfl, rfl⟩
    exact ⟨hr, hc⟩
  · rintro ⟨hr, hc⟩
    exact ⟨row, hr, col, hc, rfl, rfl⟩

theorem closedVertices_nodup (n m : Nat) : (closedVertices n m).Nodup := by
  let rowVertices (r : Nat) := (List.range (n + 1)).map fun col => (r, col)
  change ((List.range (m + 1)).flatMap rowVertices).Nodup
  have aux (rs : List Nat) (hs : rs.Nodup) : (rs.flatMap rowVertices).Nodup := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.nodup_cons] at hs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hs.2, ?_⟩
      · change List.Pairwise (· ≠ ·) (rowVertices r)
        exact List.pairwise_map.mpr (List.nodup_range.imp (by simp))
      · intro v hv w hw heq
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        obtain ⟨s, hs', hw⟩ := List.mem_flatMap.mp hw
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hw
        have hsr : s = r := (congrArg Prod.fst heq).symm
        exact hs.1 (hsr ▸ hs')
  exact aux _ List.nodup_range

/-- Edges of the resolution graph, including the closure arcs. -/
def closedEdges (rows : List (Fin n × Routing)) : List Edge :=
  (rows.zipIdx.flatMap fun ((i, routing), row) => rowEdges row i routing) ++
    (List.range (n + 1)).map fun col => ((rows.length, col), (0, col))

private theorem rowEdge_bounds {n m r : Nat} {i : Fin n} {routing : Routing} {e : Edge}
    (hr : r < m) (h : e ∈ rowEdges r i routing) :
    e.1 ∈ closedVertices n m ∧ e.2 ∈ closedVertices n m := by
  have hi := i.isLt
  simp only [rowEdges, List.mem_append] at h
  rcases h with hp | ho
  · cases routing <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl <;> simp only [mem_closedVertices] <;> omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    have hj := List.mem_range.mp (List.mem_filter.mp hj).1
    simp only [mem_closedVertices]
    omega

theorem closedEdges_endpoints {rows : List (Fin n × Routing)} {e : Edge}
    (he : e ∈ closedEdges rows) :
    e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length := by
  rcases List.mem_append.mp he with hRow | hClosure
  · obtain ⟨⟨⟨i, routing⟩, r⟩, hRow, he⟩ := List.mem_flatMap.mp hRow
    exact rowEdge_bounds (by simpa using List.snd_lt_of_mem_zipIdx hRow) he
  · obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp hClosure
    have hcol := List.mem_range.mp hcol
    simp only [mem_closedVertices]
    omega

/-- The actual component lists hidden behind the length in `componentCount`. -/
def closedComponents (rows : List (Fin n × Routing)) : List (List Vertex) :=
  (closedEdges rows).foldl joinComponents (singletons (closedVertices n rows.length))

theorem closedComponents_length (rows : List (Fin n × Routing)) :
    (closedComponents rows).length = componentCount rows := by
  simp only [closedComponents, closedEdges, closedVertices, componentCount, List.map_flatMap,
    List.map_map, Function.comp_def, singletons]

theorem closedComponents_connected (rows : List (Fin n × Routing)) {x y : Vertex}
    (hx : x ∈ closedVertices n rows.length) :
    Together (closedComponents rows) x y ↔ Connected (closedEdges rows) x y :=
  together_fold_iff_connected _ _ (closedVertices_nodup _ _)
    (fun _ => closedEdges_endpoints) hx

theorem closedComponents_flatten_perm (rows : List (Fin n × Routing)) :
    (closedComponents rows).flatten.Perm (closedVertices n rows.length) := by
  unfold closedComponents
  simpa only [flatten_singletons] using fold_flatten_perm (closedEdges rows)
    (singletons (closedVertices n rows.length))

theorem closedComponents_nonempty {rows : List (Fin n × Routing)} {block : List Vertex}
    (h : block ∈ closedComponents rows) : block ≠ [] := by
  apply fold_nonempty _ _ ?_ ?_ block h
  · intro l hl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
    simp
  · intro e he
    simpa only [flatten_singletons] using (closedEdges_endpoints he).1


/-- Each vertex has exactly one block in the closure partition. -/
theorem closedComponents_unique_block (rows : List (Fin n × Routing)) {x : Vertex}
    (hx : x ∈ closedVertices n rows.length) :
    ∃ b ∈ closedComponents rows, x ∈ b ∧
      ∀ a ∈ closedComponents rows, x ∈ a → a = b := by
  have perm := closedComponents_flatten_perm rows
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp (perm.mem_iff.2 hx)
  have nd := perm.nodup_iff.2 (closedVertices_nodup n rows.length)
  exact ⟨b, hb, hxb, fun a ha hxa => component_eq_of_mem _ nd ha hb hxa hxb⟩

theorem marked_vertex_unique_block (rows : List (Fin n × Routing)) :
    ∃ b ∈ closedComponents rows, (0, 0) ∈ b ∧
      ∀ a ∈ closedComponents rows, (0, 0) ∈ a → a = b :=
  closedComponents_unique_block rows (by simp [mem_closedVertices])

end Jones.ResolutionComponents
