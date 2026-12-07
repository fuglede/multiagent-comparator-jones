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

theorem rowEdge_bounds {n m r : Nat} {i : Fin n} {routing : Routing} {e : Edge}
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

/-- A closed diagram whose vertices all connect to the marked vertex has one component. -/
theorem componentCount_eq_one_of_connected_to_mark (rs : List (Fin n × Routing))
    (conn : ∀ x ∈ closedVertices n rs.length, Connected (closedEdges rs) (0,0) x) :
    componentCount rs = 1 := by
  obtain ⟨b, hb, mark, _⟩ := marked_vertex_unique_block rs
  have flat := closedComponents_flatten_perm rs
  have nd := flat.nodup_iff.mpr (closedVertices_nodup n rs.length)
  have every (a : List Vertex) (ha : a ∈ closedComponents rs) : a = b := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (closedComponents_nonempty ha)
    have hxGrid := flat.mem_iff.mp (List.mem_flatten.mpr ⟨a, ha, hx⟩)
    have markGrid : (0,0) ∈ closedVertices n rs.length := by simp [mem_closedVertices]
    obtain ⟨d, hd, hm, hdx⟩ := (closedComponents_connected rs markGrid).mpr (conn x hxGrid)
    exact (component_eq_of_mem _ nd ha hd hx hdx).trans (component_eq_of_mem _ nd hd hb hm mark)
  have one : closedComponents rs = [b] := by
    cases h : closedComponents rs with
    | nil => simp [h] at hb
    | cons a rest =>
      have ab := every a (by simp [h])
      subst a
      rw [h, List.flatten_cons, List.nodup_append] at nd
      cases rest with
      | nil => rfl
      | cons c tail =>
        have cb := every c (by simp [h])
        subst c
        exact (nd.2.2 (0,0) mark (0,0) (by simp [mark]) rfl).elim
  rw [← closedComponents_length, one]
  rfl

private theorem rowEdge_vertical (r : Nat) (i : Fin n) (x : Nat) (hx : x < n + 1) :
    ((r, x), (r + 1, x)) ∈ rowEdges r i .vertical := by
  by_cases h : x = i.val
  · simp [rowEdges, h]
  · by_cases h' : x = i.val + 1
    · simp [rowEdges, h']
    · exact List.mem_append_right _ <|
        List.mem_map.mpr ⟨x, by simp [hx, h, h'], rfl⟩

private theorem vertical_connect_row0 (rows : List (Fin n × Routing))
    (allV : ∀ row ∈ rows, row.2 = .vertical) (r x : Nat) (hr : r ≤ rows.length)
    (hx : x < n + 1) : Connected (closedEdges rows) (0, x) (r, x) := by
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    refine (ih (by omega)).trans (.edge (List.mem_append_left _ (List.mem_flatMap.mpr ?_)))
    have hr' : r < rows.length := by omega
    refine ⟨(rows[r], r), List.mk_mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_some_iff.mpr ⟨hr', rfl⟩), ?_⟩
    change ((r, x), (r + 1, x)) ∈ rowEdges r rows[r].1 rows[r].2
    rw [allV rows[r] (List.getElem_mem ..)]
    exact rowEdge_vertical r _ x hx

/-- In the all-vertical resolution the vertices in a column are connected. -/
theorem vertical_connected_of_same_column (rows : List (Fin n × Routing))
    (allV : ∀ row ∈ rows, row.2 = .vertical) {a b : Vertex}
    (ha : a ∈ closedVertices n rows.length) (hb : b ∈ closedVertices n rows.length) (column : a.2 = b.2) :
    Connected (closedEdges rows) a b := by
  obtain ⟨ar, ac⟩ := mem_closedVertices.mp ha
  obtain ⟨br, bc⟩ := mem_closedVertices.mp hb
  have first := vertical_connect_row0 rows allV a.1 a.2 ar (Nat.lt_succ_of_le ac)
  have second := vertical_connect_row0 rows allV b.1 b.2 br (Nat.lt_succ_of_le bc)
  have second' : Connected (closedEdges rows) (0, a.2) b := by
    rw [column]
    exact second
  exact first.symm.trans second'

theorem vertical_connected_column (rows : List (Fin n × Routing))
    (allV : ∀ row ∈ rows, row.2 = .vertical) {a b : Vertex}
    (path : Connected (closedEdges rows) a b) : a.2 = b.2 := by
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | @edge a b h =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨⟨i, kind⟩, r⟩, hm, he⟩ := List.mem_flatMap.mp h
      have hk := allV _ (List.fst_mem_of_mem_zipIdx hm)
      change kind = .vertical at hk
      subst kind
      simp only [rowEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_filter] at he
      rcases he with (he | he) | ⟨x, _, he⟩
      · obtain ⟨ha, hb⟩ := Prod.mk.inj he
        rw [ha, hb]
      · obtain ⟨ha, hb⟩ := Prod.mk.inj he
        rw [ha, hb]
      · obtain ⟨ha, hb⟩ := Prod.mk.inj he
        rw [← ha, ← hb]
    · obtain ⟨x, _, he⟩ := List.mem_map.mp h
      obtain ⟨ha, hb⟩ := Prod.mk.inj he
      rw [← ha, ← hb]

/-- With every row vertical, each component contains exactly one top vertex
and the circle count is the number of strands. -/
theorem componentCount_all_vertical (rows : List (Fin n × Routing))
    (allV : ∀ row ∈ rows, row.2 = .vertical) : componentCount rows = n + 1 := by
  let cs := closedComponents rows
  let atTop (v : Vertex) : Bool := v.1 == 0
  have flat := closedComponents_flatten_perm rows
  have nodup := flat.nodup_iff.mpr (closedVertices_nodup n rows.length)
  have length (c : List Vertex) (hc : c ∈ cs) : (c.filter atTop).length = 1 := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil c (closedComponents_nonempty hc)
    have hvGrid := flat.mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hv⟩)
    obtain ⟨hr, hj⟩ := mem_closedVertices.mp hvGrid
    have conn := (vertical_connect_row0 rows allV v.1 v.2 hr (Nat.lt_succ_of_le hj)).symm
    obtain ⟨d, hd, hdv, hd0⟩ := (closedComponents_connected rows hvGrid).mpr conn
    have eq := component_eq_of_mem _ nodup hc hd hv hdv
    have htop : (0, v.2) ∈ c.filter atTop :=
      List.mem_filter.mpr ⟨eq ▸ hd0, rfl⟩
    have sub : c.filter atTop ⊆ [(0, v.2)] := by
      intro w hw
      obtain ⟨hwc, hrow⟩ := List.mem_filter.mp hw
      have hpath := (closedComponents_connected rows hvGrid).mp ⟨c, hc, hv, hwc⟩
      have hcol := (vertical_connected_column rows allV hpath).symm
      exact List.mem_singleton.mpr (Prod.ext (by simpa [atTop] using hrow) hcol)
    have cNodup : c.Nodup := (List.pairwise_flatten.mp nodup).1 c hc
    have filteredNodup : (c.filter atTop).Nodup := cNodup.filter _
    exact Nat.le_antisymm (filteredNodup.length_le_of_subset sub)
      (List.length_pos_of_mem htop)
  have eq := (flat.filter atTop).length_eq
  change (cs.flatten.filter atTop).length = _ at eq
  simp only [List.filter_flatten, List.length_flatten, List.map_map, Function.comp_def] at eq
  rw [List.map_congr_left (g := fun _ => 1) length] at eq
  have right : ((closedVertices n rows.length).filter atTop).length = n + 1 := by
    rw [closedVertices, List.range_succ_eq_map (n := rows.length)]
    simp only [List.flatMap_cons, List.filter_append, List.flatMap_map]
    have h : ((List.range rows.length).flatMap (fun x =>
        (List.range (n + 1)).map fun y => (x + 1, y))).filter atTop = [] := by
      rw [List.filter_flatMap, List.flatMap_eq_nil_iff]
      intro r _
      simp [atTop, List.filter_map, Function.comp_def]
    rw [h]
    simp [atTop, List.filter_map, Function.comp_def]
    rw [List.filter_eq_self.mpr (by simp), List.length_range]
  rw [right, List.map_const', List.sum_replicate_nat, Nat.mul_one] at eq
  rw [← closedComponents_length]
  exact eq

end Jones.ResolutionComponents
