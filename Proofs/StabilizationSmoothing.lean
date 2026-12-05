import Proofs.GraphComponentProjection
import Proofs.ResolutionComponents
import Init.Data.List.Nat.Range

/-!
# Components under right stabilization

In the vertical resolution the additional strand closes as a separate
circle. In the cap-and-cup resolution it subdivides the rightmost
closure arc. Both statements follow by contracting connected paths.
-/

namespace Jones.StabilizationSmoothing

open ComponentGraph ResolutionComponents
open DirectedCutComponents (graphComponentCount)

abbrev Rows (n : Nat) := List (Fin n × Routing)

def widenRow (row : Fin n × Routing) : Fin (n + 1) × Routing := (row.1.castSucc, row.2)

private def throughEdge (r c : Nat) : Edge := ((r, c), (r + 1, c))

private def closureEdges (n r : Nat) : List Edge :=
  (List.range (n + 1)).map fun c => ((r, c), (0, c))

private def openEdges (rows : Rows n) : List Edge :=
  rows.zipIdx.flatMap fun ((i, route), r) => rowEdges r i route

private theorem closedEdges_eq (rows : Rows n) :
    closedEdges rows = openEdges rows ++ closureEdges n rows.length := rfl

private theorem closureEdge_mem (n r c : Nat) (hc : c ≤ n) :
    ((r, c), (0, c)) ∈ closureEdges n r :=
  List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩

private def resolved (cup : Bool) : Routing := if cup then .capCup else .vertical

private def rightExtension (rows : Rows n) (cup : Bool) : Rows (n + 1) :=
  rows.map widenRow ++ [(Fin.last n, resolved cup)]

private theorem extension_length (rows : Rows n) (cup : Bool) :
    (rightExtension rows cup).length = rows.length + 1 := by
  simp [rightExtension]

private theorem openEdges_extension (rows : Rows n) (cup : Bool) :
    openEdges (rightExtension rows cup) =
      openEdges (rows.map widenRow) ++ rowEdges rows.length (Fin.last n) (resolved cup) := by
  simp [rightExtension, openEdges, List.zipIdx_append]

private theorem rowEdges_widen (r : Nat) (i : Fin n) (route : Routing) :
    rowEdges r i.castSucc route = rowEdges r i route ++ [throughEdge r (n + 1)] := by
  have high : n + 1 ≠ i.val := by have := i.isLt; omega
  have high' : n ≠ i.val := by have := i.isLt; omega
  cases route <;> simp [rowEdges, List.range_succ (n := n + 1), List.filter_append, throughEdge, high, high']

private theorem mem_widen_openEdges (rows : Rows n) (e : Edge) :
    e ∈ openEdges (rows.map widenRow) ↔
      e ∈ openEdges rows ∨ ∃ r < rows.length, e = throughEdge r (n + 1) := by
  simp only [openEdges, List.zipIdx_map, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨i, route⟩, r⟩, hr, hm⟩
    change e ∈ rowEdges r i.castSucc route at hm
    rw [rowEdges_widen, List.mem_append] at hm
    rcases hm with he | he
    · exact .inl ⟨_, hr, he⟩
    · exact .inr ⟨r, (List.mem_zipIdx' hr).1, List.mem_singleton.mp he⟩
  · rintro (⟨⟨⟨i, route⟩, r⟩, hr, hm⟩ | ⟨r, hr, rfl⟩)
    · refine ⟨((i, route), r), hr, ?_⟩
      change e ∈ rowEdges r i.castSucc route
      rw [rowEdges_widen]
      exact List.mem_append_left _ hm
    · have hrow : (rows[r], r) ∈ rows.zipIdx :=
        List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hr)
      refine ⟨(rows[r], r), hrow, ?_⟩
      change throughEdge r (n + 1) ∈ rowEdges r rows[r].1.castSucc rows[r].2
      rw [rowEdges_widen]
      exact List.mem_append_right _ (List.mem_cons_self ..)

private theorem extensionClosure (rows : Rows n) (cup : Bool) (c : Nat) (hc : c ≤ n + 1) :
    ((rows.length + 1, c), (0, c)) ∈ closedEdges (rightExtension rows cup) := by
  rw [closedEdges_eq, extension_length]
  exact List.mem_append_right _ (closureEdge_mem _ _ _ hc)

private theorem extensionLast (rows : Rows n) (cup : Bool) {e : Edge}
    (h : e ∈ rowEdges rows.length (Fin.last n) (resolved cup)) :
    e ∈ closedEdges (rightExtension rows cup) := by
  rw [closedEdges_eq, openEdges_extension]
  exact List.mem_append_left _ (List.mem_append_right _ h)

private theorem extra_column_connected (rows : Rows n) (cup : Bool)
    (r : Nat) (hr : r ≤ rows.length + 1) :
    Connected (closedEdges (rightExtension rows cup)) (r, n + 1) (0, n + 1) := by
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    by_cases last : r = rows.length
    · subst r
      exact .edge (extensionClosure rows cup _ (by omega))
    · have h : throughEdge r (n + 1) ∈ closedEdges (rightExtension rows cup) := by
        rw [closedEdges_eq, openEdges_extension]
        exact List.mem_append_left _ (List.mem_append_left _
          ((mem_widen_openEdges ..).2 (.inr ⟨r, by omega, rfl⟩)))
      exact (Connected.edge h).symm.trans (ih (by omega))

private def targetColumn (n : Nat) (cup : Bool) : Nat := if cup then n else n + 1

private def projection (n m : Nat) (cup : Bool) (v : Vertex) : Vertex :=
  if v.2 = n + 1 then (0, targetColumn n cup)
  else if v.1 = m + 1 then (0, v.2) else v

private def targetVertices (n m : Nat) (cup : Bool) : List Vertex :=
  closedVertices n m ++ if cup then [] else [(0, n + 1)]

private theorem target_mem (n m : Nat) (cup : Bool) (v : Vertex) :
    v ∈ targetVertices n m cup ↔ v ∈ closedVertices n m ∨ cup = false ∧ v = (0, n+1) := by
  cases cup <;> simp [targetVertices]

private theorem target_nodup (n m : Nat) (cup : Bool) : (targetVertices n m cup).Nodup := by
  cases cup
  · simp only [targetVertices, Bool.false_eq_true, ↓reduceIte, List.nodup_append]
    refine ⟨closedVertices_nodup _ _, by simp, ?_⟩
    rintro u hu v hv rfl
    have hu := (mem_closedVertices.mp hu).2
    rw [List.mem_singleton.mp hv] at hu
    omega
  · simp [targetVertices, closedVertices_nodup]

private theorem projection_fixed (n m : Nat) (cup : Bool) (v : Vertex) (hv : v ∈ closedVertices n m) :
    projection n m cup v = v := by
  obtain ⟨hr, hc⟩ := mem_closedVertices.mp hv
  simp [projection, show v.2 ≠ n + 1 by omega, show v.1 ≠ m + 1 by omega]

private theorem projection_vertices (n m : Nat) (cup : Bool) (v : Vertex)
    (hv : v ∈ closedVertices (n + 1) (m + 1)) :
    projection n m cup v ∈ targetVertices n m cup := by
  obtain ⟨hr, hc⟩ := mem_closedVertices.mp hv
  rw [target_mem]
  by_cases extra : v.2 = n + 1
  · cases cup
    · exact .inr ⟨rfl, by simp [projection, extra, targetColumn]⟩
    · exact .inl (by simp [projection, extra, targetColumn, mem_closedVertices])
  · by_cases bottom : v.1 = m + 1
    · left
      simp only [projection, extra, bottom, ↓reduceIte, mem_closedVertices]
      omega
    · left
      simp only [projection, extra, bottom, ↓reduceIte, mem_closedVertices]
      omega

private theorem projection_onto (n m : Nat) (cup : Bool) (v : Vertex) (hv : v ∈ targetVertices n m cup) :
    ∃ u ∈ closedVertices (n + 1) (m + 1), projection n m cup u = v := by
  rcases (target_mem n m cup v).1 hv with old | ⟨rfl, rfl⟩
  · obtain ⟨hr, hc⟩ := mem_closedVertices.mp old
    exact ⟨v, mem_closedVertices.mpr ⟨by omega, by omega⟩, projection_fixed n m cup v old⟩
  · exact ⟨(0, n + 1), by simp [mem_closedVertices], by simp [projection, targetColumn]⟩

private theorem extra_to_target (rows : Rows n) (cup : Bool) :
    Connected (closedEdges (rightExtension rows cup)) (0, n + 1) (0, targetColumn n cup) := by
  cases cup
  · exact .refl _
  · have bottomCup : ((rows.length + 1, n), (rows.length + 1, n + 1)) ∈
        closedEdges (rightExtension rows true) := by
      apply extensionLast
      simp [rowEdges, resolved, Fin.val_last]
    exact (Connected.edge (extensionClosure rows true _ (by omega))).symm.trans
      ((Connected.edge bottomCup).symm.trans (.edge (extensionClosure rows true _ (by omega))))

private theorem connected_projection (rows : Rows n) (cup : Bool) (v : Vertex)
    (hv : v ∈ closedVertices (n + 1) (rows.length + 1)) :
    Connected (closedEdges (rightExtension rows cup)) v (projection n rows.length cup v) := by
  obtain ⟨r, c⟩ := v
  obtain ⟨hr, hc⟩ := mem_closedVertices.mp hv
  by_cases extra : c = n + 1
  · subst c
    simp only [projection, ↓reduceIte]
    exact (extra_column_connected rows cup r hr).trans (extra_to_target rows cup)
  · by_cases bottom : r = rows.length + 1
    · subst r
      simp only [projection, extra, ↓reduceIte]
      exact .edge (extensionClosure rows cup _ hc)
    · simp [projection, extra, bottom]
      exact .refl _

private theorem extension_to_target_edges (rows : Rows n) (cup : Bool) (e : Edge)
    (he : e ∈ closedEdges (rightExtension rows cup)) :
    Connected (closedEdges rows) (projection n rows.length cup e.1) (projection n rows.length cup e.2) := by
  rw [closedEdges_eq, openEdges_extension, extension_length] at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with earlier | last
    · rcases (mem_widen_openEdges ..).1 earlier with old | ⟨r, hr, rfl⟩
      · have mem : e ∈ closedEdges rows := List.mem_append_left _ old
        have ⟨hx, hy⟩ := closedEdges_endpoints mem
        rw [projection_fixed _ _ _ _ hx, projection_fixed _ _ _ _ hy]
        exact .edge mem
      · simp [throughEdge, projection]
        exact .refl _
    · simp only [rowEdges, List.mem_append, Fin.val_last] at last
      rcases last with pair | other
      · cases cup <;> simp [resolved] at pair <;> rcases pair with rfl | rfl
        · simp [projection]
          exact .edge (closureEdge_mem n rows.length n (by omega) |> List.mem_append_right _)
        · simp [projection]
          exact .refl _
        · simp [projection, targetColumn]
          exact .edge (closureEdge_mem n rows.length n (by omega) |> List.mem_append_right _)
        · simp [projection, targetColumn]
          exact .refl _
      · obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp other
        have hc := List.mem_range.mp (List.mem_filter.mp hcol).1
        have hne : col ≠ n + 1 := by
          have h := (List.mem_filter.mp hcol).2
          simp at h
          omega
        simp [projection, hne]
        apply Connected.edge
        exact List.mem_append_right _ (closureEdge_mem _ _ _ (by omega))
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
    by_cases extra : c = n + 1 <;> simp [projection, extra] <;> exact .refl _

private theorem extension_through (rows : Rows n) (cup : Bool) (c : Nat) (hc : c ≤ n)
    (ordinary : cup = false ∨ c ≠ n) :
    throughEdge rows.length c ∈ closedEdges (rightExtension rows cup) := by
  apply extensionLast
  rw [rowEdges.eq_def, List.mem_append]
  rcases ordinary with h | h
  · subst cup
    by_cases last : c = n
    · subst c
      exact .inl List.mem_cons_self
    · exact .inr (List.mem_map.mpr ⟨c,
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [last, show c ≠ n + 1 by omega]⟩, rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨c,
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [h, show c ≠ n + 1 by omega]⟩, rfl⟩)

private theorem target_edges_lift (rows : Rows n) (cup : Bool) (e : Edge)
    (he : e ∈ closedEdges rows) :
    ∃ x ∈ closedVertices (n + 1) (rows.length + 1),
      ∃ y ∈ closedVertices (n + 1) (rows.length + 1),
      projection n rows.length cup x = e.1 ∧ projection n rows.length cup y = e.2 ∧
        Connected (closedEdges (rightExtension rows cup)) x y := by
  let lifted (e : Edge) : Prop :=
    ∃ x ∈ closedVertices (n + 1) (rows.length + 1),
      ∃ y ∈ closedVertices (n + 1) (rows.length + 1),
      projection n rows.length cup x = e.1 ∧ projection n rows.length cup y = e.2 ∧
        Connected (closedEdges (rightExtension rows cup)) x y
  change lifted e
  have lift (f : Edge) (hf : f ∈ closedEdges (rightExtension rows cup))
      (hs : projection n rows.length cup f.1 = e.1)
      (ht : projection n rows.length cup f.2 = e.2) : lifted e :=
    ⟨f.1, by simpa only [extension_length] using (closedEdges_endpoints hf).1,
      f.2, by simpa only [extension_length] using (closedEdges_endpoints hf).2, hs, ht, Connected.edge hf⟩
  rcases List.mem_append.mp he with old | close
  · have ⟨hx, hy⟩ := closedEdges_endpoints he
    have hf : e ∈ closedEdges (rightExtension rows cup) := by
      rw [closedEdges_eq, openEdges_extension]
      exact List.mem_append_left _ (List.mem_append_left _ ((mem_widen_openEdges ..).2 (.inl old)))
    exact lift e hf (projection_fixed _ _ _ _ hx) (projection_fixed _ _ _ _ hy)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp close
    have hc : c ≤ n := by have := List.mem_range.mp hc; omega
    have ordinary : cup = false ∨ c ≠ n ∨ cup = true ∧ c = n := by
      cases cup <;> by_cases same : c = n <;> simp [same]
    rcases ordinary with h | h | ⟨eqCup, eqC⟩
    · exact lift _ (extension_through rows cup c hc (.inl h))
        (by simp [projection, throughEdge, show c ≠ n + 1 by omega])
        (by simp [projection, throughEdge, show c ≠ n + 1 by omega])
    · exact lift _ (extension_through rows cup c hc (.inr h))
        (by simp [projection, throughEdge, show c ≠ n + 1 by omega])
        (by simp [projection, throughEdge, show c ≠ n + 1 by omega])
    · subst cup
      subst c
      exact lift ((rows.length,n),(rows.length,n+1))
        (extensionLast rows true (by simp [rowEdges, resolved, Fin.val_last]))
        (by simp [projection]) (by simp [projection, targetColumn])

private theorem componentCount_extension (rows : Rows n) (cup : Bool) :
    componentCount (rightExtension rows cup) =
      graphComponentCount (targetVertices n rows.length cup) (closedEdges rows) := by
  rw [← closedComponents_length, closedComponents, extension_length]
  apply graphComponentCount_eq_of_projection _ _ _ _ (closedVertices_nodup _ _) (target_nodup _ _ _)
    ?_ ?_ (projection n rows.length cup) (projection_vertices _ _ _) (projection_onto _ _ _)
    ?_ (extension_to_target_edges _ _) (target_edges_lift _ _)
  · intro e he
    simpa only [extension_length] using closedEdges_endpoints he
  · intro e he
    obtain ⟨hx, hy⟩ := closedEdges_endpoints he
    exact ⟨(target_mem ..).2 (.inl hx), (target_mem ..).2 (.inl hy)⟩
  · intro x hx y hy same
    exact (connected_projection rows cup x hx).trans (same.symm ▸ (connected_projection rows cup y hy).symm)

private theorem fold_isolated (es : List Edge) (cs : Components) (v : Vertex)
    (isolated : ∀ e ∈ es, e.1 ≠ v ∧ e.2 ≠ v) :
    es.foldl joinComponents (cs ++ [[v]]) = es.foldl joinComponents cs ++ [[v]] := by
  induction es generalizing cs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨h₁,h₂⟩ := isolated e List.mem_cons_self
    have join : joinComponents (cs ++ [[v]]) e = joinComponents cs e ++ [[v]] := by
      simp [joinComponents, List.partition_eq_filter_filter, List.filter_append, List.contains_eq_mem,
        h₁, h₂]
    rw [List.foldl_cons, List.foldl_cons, join, ih _ (fun e he => isolated e (List.mem_cons_of_mem _ he))]

/-- The extra vertical strand closes as a distinct circle. -/
theorem componentCount_stabilize_vertical (rows : Rows n) :
    componentCount (rows.map widenRow ++ [(Fin.last n, .vertical)]) = componentCount rows + 1 := by
  change componentCount (rightExtension rows false) = _
  rw [componentCount_extension, ← closedComponents_length]
  simp only [targetVertices, Bool.false_eq_true, ↓reduceIte, graphComponentCount, singletons,
    List.map_append, List.map_cons, List.map_nil]
  rw [fold_isolated _ _ _ (by
    intro e he
    obtain ⟨hx, hy⟩ := closedEdges_endpoints he
    have hx := (mem_closedVertices.mp hx).2
    have hy := (mem_closedVertices.mp hy).2
    constructor
    · intro eq
      have h := congrArg Prod.snd eq
      change e.1.2 = n + 1 at h
      omega
    · intro eq
      have h := congrArg Prod.snd eq
      change e.2.2 = n + 1 at h
      omega)]
  simp [closedComponents, singletons]

/-- The cap and cup subdivide the original rightmost closure arc. -/
theorem componentCount_stabilize_capCup (rows : Rows n) :
    componentCount (rows.map widenRow ++ [(Fin.last n, .capCup)]) = componentCount rows := by
  change componentCount (rightExtension rows true) = _
  rw [componentCount_extension, ← closedComponents_length]
  simp [targetVertices, graphComponentCount, closedComponents]

private def lastRouting (rows : Rows n) (route : Routing) : Rows (n+1) :=
  rows.map widenRow ++ [(Fin.last n,route)]

private theorem mem_lastRouting (rows : Rows n) (route : Routing) (e : Edge) :
    e ∈ closedEdges (lastRouting rows route) ↔ e ∈ openEdges (rows.map widenRow) ∨
      e ∈ rowEdges rows.length (Fin.last n) route ∨ e ∈ closureEdges (n+1) (rows.length+1) := by
  simp [closedEdges_eq,openEdges,lastRouting,List.zipIdx_append]

private theorem extra_path (rows : Rows n) (route : Routing) :
    Connected (closedEdges (lastRouting rows route)) (rows.length,n+1) (rows.length+1,n+1) := by
  have along (r : Nat) (hr : r ≤ rows.length) :
      Connected (closedEdges (lastRouting rows route)) (r,n+1) (0,n+1) := by
    induction r with
    | zero => exact .refl _
    | succ r ih =>
      have h := (mem_widen_openEdges rows (throughEdge r (n+1))).mpr (.inr ⟨r,by omega,rfl⟩)
      exact (Connected.edge ((mem_lastRouting rows route _).mpr (.inl h))).symm.trans (ih (by omega))
  exact (along _ (by omega)).trans (Connected.edge ((mem_lastRouting rows route _).mpr
    (.inr (.inr (closureEdge_mem _ _ _ (by omega)))))).symm

/-- In the crossed routing the new strand subdivides the same closure
arc as in the cap-and-cup routing, since its two ends are connected
around the remaining rows. -/
theorem componentCount_stabilize_crossed (rows : Rows n) :
    componentCount (rows.map widenRow ++ [(Fin.last n,.crossed)]) = componentCount rows := by
  rw [← componentCount_stabilize_capCup rows,← closedComponents_length,← closedComponents_length]
  change graphComponentCount (closedVertices (n+1) (lastRouting rows .crossed).length)
      (closedEdges (lastRouting rows .crossed)) =
    graphComponentCount (closedVertices (n+1) (lastRouting rows .capCup).length)
      (closedEdges (lastRouting rows .capCup))
  have length (route : Routing) : (lastRouting rows route).length = rows.length+1 := by simp [lastRouting]
  simp only [length]
  refine DirectedCutComponents.graphComponentCount_congr _ _ _ (closedVertices_nodup _ _)
    ?_ ?_ (fun _ _ => ?_)
  · intro e he
    simpa [lastRouting] using closedEdges_endpoints he
  · intro e he
    simpa [lastRouting] using closedEdges_endpoints he
  have preserveOther (route : Routing) (e : Edge)
      (hm : e ∈ openEdges (rows.map widenRow) ∨ e ∈ closureEdges (n+1) (rows.length+1)) :
      Connected (closedEdges (lastRouting rows route)) e.1 e.2 :=
    .edge ((mem_lastRouting rows route e).mpr (hm.elim Or.inl (Or.inr ∘ Or.inr)))
  have localEdge (route : Routing) (e : Edge) (hm : e ∈ rowEdges rows.length (Fin.last n) route) :
      Connected (closedEdges (lastRouting rows route)) e.1 e.2 :=
    .edge ((mem_lastRouting rows route e).mpr (.inr (.inl hm)))
  constructor
  · apply Connected.map id _ _
    intro e he
    rcases (mem_lastRouting _ _ _).mp he with old | row | close
    · exact preserveOther .capCup e (.inl old)
    · rcases List.mem_append.mp row with pair | straight
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at pair
        rcases pair with rfl | rfl
        · exact (localEdge .capCup _ (List.mem_append_left _ List.mem_cons_self)).trans (extra_path rows .capCup)
        · exact (extra_path rows .capCup).trans
            (localEdge .capCup _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm
      · exact localEdge .capCup e (List.mem_append_right _ straight)
    · exact preserveOther .capCup e (.inr close)
  · apply Connected.map id _ _
    intro e he
    rcases (mem_lastRouting _ _ _).mp he with old | row | close
    · exact preserveOther .crossed e (.inl old)
    · rcases List.mem_append.mp row with pair | straight
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at pair
        rcases pair with rfl | rfl
        · exact (localEdge .crossed _ (List.mem_append_left _ List.mem_cons_self)).trans (extra_path rows .crossed).symm
        · exact (localEdge .crossed _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))).symm.trans
            (extra_path rows .crossed)
      · exact localEdge .crossed e (List.mem_append_right _ straight)
    · exact preserveOther .crossed e (.inr close)

end Jones.StabilizationSmoothing
