import Proofs.ComponentGraph

namespace Jones.DirectedCutComponents

open ComponentGraph

private def incident (edge : Edge) (block : List Vertex) : Bool :=
  block.contains edge.1 || block.contains edge.2

private theorem join_eq (cs : Components) (edge : Edge) :
    joinComponents cs edge =
      (cs.filter (incident edge)).flatten :: cs.filter (fun b => !incident edge b) := by
  unfold joinComponents
  rw [List.partition_eq_filter_filter]
  rfl

private theorem incident_iff (edge : Edge) (block : List Vertex) :
    incident edge block = true ↔ edge.1 ∈ block ∨ edge.2 ∈ block := by
  simp [incident]

private theorem blocks_nodup (cs : Components) (h : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ []) : cs.Nodup := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons, List.nodup_append] at h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih h.2.1 (fun d hd => nonempty d (List.mem_cons_of_mem _ hd))⟩
    intro hc
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (nonempty c (List.mem_cons_self ..))
    exact h.2.2 x hx x (List.mem_flatten.mpr ⟨c, hc, hx⟩) rfl

private theorem join_length_le (cs : Components) (edge : Edge) (h : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ [])
    (hu : edge.1 ∈ cs.flatten) (hv : edge.2 ∈ cs.flatten) :
    cs.length ≤ (joinComponents cs edge).length + 1 := by
  obtain ⟨u, hU, hxu⟩ := List.mem_flatten.mp hu
  obtain ⟨v, hV, hxv⟩ := List.mem_flatten.mp hv
  have hsub : cs.filter (incident edge) ⊆ [u, v] := by
    intro c hc
    have ⟨hC, hInc⟩ := List.mem_filter.mp hc
    rcases (incident_iff edge c).mp hInc with hm | hm
    · have he := component_eq_of_mem cs h hC hU hm hxu
      simp [he]
    · have he := component_eq_of_mem cs h hC hV hm hxv
      simp [he]
  have hn : (cs.filter (incident edge)).Nodup := (blocks_nodup cs h nonempty).filter _
  have hLen := hn.length_le_of_subset hsub
  have hPerm := (List.filter_append_perm (incident edge) cs).length_eq
  rw [join_eq]
  simp only [List.length_append] at hPerm
  simp only [List.length_cons]
  simp only [List.length_cons, List.length_nil] at hLen
  omega

private theorem fold_length_le (cs : Components) (edges : List Edge) (h : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ [])
    (valid : ∀ e ∈ edges, e.1 ∈ cs.flatten ∧ e.2 ∈ cs.flatten) :
    cs.length ≤ (edges.foldl joinComponents cs).length + edges.length := by
  induction edges generalizing cs with
  | nil => simp
  | cons e edges ih =>
    have hEnds := valid e (List.mem_cons_self ..)
    have hJoin := join_length_le cs e h nonempty hEnds.1 hEnds.2
    have perm := join_flatten_perm cs e
    have hNonempty : ∀ c ∈ joinComponents cs e, c ≠ [] :=
      fold_nonempty [e] cs nonempty (by simpa using hEnds.1)
    have hValid (f : Edge) (hf : f ∈ edges) :
        f.1 ∈ (joinComponents cs e).flatten ∧ f.2 ∈ (joinComponents cs e).flatten := by
      obtain ⟨h1, h2⟩ := valid f (List.mem_cons_of_mem _ hf)
      exact ⟨perm.mem_iff.mpr h1, perm.mem_iff.mpr h2⟩
    have hTail := ih (joinComponents cs e) (perm.nodup_iff.mpr h) hNonempty hValid
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- A connected finite graph on a duplicate-free vertex list has at least
one fewer edge than it has vertices. Multiple edges and loops are allowed. -/
theorem connected_graph_edge_bound (vs : List Vertex) (edges : List Edge)
    (nodup : vs.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs)
    (conn : ∀ x ∈ vs, ∀ y ∈ vs, Connected edges x y) :
    vs.length ≤ edges.length + 1 := by
  let cs := edges.foldl joinComponents (singletons vs)
  have hstart : ∀ c ∈ singletons vs, c ≠ [] := by
    intro c hc
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    simp
  have hn := fold_nonempty edges (singletons vs) hstart
    (by intro e he; simpa using (valid e he).1)
  have hbound := fold_length_le (singletons vs) edges (by simpa using nodup) hstart
    (by simpa using valid)
  have hbound : vs.length ≤ cs.length + edges.length := by simpa [singletons, cs] using hbound
  have hp : cs.flatten.Perm vs := by
    simpa [cs] using fold_flatten_perm edges (singletons vs)
  have hd := hp.nodup_iff.mpr nodup
  have hlen : cs.length ≤ 1 := by
    by_cases h : cs = []
    · simp [h]
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hn c hc)
      have hX := hp.mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hx⟩)
      have hsub : cs ⊆ [c] := by
        intro d hd'
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (hn d hd')
        have hY := hp.mem_iff.mp (List.mem_flatten.mpr ⟨d, hd', hy⟩)
        have hxy := (together_fold_iff_connected edges vs nodup valid hX).2 (conn x hX y hY)
        obtain ⟨u, hu, hxu, hyu⟩ := hxy
        have huc := component_eq_of_mem cs hd hu hc hxu hx
        have hud := component_eq_of_mem cs hd hu hd' hyu hy
        exact List.mem_singleton.mpr (hud.symm.trans huc)
      exact (blocks_nodup cs hd hn).length_le_of_subset hsub
  omega

private theorem connected_mem_iff {edges : List Edge} {block : List Vertex}
    (closed : ∀ e ∈ edges, e.1 ∈ block ↔ e.2 ∈ block) {x y : Vertex}
    (h : Connected edges x y) : x ∈ block ↔ y ∈ block := by
  induction h with
  | refl _ => rfl
  | edge h => exact closed _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem connected_inside {edges : List Edge} {block : List Vertex}
    (closed : ∀ e ∈ edges, e.1 ∈ block ↔ e.2 ∈ block) {x y : Vertex}
    (h : Connected edges x y) (hx : x ∈ block) :
    Connected (edges.filter fun e => block.contains e.1) x y := by
  induction h with
  | refl _ => exact .refl _
  | edge h => exact .edge (List.mem_filter.mpr ⟨h, by simpa using hx⟩)
  | symm h ih => exact (ih ((connected_mem_iff closed h).2 hx)).symm
  | trans h _ ih₁ ih₂ => exact (ih₁ hx).trans (ih₂ ((connected_mem_iff closed h).1 hx))

/-- The vertex itself indexes its outgoing edge. Cut exactly at the two
chosen sources; every other outgoing edge remains. -/
def cutSources (vs : List Vertex) (a b : Vertex) : List Vertex :=
  vs.filter fun x => x != a && x != b

def cutEdges (vs : List Vertex) (f : Vertex → Vertex) (a b : Vertex) : List Edge :=
  (cutSources vs a b).map fun x => (x, f x)

def cutComponents (vs : List Vertex) (f : Vertex → Vertex) (a b : Vertex) : Components :=
  (cutEdges vs f a b).foldl joinComponents (singletons vs)

private theorem cut_valid {vs : List Vertex} {f : Vertex → Vertex}
    (fValid : ∀ x ∈ vs, f x ∈ vs) {a b : Vertex} {e : Edge} (he : e ∈ cutEdges vs f a b) :
    e.1 ∈ vs ∧ e.2 ∈ vs := by
  obtain ⟨x, hX, rfl⟩ := List.mem_map.mp he
  have hx := (List.mem_filter.mp hX).1
  exact ⟨hx, fValid x hx⟩

private theorem cut_fold_partition (vs : List Vertex) (f : Vertex → Vertex) (a b : Vertex) :
    (cutComponents vs f a b).flatten.Perm vs := by
  simpa [cutComponents] using fold_flatten_perm (cutEdges vs f a b) (singletons vs)

private theorem cut_block_closed {vs : List Vertex} {f : Vertex → Vertex} {a b : Vertex}
    (nodup : vs.Nodup) (fValid : ∀ x ∈ vs, f x ∈ vs)
    {block : List Vertex} (hBlock : block ∈ cutComponents vs f a b) :
    ∀ e ∈ cutEdges vs f a b, e.1 ∈ block ↔ e.2 ∈ block := by
  intro e he
  have hn := (cut_fold_partition vs f a b).nodup_iff.mpr nodup
  have hPath : Connected (cutEdges vs f a b) e.1 e.2 := .edge he
  have ⟨hx, hy⟩ := cut_valid fValid he
  have together := (together_fold_iff_connected _ vs nodup (fun _ => cut_valid fValid) hx).2 hPath
  obtain ⟨c, hc, hFirst, hSecond⟩ := together
  constructor
  · intro hm
    have H := component_eq_of_mem _ hn hc hBlock hFirst hm
    exact H ▸ hSecond
  · intro hm
    have H := component_eq_of_mem _ hn hc hBlock hSecond hm
    exact H ▸ hFirst

/-- Two distinct cut-tail vertices are in distinct components of the cut graph.
A proof uses only the one-outgoing-edge property. If a connected block
contained both tails its edge count would be at most its vertex count minus two. -/
theorem cut_tails_separate {vs : List Vertex} {f : Vertex → Vertex} {a b : Vertex}
    (nodup : vs.Nodup) (fValid : ∀ x ∈ vs, f x ∈ vs) (ne : a ≠ b)
    {block : List Vertex} (hBlock : block ∈ cutComponents vs f a b) :
    ¬ (a ∈ block ∧ b ∈ block) := by
  rintro ⟨ha, hb⟩
  let es := cutEdges vs f a b
  let inside := es.filter fun e => block.contains e.1
  have hp := cut_fold_partition vs f a b
  have hBlockNodup : block.Nodup :=
    (List.sublist_flatten_of_mem hBlock).nodup (hp.nodup_iff.mpr nodup)
  have hClosed : ∀ e ∈ es, e.1 ∈ block ↔ e.2 ∈ block :=
    cut_block_closed nodup fValid hBlock
  have hValid (e : Edge) (he : e ∈ inside) : e.1 ∈ block ∧ e.2 ∈ block := by
    obtain ⟨he, h⟩ := List.mem_filter.mp he
    have hx : e.1 ∈ block := by simpa using h
    exact ⟨hx, (hClosed e he).1 hx⟩
  have hConn (x : Vertex) (hx : x ∈ block) (y : Vertex) (hy : y ∈ block) :
      Connected inside x y := by
    have hX := hp.mem_iff.mp (List.mem_flatten.mpr ⟨block, hBlock, hx⟩)
    have hxy := (together_fold_iff_connected _ vs nodup
      (fun _ => cut_valid fValid) hX).1 ⟨block, hBlock, hx, hy⟩
    exact connected_inside hClosed hxy hx
  have hBound := connected_graph_edge_bound block inside hBlockNodup hValid hConn
  let kept := (cutSources vs a b).filter block.contains
  have hLen : inside.length = kept.length := by
    simp only [inside, es, cutEdges, kept, List.filter_map, List.length_map, Function.comp_def]
  have hKeptNoDup : kept.Nodup := (nodup.filter _).filter _
  have hKept (v : Vertex) (hv : v ∈ kept) :
      v ≠ a ∧ v ≠ b ∧ v ∈ block := by
    obtain ⟨hS, hB⟩ := List.mem_filter.mp hv
    have h' := (List.mem_filter.mp hS).2
    simpa [and_assoc] using (show (v != a && v != b) = true ∧ block.contains v = true from ⟨h', hB⟩)
  have hNodes : (a :: b :: kept).Nodup := by
    simp only [List.nodup_cons]
    refine ⟨?_, ?_, hKeptNoDup⟩
    · intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · exact ne hm
      · exact (hKept a hm).1 rfl
    · intro hm
      exact (hKept b hm).2.1 rfl
  have hsub : a :: b :: kept ⊆ block := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact (hKept x hx).2.2
  have hl := hNodes.length_le_of_subset hsub
  simp at hl
  omega

private theorem kept_perm (vs : List Vertex) (a b : Vertex) (hn : vs.Nodup)
    (ha : a ∈ vs) (hb : b ∈ vs) (ne : a ≠ b) :
    (a :: b :: cutSources vs a b).Perm vs := by
  have hcut : (cutSources vs a b).Nodup := hn.filter _
  have aux {x : Vertex} (hx : x ∈ cutSources vs a b) : x ≠ a ∧ x ≠ b := by
    simpa using (List.mem_filter.mp hx).2
  have hnodup : (a :: b :: cutSources vs a b).Nodup := by
    simp only [List.nodup_cons]
    refine ⟨?_, ?_, hcut⟩
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact ne h
      · exact (aux h).1 rfl
    · intro h
      exact (aux h).2 rfl
  apply (List.perm_ext_iff_of_nodup hnodup hn).mpr
  intro x
  constructor
  · intro hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact (List.mem_filter.mp hx).1
  · intro hx
    by_cases h : x = a
    · exact List.mem_cons.mpr (.inl h)
    · apply List.mem_cons_of_mem
      by_cases h' : x = b
      · exact List.mem_cons.mpr (.inl h')
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx, by simp [h, h']⟩)

private theorem cut_block_balance {vs : List Vertex} {f : Vertex → Vertex} {a b : Vertex}
    (nodup : vs.Nodup) (maps : (vs.map f).Perm vs) (ha : a ∈ vs) (hb : b ∈ vs) (ne : a ≠ b)
    {block : List Vertex} (hBlock : block ∈ cutComponents vs f a b) :
    [a, b].countP block.contains = [f a, f b].countP block.contains := by
  have fValid (x : Vertex) (hx : x ∈ vs) : f x ∈ vs := maps.mem_iff.mp
    (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hc := cut_block_closed nodup fValid hBlock
  have hp := kept_perm vs a b nodup ha hb ne
  have sourceCount := hp.countP_eq block.contains
  have targetCount := ((hp.map f).trans maps).countP_eq block.contains
  have keptCount : (cutSources vs a b).countP (block.contains ∘ f) =
      (cutSources vs a b).countP block.contains := by
    apply List.countP_congr
    intro x hx
    have hm : (x, f x) ∈ cutEdges vs f a b := List.mem_map.mpr ⟨x, hx, rfl⟩
    simpa only [Function.comp_apply, List.contains_iff_mem] using (hc _ hm).symm
  change ([a,b] ++ cutSources vs a b).countP block.contains = _ at sourceCount
  change (([a,b] ++ cutSources vs a b).map f).countP block.contains = _ at targetCount
  rw [List.countP_append] at sourceCount
  simp only [List.map_append, List.countP_append, List.countP_map, keptCount] at targetCount
  change [a,b].countP block.contains = ([a,b].map f).countP block.contains
  rw [List.countP_map]
  omega

/-- Cutting two outgoing edges of a finite permutation produces two
distinct components incident to the cut. In each, a source is connected
to one of the two removed targets. -/
theorem cut_pairing {vs : List Vertex} {f : Vertex → Vertex} {a b : Vertex}
    (nodup : vs.Nodup) (maps : (vs.map f).Perm vs) (ha : a ∈ vs) (hb : b ∈ vs) (ne : a ≠ b) :
    let es := cutEdges vs f a b
    ¬ Connected es a b ∧
      ((Connected es a (f a) ∧ Connected es b (f b)) ∨
      (Connected es a (f b) ∧ Connected es b (f a))) := by
  let es := cutEdges vs f a b
  have fValid (x : Vertex) (hx : x ∈ vs) : f x ∈ vs := maps.mem_iff.mp
    (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hiff {x y : Vertex} (hx : x ∈ vs) :
      Together (cutComponents vs f a b) x y ↔ Connected es x y :=
    together_fold_iff_connected es vs nodup (fun _ => cut_valid fValid) hx
  have hp := cut_fold_partition vs f a b
  have hn := hp.nodup_iff.mpr nodup
  have hsep : ¬ Connected es a b := by
    intro h
    obtain ⟨block, hBlock, ha', hb'⟩ := (hiff ha).2 h
    exact cut_tails_separate nodup fValid ne hBlock ⟨ha', hb'⟩
  have some_target {block : List Vertex} (hBlock : block ∈ cutComponents vs f a b)
      (hm : a ∈ block ∨ b ∈ block) : f a ∈ block ∨ f b ∈ block := by
    have hpos : 0 < [a,b].countP block.contains := by
      apply List.countP_pos_iff.2
      rcases hm with hm | hm
      · exact ⟨a, by simp, by simpa using hm⟩
      · exact ⟨b, by simp, by simpa using hm⟩
    rw [cut_block_balance nodup maps ha hb ne hBlock] at hpos
    obtain ⟨x,hx,hxmem⟩ := List.countP_pos_iff.1 hpos
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inl (by simpa using hxmem)
    · exact .inr (by simpa using hxmem)
  obtain ⟨ca,hca,hAmem⟩ := List.mem_flatten.mp (hp.mem_iff.2 ha)
  obtain ⟨cb,hcb,hBmem⟩ := List.mem_flatten.mp (hp.mem_iff.2 hb)
  refine ⟨hsep, ?_⟩
  rcases some_target hca (.inl hAmem) with hA | hA <;>
    rcases some_target hcb (.inr hBmem) with hB | hB
  · have eq := component_eq_of_mem _ hn hca hcb hA hB
    exact (hsep ((hiff ha).1 ⟨cb,hcb,eq ▸ hAmem,hBmem⟩)).elim
  · exact .inl ⟨(hiff ha).1 ⟨ca,hca,hAmem,hA⟩, (hiff hb).1 ⟨cb,hcb,hBmem,hB⟩⟩
  · exact .inr ⟨(hiff ha).1 ⟨ca,hca,hAmem,hA⟩, (hiff hb).1 ⟨cb,hcb,hBmem,hB⟩⟩
  · have eq := component_eq_of_mem _ hn hca hcb hA hB
    exact (hsep ((hiff ha).1 ⟨cb,hcb,eq ▸ hAmem,hBmem⟩)).elim

private theorem transport {es fs : List Edge}
    (step : ∀ {a b}, (a,b) ∈ es → Connected fs a b)
    {x y : Vertex} (h : Connected es x y) : Connected fs x y := by
  induction h with
  | refl _ => exact .refl _
  | edge h => exact step h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extend {es : List Edge} {x y : Vertex} (fs : List Edge)
    (h : Connected es x y) : Connected (es ++ fs) x y :=
  transport (fun hm => .edge (List.mem_append_left _ hm)) h

private theorem reconnect {es : List Edge} {a b u v : Vertex}
    (ha : Connected es a u) (hb : Connected es b v) :
    (∀ x y, Connected (es ++ [(a,u),(b,v)]) x y ↔ Connected es x y) ∧
    (∀ x y, Connected (es ++ [(a,v),(b,u)]) x y ↔ Connected (es ++ [(a,b)]) x y) := by
  constructor
  · intro x y
    refine ⟨?_, extend _⟩
    apply transport
    intro x y hm
    rcases List.mem_append.mp hm with hm | hm
    · exact .edge hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he
      · cases he
        exact ha
      · cases he
        exact hb
  · intro x y
    constructor
    · apply transport
      intro x y hm
      rcases List.mem_append.mp hm with hm | hm
      · exact .edge (List.mem_append_left _ hm)
      · have step : Connected (es ++ [(a,b)]) a b :=
          .edge (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with he | he
        · cases he
          exact step.trans (extend _ hb)
        · cases he
          exact step.symm.trans (extend _ ha)
    · apply transport
      intro x y hm
      rcases List.mem_append.mp hm with hm | hm
      · exact .edge (List.mem_append_left _ hm)
      · have he := List.mem_singleton.mp hm
        cases he
        have step : Connected (es ++ [(a,v),(b,u)]) a v :=
          .edge (List.mem_append_right _ (List.mem_cons_self ..))
        exact step.trans (extend _ hb).symm

/-- After reversing which targets the two sources meet, one closure has
the same connectivity as the cut graph and the other joins exactly its two
distinct cut-tail components. -/
theorem swap_connectivity (vs : List Vertex) (f : Vertex → Vertex) (a b : Vertex)
    (nodup : vs.Nodup) (maps : (vs.map f).Perm vs) (ha : a ∈ vs) (hb : b ∈ vs) (ne : a ≠ b) :
    let es := cutEdges vs f a b
    let restored := es ++ [(a,f a),(b,f b)]
    let swapped := es ++ [(a,f b),(b,f a)]
    let merged := es ++ [(a,b)]
    ¬ Connected es a b ∧
      (((∀ x y, Connected restored x y ↔ Connected es x y) ∧
        (∀ x y, Connected swapped x y ↔ Connected merged x y)) ∨
       ((∀ x y, Connected swapped x y ↔ Connected es x y) ∧
        (∀ x y, Connected restored x y ↔ Connected merged x y))) := by
  obtain ⟨sep, pairing⟩ := cut_pairing nodup maps ha hb ne
  rcases pairing with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact ⟨sep, .inl (reconnect hA hB)⟩
  · exact ⟨sep, .inr (reconnect hA hB)⟩

private theorem length_le_of_together (left right : Components)
    (nl : left.flatten.Nodup)
    (hl : ∀ c ∈ left, c ≠ []) (rel : ∀ x y, Together left x y ↔ Together right x y) :
    left.length ≤ right.length := by
  classical
  have found (c : List Vertex) (hc : c ∈ left) :
      ∃ d ∈ right, ∃ v, v ∈ c ∧ v ∈ d := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hl c hc)
    obtain ⟨d, hd, hV, _⟩ := (rel v v).1 ⟨c, hc, hv, hv⟩
    exact ⟨d, hd, v, hv, hV⟩
  let image (c : List Vertex) : List Vertex :=
    if h : c ∈ left then (found c h).choose else []
  have image_mem {c : List Vertex} (hc : c ∈ left) :
      image c ∈ right ∧ ∃ v, v ∈ c ∧ v ∈ image c := by
    simp only [image, dite_eq_left hc]
    exact (found c hc).choose_spec
  have inj {c d : List Vertex} (hc : c ∈ left) (hd : d ∈ left)
      (e : image c = image d) : c = d := by
    obtain ⟨hci, u, hu, hui⟩ := image_mem hc
    obtain ⟨_, v, hv, hvi⟩ := image_mem hd
    have h : Together right u v := ⟨image c, hci, hui, e.symm ▸ hvi⟩
    have rel' : Together left u v := (rel u v).2 h
    obtain ⟨block, hblock, hu', hv'⟩ := rel'
    exact (component_eq_of_mem _ nl hc hblock hu hu').trans
      (component_eq_of_mem _ nl hblock hd hv' hv)
  have noDup : (left.map image).Nodup := by
    apply List.pairwise_map.mpr
    exact (blocks_nodup left nl hl).imp_of_mem
      (fun hx hy hne hEq => hne (inj hx hy hEq))
  have sub : left.map image ⊆ right := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    exact (image_mem hc).1
  simpa using noDup.length_le_of_subset sub

/-- Two duplicate-free component partitions have the same number of
blocks if they induce the same relation of belonging to a block. -/
theorem partition_length_congr (left right : Components)
    (nl : left.flatten.Nodup) (nr : right.flatten.Nodup)
    (hl : ∀ c ∈ left, c ≠ []) (hr : ∀ c ∈ right, c ≠ [])
    (rel : ∀ x y, Together left x y ↔ Together right x y) :
    left.length = right.length :=
  Nat.le_antisymm (length_le_of_together left right nl hl rel)
    (length_le_of_together right left nr hr (fun x y => (rel x y).symm))

theorem fold_flatten_vertices (vs : List Vertex) (edges : List Edge) :
    (edges.foldl joinComponents (singletons vs)).flatten.Perm vs := by
  simpa only [flatten_singletons] using fold_flatten_perm edges (singletons vs)

theorem flat_fold_nonempty (vs : List Vertex) (edges : List Edge)
    (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs) :
    ∀ c ∈ edges.foldl joinComponents (singletons vs), c ≠ [] := by
  apply fold_nonempty
  · intro l hl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
    simp
  · intro e he
    simpa using (valid e he).1

/-- Count components by running the same fold as the challenge. -/
def graphComponentCount (vs : List Vertex) (edges : List Edge) : Nat :=
  (edges.foldl joinComponents (singletons vs)).length

/-- Equivalent connectivity on a common vertex set gives the same
component membership relation in the two computed partitions. -/
theorem partition_together_congr (vs : List Vertex) (left right : List Edge)
    (nodup : vs.Nodup)
    (vl : ∀ e ∈ left, e.1 ∈ vs ∧ e.2 ∈ vs)
    (vr : ∀ e ∈ right, e.1 ∈ vs ∧ e.2 ∈ vs)
    (rel : ∀ x y, Connected left x y ↔ Connected right x y) :
    ∀ x y, Together (left.foldl joinComponents (singletons vs)) x y ↔
      Together (right.foldl joinComponents (singletons vs)) x y := by
  have pl := fold_flatten_vertices vs left
  have pr := fold_flatten_vertices vs right
  intro x y
  by_cases hx : x ∈ vs
  · exact (together_fold_iff_connected left vs nodup vl hx).trans
      ((rel x y).trans (together_fold_iff_connected right vs nodup vr hx).symm)
  · constructor <;> rintro ⟨c, hc, hxc, _⟩
    · exact (hx (pl.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hxc⟩))).elim
    · exact (hx (pr.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hxc⟩))).elim

/-- Equivalent connectivity relations on the same vertices give the same count. -/
theorem graphComponentCount_congr (vs : List Vertex) (left right : List Edge)
    (nodup : vs.Nodup)
    (vl : ∀ e ∈ left, e.1 ∈ vs ∧ e.2 ∈ vs)
    (vr : ∀ e ∈ right, e.1 ∈ vs ∧ e.2 ∈ vs)
    (rel : ∀ x y, Connected left x y ↔ Connected right x y) :
    graphComponentCount vs left = graphComponentCount vs right := by
  have pl := fold_flatten_vertices vs left
  have pr := fold_flatten_vertices vs right
  exact partition_length_congr _ _ (pl.nodup_iff.mpr nodup) (pr.nodup_iff.mpr nodup)
    (flat_fold_nonempty _ _ vl) (flat_fold_nonempty _ _ vr)
    (partition_together_congr vs left right nodup vl vr rel)

private theorem join_length_of_separate (cs : Components) (e : Edge)
    (nodup : cs.flatten.Nodup) (nonempty : ∀ c ∈ cs, c ≠ [])
    (ha : e.1 ∈ cs.flatten) (hb : e.2 ∈ cs.flatten) (sep : ¬Together cs e.1 e.2) :
    (joinComponents cs e).length + 1 = cs.length := by
  obtain ⟨a, hA, hua⟩ := List.mem_flatten.mp ha
  obtain ⟨b, hB, hub⟩ := List.mem_flatten.mp hb
  have hab : a ≠ b := by
    rintro rfl
    exact sep ⟨a, hA, hua, hub⟩
  have hsub : [a,b] ⊆ cs.filter (incident e) := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact List.mem_filter.mpr ⟨hA, (incident_iff e _).mpr (.inl hua)⟩
    · exact List.mem_filter.mpr ⟨hB, (incident_iff e _).mpr (.inr hub)⟩
  have twoNodup : [a,b].Nodup := by simp [hab]
  have atLeast := twoNodup.length_le_of_subset hsub
  have lengthSum := (List.filter_append_perm (incident e) cs).length_eq
  have lower := join_length_le cs e nodup nonempty ha hb
  rw [join_eq] at lower ⊢
  simp only [List.length_append] at lengthSum
  simp only [List.length_cons, List.length_nil] at lower atLeast ⊢
  omega

/-- Adding an edge between distinct components reduces the count by one. -/
theorem graphComponentCount_append_bridge (vs : List Vertex) (edges : List Edge) {a b : Vertex}
    (nodup : vs.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs)
    (ha : a ∈ vs) (hb : b ∈ vs) (sep : ¬Connected edges a b) :
    graphComponentCount vs (edges ++ [(a,b)]) + 1 = graphComponentCount vs edges := by
  unfold graphComponentCount
  rw [List.foldl_append]
  change (joinComponents (edges.foldl joinComponents (singletons vs)) (a,b)).length + 1 = _
  have hp := fold_flatten_vertices vs edges
  refine join_length_of_separate _ _ (hp.nodup_iff.mpr nodup) (flat_fold_nonempty _ _ valid)
    (hp.mem_iff.mpr ha) (hp.mem_iff.mpr hb) ?_
  exact fun h => sep ((together_fold_iff_connected _ _ nodup valid ha).mp h)

/-- Swapping two successors splits their cycle when the tails are connected
and merges their cycles when the tails are separate. -/
theorem swap_componentCount_classified (vs : List Vertex) (f : Vertex → Vertex) (a b : Vertex)
    (nodup : vs.Nodup) (maps : (vs.map f).Perm vs) (ha : a ∈ vs) (hb : b ∈ vs) (ne : a ≠ b) :
    let es := cutEdges vs f a b
    let restored := es ++ [(a,f a),(b,f b)]
    let swapped := es ++ [(a,f b),(b,f a)]
    (Connected restored a b ∧ graphComponentCount vs restored + 1 = graphComponentCount vs swapped) ∨
      (¬ Connected restored a b ∧ graphComponentCount vs swapped + 1 = graphComponentCount vs restored) := by
  let es := cutEdges vs f a b
  let restored := es ++ [(a,f a),(b,f b)]
  let swapped := es ++ [(a,f b),(b,f a)]
  let merged := es ++ [(a,b)]
  have fValid (x : Vertex) (hx : x ∈ vs) : f x ∈ vs := maps.mem_iff.mp
    (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have he (e : Edge) (h : e ∈ es) : e.1 ∈ vs ∧ e.2 ∈ vs := cut_valid fValid h
  have hr (e : Edge) (h : e ∈ restored) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    rcases List.mem_append.mp h with h | h
    · exact he e h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨ha, fValid _ ha⟩
      · exact ⟨hb, fValid _ hb⟩
  have hs (e : Edge) (h : e ∈ swapped) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    rcases List.mem_append.mp h with h | h
    · exact he e h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨ha, fValid _ hb⟩
      · exact ⟨hb, fValid _ ha⟩
  have hm (e : Edge) (h : e ∈ merged) : e.1 ∈ vs ∧ e.2 ∈ vs := by
    rcases List.mem_append.mp h with h | h
    · exact he e h
    · cases List.mem_singleton.mp h
      exact ⟨ha, hb⟩
  obtain ⟨sep, h⟩ := swap_connectivity vs f a b nodup maps ha hb ne
  have hbCount := graphComponentCount_append_bridge vs es nodup he ha hb sep
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have hR := graphComponentCount_congr vs restored es nodup hr he h1
    have hS := graphComponentCount_congr vs swapped merged nodup hs hm h2
    refine .inr ⟨fun path => sep ((h1 a b).mp path), ?_⟩
    rw [hR, hS]
    exact hbCount
  · have hS := graphComponentCount_congr vs swapped es nodup hs he h1
    have hR := graphComponentCount_congr vs restored merged nodup hr hm h2
    refine .inl ⟨(h2 a b).mpr (.edge (List.mem_append_right _ (by simp))), ?_⟩
    rw [hR, hS]
    exact hbCount

/-- The graph of a vertex permutation before and after a successor exchange
has component counts differing by exactly one. -/
theorem swap_componentCount (vs : List Vertex) (f : Vertex → Vertex) (a b : Vertex)
    (nodup : vs.Nodup) (maps : (vs.map f).Perm vs) (ha : a ∈ vs) (hb : b ∈ vs) (ne : a ≠ b) :
    let es := cutEdges vs f a b
    let restored := es ++ [(a,f a),(b,f b)]
    let swapped := es ++ [(a,f b),(b,f a)]
    graphComponentCount vs restored + 1 = graphComponentCount vs swapped ∨
      graphComponentCount vs swapped + 1 = graphComponentCount vs restored :=
  (swap_componentCount_classified vs f a b nodup maps ha hb ne).imp And.right And.right

/-- Restoring the two missing edges gives the graph of any map agreeing with
the old map on the uncut vertices. -/
theorem restore_edges_perm (vs : List Vertex) (f g : Vertex → Vertex) (a b : Vertex)
    (nodup : vs.Nodup) (ha : a ∈ vs) (hb : b ∈ vs) (ne : a ≠ b)
    (agree : ∀ x ∈ vs, x ≠ a → x ≠ b → f x = g x) :
    (cutEdges vs f a b ++ [(a,g a),(b,g b)]).Perm (vs.map fun x => (x,g x)) := by
  have hp := (kept_perm vs a b nodup ha hb ne).map (fun x => (x,g x))
  have hm : (cutSources vs a b).map (fun x => (x,f x)) =
      (cutSources vs a b).map (fun x => (x,g x)) := by
    apply List.map_congr_left
    intro x hx
    obtain ⟨hV, hNe⟩ := List.mem_filter.mp hx
    have hh : x ≠ a ∧ x ≠ b := by simpa using hNe
    simp [agree x hV hh.1 hh.2]
  unfold cutEdges
  rw [hm]
  exact List.perm_append_comm.trans (by simpa only [List.cons_append, List.nil_append,
    List.map_cons] using hp)

theorem graphComponentCount_perm (vs : List Vertex) {left right : List Edge}
    (nodup : vs.Nodup) (valid : ∀ e ∈ left, e.1 ∈ vs ∧ e.2 ∈ vs)
    (p : left.Perm right) :
    graphComponentCount vs left = graphComponentCount vs right := by
  refine graphComponentCount_congr vs left right nodup valid
    (fun e he => valid e (p.mem_iff.mpr he)) (fun _ _ => ?_)
  exact ⟨transport (fun h => .edge (p.mem_iff.mp h)),
    transport (fun h => .edge (p.mem_iff.mpr h))⟩

end Jones.DirectedCutComponents
