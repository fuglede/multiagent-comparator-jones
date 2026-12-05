import Proofs.DirectedCutComponents

/-!
# Cutting an arbitrary collection of edges of a finite permutation

Cutting one outgoing edge at each chosen vertex leaves paths and cycles.
Each component incident to the cut contains exactly one cut tail and the
head from exactly one cut edge. Index the cut paths by their tails.
-/

namespace Jones.CutPermutation

open ComponentGraph DirectedCutComponents

structure CutGraph where
  vertices : List Vertex
  successor : Vertex → Vertex
  tails : List Vertex
  vertices_nodup : vertices.Nodup
  tails_nodup : tails.Nodup
  tails_valid : tails ⊆ vertices
  permutes : (vertices.map successor).Perm vertices

namespace CutGraph

variable (g : CutGraph)

def kept : List Vertex :=
  g.vertices.filter fun x => !g.tails.contains x

def edges : List Edge :=
  g.kept.map fun x => (x, g.successor x)

def blocks : Components :=
  g.edges.foldl joinComponents (singletons g.vertices)

theorem mem_kept {x : Vertex} : x ∈ g.kept ↔ x ∈ g.vertices ∧ x ∉ g.tails := by
  simp [kept]

theorem successor_valid {x : Vertex} (hx : x ∈ g.vertices) :
    g.successor x ∈ g.vertices :=
  g.permutes.mem_iff.mp (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem edges_valid {e : Edge} (he : e ∈ g.edges) :
    e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hx' := (g.mem_kept.mp hx).1
  exact ⟨hx', g.successor_valid hx'⟩

theorem blocks_flatten_perm : g.blocks.flatten.Perm g.vertices := by
  simpa only [blocks, flatten_singletons] using
    fold_flatten_perm g.edges (singletons g.vertices)

theorem block_valid {block : List Vertex} (hb : block ∈ g.blocks) :
    block ⊆ g.vertices :=
  fun _ h => g.blocks_flatten_perm.mem_iff.mp (List.mem_flatten.mpr ⟨block, hb, h⟩)

theorem block_nodup {block : List Vertex} (hb : block ∈ g.blocks) : block.Nodup :=
  (List.sublist_flatten_of_mem hb).nodup
    (g.blocks_flatten_perm.nodup_iff.mpr g.vertices_nodup)

theorem together_iff {x y : Vertex} (hx : x ∈ g.vertices) :
    Together g.blocks x y ↔ Connected g.edges x y :=
  together_fold_iff_connected _ _ g.vertices_nodup (fun _ => g.edges_valid) hx

theorem block_of_vertex {x : Vertex} (hx : x ∈ g.vertices) :
    ∃ b ∈ g.blocks, x ∈ b :=
  List.mem_flatten.mp (g.blocks_flatten_perm.mem_iff.mpr hx)

theorem block_eq {x : Vertex} {a b : List Vertex}
    (ha : a ∈ g.blocks) (hb : b ∈ g.blocks) (hxa : x ∈ a) (hxb : x ∈ b) : a = b :=
  component_eq_of_mem g.blocks (g.blocks_flatten_perm.nodup_iff.mpr g.vertices_nodup)
    ha hb hxa hxb

theorem block_closed {block : List Vertex} (hBlock : block ∈ g.blocks)
    {e : Edge} (he : e ∈ g.edges) :
    e.1 ∈ block ↔ e.2 ∈ block := by
  have together := (g.together_iff (g.edges_valid he).1).2 (Connected.edge he)
  obtain ⟨c, hc, hFirst, hSecond⟩ := together
  constructor
  · intro hm
    exact (g.block_eq hc hBlock hFirst hm) ▸ hSecond
  · intro hm
    exact (g.block_eq hc hBlock hSecond hm) ▸ hFirst

private theorem path_mem_iff {edges : List Edge} {block : List Vertex}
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
  | symm h ih => exact (ih ((path_mem_iff closed h).2 hx)).symm
  | trans h _ ih₁ ih₂ => exact (ih₁ hx).trans (ih₂ ((path_mem_iff closed h).1 hx))

/-- A component cannot contain two cut tails: on the vertices of that
component the outgoing edge count would then be too small for connectivity. -/
theorem tails_in_block_le_one {block : List Vertex} (hb : block ∈ g.blocks) :
    (block.filter g.tails.contains).length ≤ 1 := by
  let inside := g.edges.filter fun e => block.contains e.1
  have closed (e : Edge) (he : e ∈ g.edges) := g.block_closed hb he
  have valid (e : Edge) (he : e ∈ inside) : e.1 ∈ block ∧ e.2 ∈ block := by
    obtain ⟨he, h⟩ := List.mem_filter.mp he
    have hm : e.1 ∈ block := by simpa using h
    exact ⟨hm, (closed e he).1 hm⟩
  have conn (x : Vertex) (hx : x ∈ block) (y : Vertex) (hy : y ∈ block) :
      Connected inside x y :=
    connected_inside closed ((g.together_iff (g.block_valid hb hx)).1 ⟨block, hb, hx, hy⟩) hx
  have bound := connected_graph_edge_bound block inside (g.block_nodup hb) valid conn
  have length_inside : inside.length = (g.kept.filter block.contains).length := by
    simp only [inside, edges, List.filter_map, List.length_map, Function.comp_def]
  have nodupL : (g.kept.filter block.contains).Nodup :=
    (g.vertices_nodup.filter _).filter _
  have nodupR : (block.filter fun x => !g.tails.contains x).Nodup :=
    (g.block_nodup hb).filter _
  have same : (g.kept.filter block.contains).Perm (block.filter fun x => !g.tails.contains x) := by
    apply (List.perm_ext_iff_of_nodup nodupL nodupR).2
    intro x
    simp only [List.mem_filter, g.mem_kept, List.contains_iff_mem]
    exact ⟨fun ⟨⟨_, hh⟩, hm⟩ => ⟨hm, by simpa using hh⟩,
      fun ⟨hm, hh⟩ => ⟨⟨g.block_valid hb hm, by simpa using hh⟩, hm⟩⟩

  have sum := (List.filter_append_perm g.tails.contains block).length_eq
  simp only [List.length_append] at sum
  rw [length_inside, same.length_eq] at bound
  omega

private theorem tails_kept_perm : (g.tails ++ g.kept).Perm g.vertices := by
  have hn : (g.tails ++ g.kept).Nodup := List.nodup_append.2
    ⟨g.tails_nodup, g.vertices_nodup.filter _,
      fun a ha b hb he => (g.mem_kept.mp hb).2 (he ▸ ha)⟩
  apply (List.perm_ext_iff_of_nodup hn g.vertices_nodup).2
  intro x
  simp only [List.mem_append, g.mem_kept]
  exact ⟨fun h => h.elim (fun h => g.tails_valid h) (fun h => h.1),
    fun hv => by
      by_cases ht : x ∈ g.tails
      · exact .inl ht
      · exact .inr ⟨hv, ht⟩⟩

/-- Each cut component has just as many cut tails as cut heads. The outgoing
and incoming counts for all vertices agree by the permutation hypothesis,
and the uncut contribution is the same at each end of an edge. -/
theorem block_cut_balance {block : List Vertex} (hb : block ∈ g.blocks) :
    (g.tails.filter block.contains).length =
      (g.tails.filter fun x => block.contains (g.successor x)).length := by
  have sourceCount := g.tails_kept_perm.countP_eq block.contains
  have targetCount := ((g.tails_kept_perm.map g.successor).trans g.permutes).countP_eq block.contains
  have keptCount : g.kept.countP (block.contains ∘ g.successor) = g.kept.countP block.contains := by
    apply List.countP_congr
    intro x hx
    have hm : (x, g.successor x) ∈ g.edges := List.mem_map.mpr ⟨x, hx, rfl⟩
    simpa only [Function.comp_apply, List.contains_iff_mem] using (g.block_closed hb hm).symm
  simp only [List.countP_append] at sourceCount
  simp only [List.map_append, List.countP_append, List.countP_map, keptCount] at targetCount
  simp only [← List.countP_eq_length_filter]
  exact Nat.add_right_cancel (sourceCount.trans targetCount.symm)

theorem has_cut_tail_iff_has_cut_head {block : List Vertex} (hb : block ∈ g.blocks) :
    (∃ x ∈ g.tails, x ∈ block) ↔ (∃ x ∈ g.tails, g.successor x ∈ block) := by
  have balance := g.block_cut_balance hb
  simp only [← List.countP_eq_length_filter] at balance
  have h := (congrArg (fun x : Nat => 0 < x) balance).to_iff
  simpa only [List.countP_pos_iff, List.contains_iff_mem] using h

/-- The sublist of cut edges whose heads are in a fixed cut component
has length at most one. -/
theorem cut_heads_in_block_le_one {block : List Vertex} (hb : block ∈ g.blocks) :
    (g.tails.filter fun x => block.contains (g.successor x)).length ≤ 1 := by
  rw [← g.block_cut_balance hb]
  have sub : g.tails.filter block.contains ⊆ block.filter g.tails.contains := by
    intro x hx
    simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
    exact hx.symm
  have hn : (g.tails.filter block.contains).Nodup := g.tails_nodup.filter _
  exact Nat.le_trans (hn.length_le_of_subset sub) (g.tails_in_block_le_one hb)

/-- Index the paths incident to the cut by the vertex missing an outgoing
edge. A cut head is indexed by the tail of its removed edge. -/
abbrev Tail (g : CutGraph) := {v : Vertex // v ∈ g.tails}

private theorem eq_of_mem_of_length_le_one {α : Type} {xs : List α} {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (hl : xs.length ≤ 1) : x = y := by
  have npos := List.length_pos_of_mem hx
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
  exact (List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm

theorem eq_of_tails_in_block {block : List Vertex} (hb : block ∈ g.blocks)
    (a b : g.Tail) (ha : a.val ∈ block) (hd : b.val ∈ block) : a = b := by
  apply Subtype.ext
  exact eq_of_mem_of_length_le_one
    (List.mem_filter.mpr ⟨ha, by simpa using a.property⟩)
    (List.mem_filter.mpr ⟨hd, by simpa using b.property⟩)
    (g.tails_in_block_le_one hb)

theorem eq_of_heads_in_block {block : List Vertex} (hb : block ∈ g.blocks)
    (a b : g.Tail) (ha : g.successor a.val ∈ block) (hd : g.successor b.val ∈ block) :
    a = b := by
  apply Subtype.ext
  exact eq_of_mem_of_length_le_one
    (List.mem_filter.mpr ⟨a.property, by simpa using ha⟩)
    (List.mem_filter.mpr ⟨b.property, by simpa using hd⟩)
    (g.cut_heads_in_block_le_one hb)

theorem tail_vertex_valid (a : g.Tail) : a.val ∈ g.vertices :=
  g.tails_valid a.property

theorem eq_of_connected_tails (a b : g.Tail) (h : Connected g.edges a.val b.val) : a = b := by
  obtain ⟨block, hb, ha, hd⟩ := (g.together_iff (g.tail_vertex_valid a)).2 h
  exact g.eq_of_tails_in_block hb a b ha hd

theorem eq_of_connected_heads (a b : g.Tail)
    (h : Connected g.edges (g.successor a.val) (g.successor b.val)) : a = b := by
  obtain ⟨block, hb, ha, hd⟩ := (g.together_iff (g.successor_valid (g.tail_vertex_valid a))).2 h
  exact g.eq_of_heads_in_block hb a b ha hd

private theorem next_exists (a : g.Tail) :
    ∃ b : g.Tail, Connected g.edges (g.successor a.val) b.val := by
  have ha := g.successor_valid (g.tail_vertex_valid a)
  obtain ⟨block, hb, hm⟩ := g.block_of_vertex ha
  have heads : ∃ x ∈ g.tails, g.successor x ∈ block := ⟨a.val, a.property, hm⟩
  obtain ⟨b, ht, ht'⟩ := (g.has_cut_tail_iff_has_cut_head hb).2 heads
  exact ⟨⟨b, ht⟩, (g.together_iff ha).1 ⟨block, hb, hm, ht'⟩⟩

private theorem previous_exists (b : g.Tail) :
    ∃ a : g.Tail, Connected g.edges (g.successor a.val) b.val := by
  have hb := g.tail_vertex_valid b
  obtain ⟨block, hblock, hm⟩ := g.block_of_vertex hb
  have tails : ∃ x ∈ g.tails, x ∈ block := ⟨b.val, b.property, hm⟩
  obtain ⟨a, ha, ha'⟩ := (g.has_cut_tail_iff_has_cut_head hblock).1 tails
  exact ⟨⟨a, ha⟩, ((g.together_iff hb).1 ⟨block, hblock, hm, ha'⟩).symm⟩

/-- Follow the path from the old head of a cut edge to its terminal tail. -/
noncomputable def nextTail (a : g.Tail) : g.Tail :=
  (g.next_exists a).choose

noncomputable def previousTail (b : g.Tail) : g.Tail :=
  (g.previous_exists b).choose

theorem nextTail_spec (a : g.Tail) :
    Connected g.edges (g.successor a.val) (g.nextTail a).val :=
  (g.next_exists a).choose_spec

theorem previousTail_spec (b : g.Tail) :
    Connected g.edges (g.successor (g.previousTail b).val) b.val :=
  (g.previous_exists b).choose_spec

theorem previousTail_nextTail (a : g.Tail) : g.previousTail (g.nextTail a) = a :=
  g.eq_of_connected_heads _ _ ((g.previousTail_spec _).trans (g.nextTail_spec a).symm)

theorem nextTail_previousTail (b : g.Tail) : g.nextTail (g.previousTail b) = b :=
  g.eq_of_connected_tails _ _ ((g.nextTail_spec _).symm.trans (g.previousTail_spec b))

/-- The bijection on cut paths induced by the original successor map. -/
theorem nextTail_bijective :
    (∀ a b, g.nextTail a = g.nextTail b → a = b) ∧
      ∀ b, ∃ a, g.nextTail a = b :=
  ⟨fun _ _ h => (g.previousTail_nextTail _).symm.trans
      ((congrArg g.previousTail h).trans (g.previousTail_nextTail _)),
    fun b => ⟨g.previousTail b, g.nextTail_previousTail b⟩⟩

/-- Reconnect each outgoing cut edge to the old head selected by `sigma`. -/
def completedEdges (sigma : g.Tail → g.Tail) : List Edge :=
  g.edges ++ g.tails.attach.map (fun a => (a.val, g.successor (sigma a).val))

/-- Project the same reconnection to the cut tails. -/
noncomputable def quotientEdges (sigma : g.Tail → g.Tail) : List Edge :=
  g.tails.attach.map (fun a => (a.val, (g.nextTail (sigma a)).val))

private theorem transport {es fs : List Edge}
    (step : ∀ {a b}, (a,b) ∈ es → Connected fs a b)
    {x y : Vertex} (h : Connected es x y) : Connected fs x y := by
  induction h with
  | refl _ => exact .refl _
  | edge h => exact step h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem lift_cut_path (sigma : g.Tail → g.Tail) {x y : Vertex}
    (h : Connected g.edges x y) : Connected (g.completedEdges sigma) x y :=
  transport (fun he => .edge (List.mem_append_left _ he)) h

private theorem reconnect_edge (sigma : g.Tail → g.Tail) (a : g.Tail) :
    Connected (g.completedEdges sigma) a.val (g.successor (sigma a).val) :=
  .edge (List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_attach _ _, rfl⟩))

private theorem lift_quotient (sigma : g.Tail → g.Tail)
    {x y : Vertex} (h : Connected (g.quotientEdges sigma) x y) :
    Connected (g.completedEdges sigma) x y := by
  apply transport _ h
  intro u v huv
  obtain ⟨a, _, he⟩ := List.mem_map.mp huv
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩
  exact (g.reconnect_edge sigma a).trans (g.lift_cut_path sigma (g.nextTail_spec (sigma a)))

private def HasTail (v : Vertex) : Prop :=
  ∃ a : g.Tail, Connected g.edges v a.val

private theorem hasTail_congr {x y : Vertex} (h : Connected g.edges x y) :
    g.HasTail x ↔ g.HasTail y :=
  ⟨fun htail => ⟨htail.choose, h.symm.trans htail.choose_spec⟩,
    fun htail => ⟨htail.choose, h.trans htail.choose_spec⟩⟩

private noncomputable def project (v : Vertex) : Vertex := by
  classical
  exact if h : g.HasTail v then h.choose.val else (0,0)

private theorem project_eq {x : Vertex} (a : g.Tail) (h : Connected g.edges x a.val) :
    g.project x = a.val := by
  have hTail : g.HasTail x := ⟨a, h⟩
  unfold project
  rw [dite_eq_left hTail]
  exact congrArg Subtype.val
    (g.eq_of_connected_tails _ _ (hTail.choose_spec.symm.trans h))

private theorem project_eq_of_cut_path {x y : Vertex} (h : Connected g.edges x y) :
    g.project x = g.project y := by
  classical
  by_cases hx : g.HasTail x
  · rw [g.project_eq hx.choose hx.choose_spec,
      g.project_eq hx.choose (h.symm.trans hx.choose_spec)]
  · have hy : ¬g.HasTail y := fun hy => hx ((g.hasTail_congr h).2 hy)
    simp [project, hx, hy]

private theorem project_closure (sigma : g.Tail → g.Tail) {x y : Vertex}
    (h : Connected (g.completedEdges sigma) x y) :
    Connected (g.quotientEdges sigma) (g.project x) (g.project y) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | edge he =>
    rcases List.mem_append.mp he with he | he
    · rw [g.project_eq_of_cut_path (.edge he)]
      exact .refl _
    · obtain ⟨a, _, heq⟩ := List.mem_map.mp he
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rw [g.project_eq a (.refl _), g.project_eq (g.nextTail (sigma a)) (g.nextTail_spec (sigma a))]
      exact .edge (List.mem_map.mpr ⟨a, List.mem_attach _ _, rfl⟩)

/-- The components of the reconnected graph meeting cut tails are read
off from the permutation of the cut tails alone. -/
theorem connected_iff_quotient (sigma : g.Tail → g.Tail) (a b : g.Tail) :
    Connected (g.completedEdges sigma) a.val b.val ↔
      Connected (g.quotientEdges sigma) a.val b.val := by
  refine ⟨fun h => ?_, g.lift_quotient sigma⟩
  have he := g.project_closure sigma h
  simpa only [g.project_eq a (.refl _), g.project_eq b (.refl _)] using he

/-- An actual successor map that agrees away from the cuts and reconnects
according to sigma has precisely the completed edge list up to ordering. -/
theorem completedEdges_perm (sigma : g.Tail → g.Tail) (f : Vertex → Vertex)
    (inside : ∀ a : g.Tail, f a.val = g.successor (sigma a).val)
    (outside : ∀ v ∈ g.kept, f v = g.successor v) :
    (g.completedEdges sigma).Perm (g.vertices.map fun v => (v,f v)) := by
  have kept_eq : g.edges = g.kept.map (fun v => (v,f v)) := by
    unfold edges
    apply List.map_congr_left
    intro v hv
    rw [outside v hv]
  have tails_eq :
      (g.tails.attach.map (fun a => (a.val, g.successor (sigma a).val))) =
        (g.tails.map (fun v => (v,f v))) := by
    calc
      _ = g.tails.attach.map (fun a => (a.val, f a.val)) := by
        apply List.map_congr_left
        intro a _
        rw [inside a]
      _ = _ := List.attach_map_val (l := g.tails) (f := fun v => (v, f v))

  unfold completedEdges
  rw [kept_eq, tails_eq]
  exact List.perm_append_comm.trans
    (by simpa only [List.map_append] using (g.tails_kept_perm.map (fun v => (v,f v))))

/-- A component disjoint from the cut is unchanged by any reconnection. -/
theorem unaffected (sigma : g.Tail → g.Tail) {x y : Vertex}
    (outside : ∀ a : g.Tail, ¬Connected g.edges x a.val)
    (h : Connected (g.completedEdges sigma) x y) : Connected g.edges x y := by
  have unchanged {v w : Vertex} (hc : Connected (g.completedEdges sigma) v w) :
      g.HasTail v ↔ g.HasTail w := by
    induction hc with
    | refl _ => exact Iff.rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | edge he =>
      rcases List.mem_append.mp he with he | he
      · exact g.hasTail_congr (.edge he)
      · obtain ⟨a, _, hE⟩ := List.mem_map.mp he
        simp only [Prod.mk.injEq] at hE
        rcases hE with ⟨rfl, rfl⟩
        exact ⟨fun _ => ⟨g.nextTail (sigma a), g.nextTail_spec (sigma a)⟩,
          fun _ => ⟨a, .refl _⟩⟩
  have hNot : ¬g.HasTail x := fun ht => outside ht.choose ht.choose_spec
  clear outside
  induction h with
  | refl _ => exact .refl _
  | symm h ih => exact (ih (fun ht => hNot ((unchanged h).1 ht))).symm
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ hNot).trans (ih₂ (fun ht => hNot ((unchanged h₁).2 ht)))
  | edge he =>
    rcases List.mem_append.mp he with he | he
    · exact .edge he
    · obtain ⟨a, _, heq⟩ := List.mem_map.mp he
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact (hNot ⟨a, .refl _⟩).elim

end CutGraph

end Jones.CutPermutation
