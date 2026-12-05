import Proofs.CutPermutation
import Proofs.GraphComponentProjection
import Proofs.ResolutionLabelDegree

/-!
# Component counts of reconnections

Contract each cut block to its unique tail, or to a representative if
the block is untouched. The quotient edges join only the tail vertices.
-/

namespace Jones.CutPermutation.CutGraph

open ComponentGraph DirectedCutComponents
open Khovanov.ResolutionLabelDegree (block_head_mem blocks_nodup_of_flatten)

private theorem join_append_inert (cs rest : Components) (e : Edge)
    (inert : ∀ c ∈ rest, (c.contains e.1 || c.contains e.2) = false) :
    joinComponents (cs ++ rest) e = joinComponents cs e ++ rest := by
  have picked : (rest.filter fun c => c.contains e.1 || c.contains e.2) = [] :=
    List.filter_eq_nil_iff.mpr (fun c hc h => by rw [inert c hc] at h; contradiction)
  have left : (rest.filter fun c => !(c.contains e.1 || c.contains e.2)) = rest :=
    List.filter_eq_self.mpr (fun c hc => by rw [inert c hc]; rfl)
  simp only [joinComponents, List.partition_eq_filter_filter, List.filter_append, Function.comp_def,
    picked, left, List.append_nil, List.cons_append]

private theorem append_isolated_count (vs rest : List Vertex) (edges : List Edge)
    (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs)
    (disjoint : ∀ x ∈ vs, x ∉ rest) :
    graphComponentCount (vs ++ rest) edges = graphComponentCount vs edges + rest.length := by
  have fold (es : List Edge) (cs : Components) (valid' : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) :
      es.foldl joinComponents (cs ++ singletons rest) = es.foldl joinComponents cs ++ singletons rest := by
    induction es generalizing cs with
    | nil => rfl
    | cons e es ih =>
      have ends := valid' e List.mem_cons_self
      have inert (c : List Vertex) (hc : c ∈ singletons rest) : (c.contains e.1 || c.contains e.2) = false := by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        have first : x ≠ e.1 := fun h => disjoint e.1 ends.1 (h ▸ hx)
        have second : x ≠ e.2 := fun h => disjoint e.2 ends.2 (h ▸ hx)
        simpa using And.intro (Ne.symm first) (Ne.symm second)
      simp only [List.foldl_cons, join_append_inert cs (singletons rest) e inert]
      exact ih _ (fun f hf => valid' f (List.mem_cons_of_mem _ hf))
  have partition := fold edges (singletons vs) valid
  unfold graphComponentCount singletons at partition ⊢
  rw [List.map_append, partition, List.length_append, List.length_map]

variable (g : CutGraph)

private theorem blocks_nonempty : ∀ c ∈ g.blocks, c ≠ [] :=
  flat_fold_nonempty _ _ (fun _ => g.edges_valid)

private def blockRep (c : List Vertex) : Vertex :=
  (c.find? g.tails.contains).getD (c.headD (0,0))

private theorem blockRep_mem {c : List Vertex} (hc : c ∈ g.blocks) : g.blockRep c ∈ c := by
  unfold blockRep
  cases found : c.find? g.tails.contains with
  | none => exact block_head_mem (g.blocks_nonempty c hc)
  | some a => exact List.mem_of_find?_eq_some found

private theorem blockRep_of_tail {c : List Vertex} (hc : c ∈ g.blocks) (a : g.Tail) (ha : a.val ∈ c) :
    g.blockRep c = a.val := by
  unfold blockRep
  cases found : c.find? g.tails.contains with
  | none =>
    have off := List.find?_eq_none.mp found a.val ha
    rw [List.contains_iff_mem.mpr a.property] at off
    contradiction
  | some t =>
    have tail : t ∈ g.tails := List.contains_iff_mem.mp (List.find?_some found)
    exact congrArg Subtype.val (g.eq_of_tails_in_block hc ⟨t,tail⟩ a (List.mem_of_find?_eq_some found) ha)

private def unchangedBlocks : Components := g.blocks.filter fun c => !(c.any g.tails.contains)

/-- One representative per untouched component of the cut graph. -/
def unchangedRepresentatives : List Vertex := g.unchangedBlocks.map fun c => c.headD (0,0)

private theorem unchanged_no_tail {c : List Vertex} (hc : c ∈ g.unchangedBlocks) :
    ∀ x ∈ c, x ∉ g.tails := by
  have off := (List.mem_filter.mp hc).2
  intro x hx ht
  have hit := List.any_eq_true.mpr ⟨x, hx, List.contains_iff_mem.mpr ht⟩
  rw [hit] at off
  contradiction

private theorem unchangedRep_eq_head {c : List Vertex} (hc : c ∈ g.unchangedBlocks) :
    g.blockRep c = c.headD (0,0) := by
  have absent : c.find? g.tails.contains = none := List.find?_eq_none.mpr fun x hx hit =>
    g.unchanged_no_tail hc x hx (List.contains_iff_mem.mp hit)
  simp [blockRep, absent]

private theorem unchangedRep_disjoint (x : Vertex) (hx : x ∈ g.tails) : x ∉ g.unchangedRepresentatives := by
  rintro h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  have valid := (List.mem_filter.mp hc).1
  exact g.unchanged_no_tail hc _ (block_head_mem (g.blocks_nonempty c valid)) hx

private theorem representatives_nodup : (g.tails ++ g.unchangedRepresentatives).Nodup := by
  refine List.nodup_append.mpr ⟨g.tails_nodup, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    have nd := blocks_nodup_of_flatten _ (g.blocks_flatten_perm.nodup_iff.mpr g.vertices_nodup) g.blocks_nonempty
    apply List.Pairwise.imp_of_mem _ (nd.filter _)
    intro a b ha hb different same
    have validA := (List.mem_filter.mp ha).1
    have validB := (List.mem_filter.mp hb).1
    exact different (g.block_eq validA validB (block_head_mem (g.blocks_nonempty a validA))
      (same ▸ block_head_mem (g.blocks_nonempty b validB)))
  · intro x hx y hy eq
    exact g.unchangedRep_disjoint x hx (eq.symm ▸ hy)

private theorem blockRep_valid {c : List Vertex} (hc : c ∈ g.blocks) :
    g.blockRep c ∈ g.tails ++ g.unchangedRepresentatives := by
  classical
  by_cases contains : ∃ t ∈ g.tails, t ∈ c
  · obtain ⟨t, ht, hm⟩ := contains
    rw [g.blockRep_of_tail hc ⟨t,ht⟩ hm]
    exact List.mem_append_left _ ht
  · have untouched : c ∈ g.unchangedBlocks := by
      apply List.mem_filter.mpr
      have off : c.any g.tails.contains = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨x,hx,ht⟩ := List.any_eq_true.mp h
        exact contains ⟨x,List.contains_iff_mem.mp ht,hx⟩
      exact ⟨hc, by simp [off]⟩
    rw [g.unchangedRep_eq_head untouched]
    exact List.mem_append_right _ (List.mem_map_of_mem untouched)

private noncomputable def contract (x : Vertex) : Vertex := by
  classical
  exact if h : x ∈ g.vertices then g.blockRep (g.block_of_vertex h).choose else x

private theorem contract_of_mem {x : Vertex} {c : List Vertex} (hc : c ∈ g.blocks) (hx : x ∈ c) :
    g.contract x = g.blockRep c := by
  classical
  have valid := g.block_valid hc hx
  unfold contract
  rw [dite_eq_left valid]
  have chosen := (g.block_of_vertex valid).choose_spec
  rw [g.block_eq chosen.1 hc chosen.2 hx]

private theorem contract_cut_path {x y : Vertex} (hx : x ∈ g.vertices) (path : Connected g.edges x y) :
    g.contract x = g.contract y := by
  obtain ⟨c, hc, a, b⟩ := (g.together_iff hx).mpr path
  rw [g.contract_of_mem hc a, g.contract_of_mem hc b]

private theorem contract_tail (a : g.Tail) : g.contract a.val = a.val := by
  obtain ⟨c, hc, ha⟩ := g.block_of_vertex (g.tail_vertex_valid a)
  rw [g.contract_of_mem hc ha, g.blockRep_of_tail hc a ha]

private theorem quotient_valid (sigma : g.Tail → g.Tail) {e : Edge} (he : e ∈ g.quotientEdges sigma) :
    e.1 ∈ g.tails ∧ e.2 ∈ g.tails := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
  exact ⟨t.property, (g.nextTail (sigma t)).property⟩

theorem completed_valid (sigma : g.Tail → g.Tail) {e : Edge} (he : e ∈ g.completedEdges sigma) :
    e.1 ∈ g.vertices ∧ e.2 ∈ g.vertices := by
  rcases List.mem_append.mp he with cut | bridge
  · exact g.edges_valid cut
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp bridge
    exact ⟨g.tail_vertex_valid t, g.successor_valid (g.tail_vertex_valid (sigma t))⟩

/-- The quotient on cut tails counts exactly the circles that changed
or met a cut. Untouched components contribute the same additive term
for every reconnection. -/
theorem completed_count_eq_quotient_add (sigma : g.Tail → g.Tail) :
    graphComponentCount g.vertices (g.completedEdges sigma) =
      graphComponentCount g.tails (g.quotientEdges sigma) + g.unchangedRepresentatives.length := by
  let representatives := g.tails ++ g.unchangedRepresentatives
  have projection : graphComponentCount g.vertices (g.completedEdges sigma) =
      graphComponentCount representatives (g.quotientEdges sigma) := by
    have targetValid (e : Edge) (he : e ∈ g.quotientEdges sigma) : e.1 ∈ representatives ∧ e.2 ∈ representatives := by
      obtain ⟨u,v⟩ := g.quotient_valid sigma he
      exact ⟨List.mem_append_left _ u, List.mem_append_left _ v⟩
    apply graphComponentCount_eq_of_projection _ _ _ _ g.vertices_nodup g.representatives_nodup
      (fun _ => g.completed_valid sigma) targetValid g.contract
    · intro x hx
      obtain ⟨c, hc, inC⟩ := g.block_of_vertex hx
      rw [g.contract_of_mem hc inC]
      exact g.blockRep_valid hc
    · intro y hy
      rcases List.mem_append.mp hy with tail | rest
      · exact ⟨y, g.tails_valid tail, g.contract_tail ⟨y,tail⟩⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp rest
        have valid := (List.mem_filter.mp hc).1
        have head := block_head_mem (g.blocks_nonempty c valid)
        exact ⟨_, g.block_valid valid head, (g.contract_of_mem valid head).trans (g.unchangedRep_eq_head hc)⟩
    · intro x hx y hy same
      obtain ⟨a, ha, inA⟩ := g.block_of_vertex hx
      obtain ⟨b, hb, inB⟩ := g.block_of_vertex hy
      rw [g.contract_of_mem ha inA, g.contract_of_mem hb inB] at same
      have eq := g.block_eq ha hb (g.blockRep_mem ha) (same ▸ g.blockRep_mem hb)
      exact g.lift_cut_path sigma ((g.together_iff hx).mp ⟨a, ha, inA, eq.symm ▸ inB⟩)
    · intro e he
      rcases List.mem_append.mp he with cut | bridge
      · rw [g.contract_cut_path (g.edges_valid cut).1 (.edge cut)]
        exact .refl _
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp bridge
        have next := g.nextTail_spec (sigma t)
        rw [g.contract_tail t, g.contract_cut_path (g.successor_valid (g.tail_vertex_valid (sigma t))) next,
          g.contract_tail (g.nextTail (sigma t))]
        exact .edge (List.mem_map_of_mem (List.mem_attach _ _))
    · intro e he
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
      let next := g.nextTail (sigma t)
      exact ⟨t.val, g.tail_vertex_valid t, next.val, g.tail_vertex_valid next,
        g.contract_tail t, g.contract_tail next, (g.connected_iff_quotient sigma t next).mpr (.edge he)⟩
  exact projection.trans (append_isolated_count g.tails g.unchangedRepresentatives _
    (fun _ => g.quotient_valid sigma) g.unchangedRep_disjoint)

private theorem quotient_component_subset_of_involution (sigma : g.Tail → g.Tail)
    (involutive : ∀ a, g.nextTail (sigma (g.nextTail (sigma a))) = a)
    (a : g.Tail) {y : Vertex} (path : Connected (g.quotientEdges sigma) a.val y) :
    y ∈ [a.val, (g.nextTail (sigma a)).val] := by
  let step (t : g.Tail) := g.nextTail (sigma t)
  let pair := [a.val, (step a).val]
  have pair_mem (t : g.Tail) : t.val ∈ pair ↔ t = a ∨ t = step a := by
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff]
  have closed (e : Edge) (he : e ∈ g.quotientEdges sigma) : e.1 ∈ pair ↔ e.2 ∈ pair := by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he
    change t.val ∈ pair ↔ (step t).val ∈ pair
    rw [pair_mem, pair_mem]
    constructor
    · rintro (rfl | rfl)
      · exact .inr rfl
      · exact .inl (involutive a)
    · intro h
      have twice : step (step t) = t := involutive t
      rcases h with left | right
      · exact .inr (twice.symm.trans (congrArg step left))
      · exact .inl (twice.symm.trans ((congrArg step right).trans (involutive a)))
  have invariant {x z : Vertex} (connected : Connected (g.quotientEdges sigma) x z) : x ∈ pair ↔ z ∈ pair := by
    induction connected with
    | refl => exact Iff.rfl
    | edge h => exact closed _ h
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
  exact (invariant path).mp List.mem_cons_self

/-- A fixed-point-free involution on cut tails gives one component
for each pair of tails. -/
theorem twice_quotient_count_of_involution (sigma : g.Tail → g.Tail)
    (involutive : ∀ a, g.nextTail (sigma (g.nextTail (sigma a))) = a)
    (noFixed : ∀ a, g.nextTail (sigma a) ≠ a) :
    2 * graphComponentCount g.tails (g.quotientEdges sigma) = g.tails.length := by
  let edges := g.quotientEdges sigma
  let cs := edges.foldl joinComponents (singletons g.tails)
  have flat := fold_flatten_vertices g.tails edges
  have nodup := flat.nodup_iff.mpr g.tails_nodup
  have valid (e : Edge) (he : e ∈ edges) := g.quotient_valid sigma he
  have nonempty := flat_fold_nonempty _ _ valid
  have lengths (c : List Vertex) (hc : c ∈ cs) : c.length = 2 := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (nonempty c hc)
    have tail (y : Vertex) (hy : y ∈ c) : y ∈ g.tails :=
      flat.mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, hy⟩)
    let a : g.Tail := ⟨x, tail x hx⟩
    let b := g.nextTail (sigma a)
    have step : Connected edges a.val b.val := .edge (List.mem_map_of_mem (List.mem_attach _ a))
    have findBlock (y : Vertex) : Together cs a.val y ↔ Connected edges a.val y :=
      together_fold_iff_connected edges g.tails g.tails_nodup valid a.property
    obtain ⟨d, hd, inD, inB⟩ := (findBlock b.val).mpr step
    have dc := component_eq_of_mem _ nodup hd hc inD hx
    have inC : b.val ∈ c := dc ▸ inB
    have different : x ≠ b.val := fun h => noFixed a (Subtype.ext h.symm)
    have exactPair : c.Perm [x,b.val] := by
      apply (List.perm_ext_iff_of_nodup ((List.sublist_flatten_of_mem hc).nodup nodup)
        (by simp [different])).mpr
      intro y
      constructor
      · intro hy
        exact g.quotient_component_subset_of_involution sigma involutive a ((findBlock y).mp ⟨c,hc,hx,hy⟩)
      · intro hy
        rcases List.mem_cons.mp hy with rfl | only
        · exact hx
        · exact List.mem_singleton.mp only ▸ inC
    exact exactPair.length_eq
  have mapped : cs.map List.length = cs.map (fun _ => 2) := List.map_congr_left lengths
  have size := flat.length_eq
  change cs.flatten.length = g.tails.length at size
  rw [List.length_flatten, mapped, List.map_const', List.sum_replicate_nat] at size
  change 2 * cs.length = _
  omega

/-- For two affected cycles, a pairing that reverses their cyclic
orders yields one component per paired cut. The separation hypothesis
says paired tails belong to different circuits before reconnection. -/
theorem parallel_count_of_reversed_nextTail (mate : g.Tail → g.Tail)
    (pairing : ∀ a, mate (mate a) = a)
    (reversed : ∀ a, g.nextTail (mate (g.nextTail a)) = mate a)
    (separate : ∀ a, ¬ Connected (g.quotientEdges id) a.val (mate a).val)
    (two : graphComponentCount g.tails (g.quotientEdges id) = 2) :
    graphComponentCount g.vertices (g.completedEdges mate) + 2 =
      graphComponentCount g.vertices (g.completedEdges id) + g.tails.length / 2 := by
  have involutive (a : g.Tail) : g.nextTail (mate (g.nextTail (mate a))) = a :=
    (reversed (mate a)).trans (pairing a)
  have noFixed (a : g.Tail) : g.nextTail (mate a) ≠ a := by
    intro same
    have original : Connected (g.quotientEdges id) (mate a).val (g.nextTail (mate a)).val :=
      .edge (List.mem_map_of_mem (List.mem_attach _ _))
    exact separate a (same ▸ original).symm
  have count := g.twice_quotient_count_of_involution mate involutive noFixed
  rw [g.completed_count_eq_quotient_add, g.completed_count_eq_quotient_add, two]
  omega

end Jones.CutPermutation.CutGraph
