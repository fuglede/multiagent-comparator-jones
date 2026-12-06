import Proofs.SmoothingLoopSides
import Proofs.DisjointGraphCount
import Proofs.DisjointComponentCounts

/-! Count two-side switches using the circle labels of individual splits. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph ResolutionComponents DirectedCutComponents

private def signatureRoot (vertices : List Vertex) (key : Vertex → List Vertex) (x : Vertex) : Vertex :=
  (vertices.find? (fun y => key y == key x)).getD x

private theorem signatureRoot_valid {vertices : List Vertex} {key : Vertex → List Vertex} {x : Vertex}
    (hx : x ∈ vertices) : signatureRoot vertices key x ∈ vertices := by
  unfold signatureRoot
  cases found : vertices.find? (fun y => key y == key x) with
  | none => exact hx
  | some root => exact List.mem_of_find?_eq_some found

private theorem signatureRoot_key (vertices : List Vertex) (key : Vertex → List Vertex) (x : Vertex) :
    key (signatureRoot vertices key x) = key x := by
  unfold signatureRoot
  cases found : vertices.find? (fun y => key y == key x) with
  | none => rfl
  | some root =>
    have same : (key root == key x) = true := List.find?_some (p := fun y => key y == key x) found
    exact beq_iff_eq.mp same

private theorem signatureRoot_eq_of_key_eq {vertices : List Vertex} {key : Vertex → List Vertex} {x y : Vertex}
    (hx : x ∈ vertices) (same : key x = key y) : signatureRoot vertices key x = signatureRoot vertices key y := by
  unfold signatureRoot
  rw [← same]
  cases found : vertices.find? (fun z => key z == key x) with
  | none => have impossible := List.find?_eq_none.mp found x hx; simp at impossible
  | some root => rfl

private def edgesForSignatures (vertices : List Vertex) (key : Vertex → List Vertex) : List Edge :=
  vertices.map fun x => (x, signatureRoot vertices key x)

private theorem signature_edges_valid {vertices : List Vertex} {key : Vertex → List Vertex} {e : Edge}
    (mem : e ∈ edgesForSignatures vertices key) : e.1 ∈ vertices ∧ e.2 ∈ vertices := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact ⟨hx, signatureRoot_valid hx⟩

private theorem signature_edges_connected_iff {vertices : List Vertex} {key : Vertex → List Vertex} {x y : Vertex}
    (hx : x ∈ vertices) (hy : y ∈ vertices) :
    Connected (edgesForSignatures vertices key) x y ↔ key x = key y := by
  constructor
  · intro path
    clear hx hy
    induction path with
    | refl => rfl
    | @edge a b mem =>
      obtain ⟨z, _, eq⟩ := List.mem_map.mp mem
      have labels := congrArg (fun e : Edge => (key e.1, key e.2)) eq
      exact (congrArg Prod.fst labels).symm.trans
        ((signatureRoot_key vertices key z).symm.trans (congrArg Prod.snd labels))
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
  · intro same
    have toRoot (v : Vertex) (hv : v ∈ vertices) :
        Connected (edgesForSignatures vertices key) v (signatureRoot vertices key v) :=
      .edge (List.mem_map.mpr ⟨v, hv, rfl⟩)
    exact (toRoot x hx).trans ((signatureRoot_eq_of_key_eq hx same) ▸ (toRoot y hy).symm)

/-- The original circle representative followed by the representatives
after the individual switches in `left`. -/
def singletonSplitSignature (b : Braid) (bits : Fin b.word.length → Bool)
    (left : List (Fin b.word.length)) (x : Vertex) : List Vertex :=
  circleRepresentative (rows b.word bits) x ::
    left.map (fun i => circleRepresentative (rows b.word (switchedCodeFrom bits [i])) x)

private theorem crossingDiagonal_connected_iff_loop (b : Braid) (bits : Fin b.word.length → Bool)
    (i : Fin b.word.length) :
    Connected (closedEdges (rows b.word bits)) (crossingDiagonal b i).1 (crossingDiagonal b i).2 ↔ LoopAt b bits i := by
  have compare := (BraidSaddleConnectivity.source_connected_iff_diagonal (orientedRows b.word bits)
    (rowAt_spec b.word bits i)).symm
  simpa [crossingDiagonal, LoopAt, saddleTails, BraidSaddleConnectivity.graph, atCrossing, rows] using compare

/-- A reversed diagonal of a same-side loop changes exactly its own
single-split label coordinate. -/
theorem singleton_split_label_separates_same_side_loop_iff (b : Braid) (bits : Fin b.word.length → Bool)
    {i j : Fin b.word.length} (loopI : LoopAt b bits i) (loopJ : LoopAt b bits j)
    (same : smoothingTag b bits i = smoothingTag b bits j) :
    let rowsJ := rows b.word (switchedCodeFrom bits [j])
    circleRepresentative rowsJ (crossingDiagonal b i).1 ≠
      circleRepresentative rowsJ (crossingDiagonal b i).2 ↔ i = j := by
  let state := switchedCodeFrom bits [j]
  have endpoints := crossingDiagonal_endpoints b i
  have compare := connected_iff_circleRepresentative_eq (rows b.word state)
    (by simpa [rows] using endpoints.1) (by simpa [rows] using endpoints.2)
  change (¬ circleRepresentative (rows b.word state) (crossingDiagonal b i).1 =
    circleRepresentative (rows b.word state) (crossingDiagonal b i).2) ↔ i = j
  rw [← compare, crossingDiagonal_connected_iff_loop]
  by_cases equal : i = j
  · subst i
    have shape : state = toggle bits j := by
      funext t
      simp [state, toggle, switchedCodeFrom]
    rw [shape]
    exact ⟨fun _ => rfl, fun _ => (split_partitions b.word bits j ((toggle_splits_iff b.word bits j).mpr loopJ)).1⟩
  · have reversed : j ≠ i := Ne.symm equal
    have nd : ([j, i] : List (Fin b.word.length)).Nodup := by simp [reversed]
    have vertexLoop (k : Fin b.word.length) (mem : k ∈ [j, i]) : LoopAt b bits k ∧
        smoothingTag b bits k = smoothingTag b bits j := by
      rcases (by simpa using mem : k = j ∨ k = i) with rfl | rfl
      · exact ⟨loopJ, rfl⟩
      · exact ⟨loopI, same⟩
    have maximal := same_side_loops_split_from b bits [j, i] nd (smoothingTag b bits j)
      (fun k hk => (vertexLoop k hk).2) (fun k hk => (vertexLoop k hk).1)
    have compatible := ((maximal_switches_from_iff_independent nd).mp maximal).2 j (by simp) i (by simp) reversed
    exact ⟨fun h => (h compatible).elim, fun h => (equal h).elim⟩

private theorem singletonSplitSignature_eq_iff (b : Braid) (bits : Fin b.word.length → Bool)
    (left : List (Fin b.word.length)) {x y : Vertex}
    (hx : x ∈ closedVertices b.gaps b.word.length) (hy : y ∈ closedVertices b.gaps b.word.length) :
    singletonSplitSignature b bits left x = singletonSplitSignature b bits left y ↔
      Connected (closedEdges (rows b.word bits)) x y ∧
        ∀ i ∈ left, Connected (closedEdges (rows b.word (switchedCodeFrom bits [i]))) x y := by
  have compare (code : Fin b.word.length → Bool) :
      circleRepresentative (rows b.word code) x = circleRepresentative (rows b.word code) y ↔
        Connected (closedEdges (rows b.word code)) x y :=
    (connected_iff_circleRepresentative_eq _ (by simpa [rows] using hx) (by simpa [rows] using hy)).symm
  simp only [singletonSplitSignature, List.cons.injEq, List.map_inj_left, compare]

/-- A graph with one edge from each vertex to a vertex with the same
single-split signature. Its components are the signature classes. -/
def singletonSplitGraph (b : Braid) (bits : Fin b.word.length → Bool) (left : List (Fin b.word.length)) : List Edge :=
  edgesForSignatures (closedVertices b.gaps b.word.length) (singletonSplitSignature b bits left)

/-- Choose one diagram vertex per singleton-split signature. -/
def singletonSplitRepresentative (b : Braid) (bits : Fin b.word.length → Bool) (left : List (Fin b.word.length))
    (x : Vertex) : Vertex :=
  signatureRoot (closedVertices b.gaps b.word.length) (singletonSplitSignature b bits left) x

private def signatureRoots (vertices : List Vertex) (key : Vertex → List Vertex) : List Vertex :=
  (vertices.map (signatureRoot vertices key)).eraseDups

private theorem graphComponentCount_signature_quotient (vertices : List Vertex) (key : Vertex → List Vertex)
    (added : List Edge) (nd : vertices.Nodup) (valid : ∀ e ∈ added, e.1 ∈ vertices ∧ e.2 ∈ vertices) :
    graphComponentCount vertices (edgesForSignatures vertices key ++ added) =
      graphComponentCount (signatureRoots vertices key)
        (added.map fun e => (signatureRoot vertices key e.1, signatureRoot vertices key e.2)) := by
  let project := signatureRoot vertices key
  let roots := signatureRoots vertices key
  let edges := added.map fun e => (project e.1, project e.2)
  have maps (x : Vertex) (hx : x ∈ vertices) : project x ∈ roots :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  refine graphComponentCount_eq_of_projection vertices roots _ edges nd (eraseDups_nodup _) ?_ ?_ project maps ?_ ?_ ?_ ?_
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => signature_edges_valid h) (valid e)
  · intro e he
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp he
    exact ⟨maps _ (valid old mem).1, maps _ (valid old mem).2⟩
  · intro y hy
    exact List.mem_map.mp (List.mem_eraseDups.mp hy)
  · intro x hx y hy same
    have access (z : Vertex) (hz : z ∈ vertices) :
        Connected (edgesForSignatures vertices key ++ added) z (project z) :=
      .edge (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
    exact (access x hx).trans (same ▸ (access y hy).symm)
  · intro e he
    rcases List.mem_append.mp he with old | new
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp old
      have twice : project (project x) = project x :=
        signatureRoot_eq_of_key_eq (signatureRoot_valid hx) (signatureRoot_key vertices key x)
      change Connected edges (project x) (project (project x))
      rw [twice]
      exact .refl _
    · exact .edge (List.mem_map.mpr ⟨e, new, rfl⟩)
  · intro e he
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp he
    exact ⟨old.1, (valid old mem).1, old.2, (valid old mem).2, rfl, rfl, .edge (List.mem_append_right _ mem)⟩

private def edgeEndpoints (edges : List Edge) : List Vertex :=
  (edges.flatMap fun e => [e.1, e.2]).eraseDups

private theorem graphComponentCount_touched (vertices : List Vertex) (edges : List Edge)
    (nd : vertices.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices) :
    graphComponentCount vertices edges + (edgeEndpoints edges).length =
      vertices.length + graphComponentCount (edgeEndpoints edges) edges := by
  let touched := edgeEndpoints edges
  let used (x : Vertex) := touched.contains x
  let outside := vertices.filter (not ∘ used)
  have touchedValid : touched ⊆ vertices := by
    intro x hx
    obtain ⟨e, he, same⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hx)
    rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using same : x = e.1 ∨ x = e.2) with rfl | rfl
    · exact (valid e he).1
    · exact (valid e he).2
  have uses (e : Edge) (he : e ∈ edges) : used e.1 = true ∧ used e.2 = true := by
    exact ⟨List.contains_iff_mem.mpr (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)),
      List.contains_iff_mem.mpr (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩))⟩
  have order : (vertices.filter used).Perm touched :=
    (List.perm_ext_iff_of_nodup (nd.filter _) (eraseDups_nodup _)).mpr fun x => by
      simp only [List.mem_filter, used, List.contains_iff_mem]
      exact ⟨And.right, fun h => ⟨touchedValid h, h⟩⟩
  have allEdges : edges.filter (fun e => used e.1) = edges := List.filter_eq_self.mpr fun e he => (uses e he).1
  have noEdges : edges.filter (fun e => !used e.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [(uses e he).1]
  have count := graphComponentCount_partition vertices edges used nd valid
    (fun e he => (uses e he).1.trans (uses e he).2.symm)
  rw [allEdges, noEdges, graphComponentCount_vertex_perm (nd.filter _)
    (fun e he => ⟨List.mem_filter.mpr ⟨(valid e he).1, (uses e he).1⟩,
      List.mem_filter.mpr ⟨(valid e he).2, (uses e he).2⟩⟩) order] at count
  have length := (List.filter_append_perm used vertices).length_eq
  rw [List.length_append, order.length_eq] at length
  have empty : graphComponentCount outside [] = outside.length := by simp [graphComponentCount, singletons]
  change graphComponentCount vertices edges = graphComponentCount touched edges + graphComponentCount outside [] at count
  rw [empty] at count
  change graphComponentCount vertices edges + touched.length = vertices.length + graphComponentCount touched edges
  change touched.length + outside.length = vertices.length at length
  omega

private theorem connected_append_lift {left right common : List Edge}
    (transfer : ∀ e ∈ left, Connected right e.1 e.2) {x y : Vertex} :
    Connected (left ++ common) x y → Connected (right ++ common) x y := by
  intro path
  induction path with
  | refl => exact .refl _
  | @edge x y mem =>
    rcases List.mem_append.mp mem with old | added
    · apply (transfer (x, y) old).map id _ _
      intro e edge
      exact .edge (List.mem_append_left _ edge)
    · exact .edge (List.mem_append_right _ added)
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- The post-split graph can be replaced by the graph of singleton
signatures when counting components after adding any valid edges. -/
theorem graphComponentCount_after_maximal_switches (b : Braid) (bits : Fin b.word.length → Bool)
    (left : List (Fin b.word.length)) (nd : left.Nodup) (maximal : MaximalSwitchesFrom b bits left)
    (added : List Edge) (valid : ∀ e ∈ added,
      e.1 ∈ closedVertices b.gaps b.word.length ∧ e.2 ∈ closedVertices b.gaps b.word.length) :
    graphComponentCount (closedVertices b.gaps b.word.length)
      (closedEdges (rows b.word (switchedCodeFrom bits left)) ++ added) =
    graphComponentCount (closedVertices b.gaps b.word.length) (singletonSplitGraph b bits left ++ added) := by
  have compare {x y : Vertex} (hx : x ∈ closedVertices b.gaps b.word.length)
      (hy : y ∈ closedVertices b.gaps b.word.length) :
      Connected (closedEdges (rows b.word (switchedCodeFrom bits left))) x y ↔
        Connected (singletonSplitGraph b bits left) x y :=
    (maximal_connected_iff_from nd maximal x y).trans
      ((singletonSplitSignature_eq_iff b bits left hx hy).symm.trans (signature_edges_connected_iff hx hy).symm)
  have oldValid (e : Edge) (mem : e ∈ closedEdges (rows b.word (switchedCodeFrom bits left))) :
      e.1 ∈ closedVertices b.gaps b.word.length ∧ e.2 ∈ closedVertices b.gaps b.word.length := by
    simpa [rows] using closedEdges_endpoints mem
  apply graphComponentCount_congr _ _ _ (closedVertices_nodup _ _)
  · intro e mem
    exact (List.mem_append.mp mem).elim (oldValid e) (valid e)
  · intro e mem
    exact (List.mem_append.mp mem).elim (fun h => signature_edges_valid h) (valid e)
  · intro x y
    exact ⟨connected_append_lift (fun e he => (compare (oldValid e he).1 (oldValid e he).2).mp (.edge he)),
      connected_append_lift (fun e he => (compare (signature_edges_valid he).1 (signature_edges_valid he).2).mpr (.edge he))⟩

/-- First switch compatible loops on one side, then any selection on
the other side. The final circle count uses the original smoothing,
the individual splits on the first side, and the second-side diagonals. -/
theorem two_side_switch_count (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, LoopAt b bits i ∧ smoothingTag b bits i = side)
    (rightSide : ∀ i ∈ right, smoothingTag b bits i = !side) :
    componentCount (rows b.word (switchedCodeFrom bits (left ++ right))) +
      (componentCount (rows b.word bits) + left.length) =
    2 * graphComponentCount (closedVertices b.gaps b.word.length)
      (singletonSplitGraph b bits left ++ right.map (crossingDiagonal b)) + right.length := by
  have distinct := List.nodup_append.mp nd
  have maximal := same_side_loops_split_from b bits left distinct.1 side
    (fun i hi => (leftSide i hi).2) (fun i hi => (leftSide i hi).1)
  have tags (i : Fin b.word.length) (hi : i ∈ right) : smoothingTag b (switchedCodeFrom bits left) i = !side := by
    have absent : i ∉ left := fun h => distinct.2.2 i h i hi rfl
    simpa [smoothingTag, atCrossing, switchedCodeFrom, absent] using rightSide i hi
  have shape : switchedCodeFrom bits (left ++ right) = switchedCodeFrom (switchedCodeFrom bits left) right :=
    (switchedFrom_of_perm bits List.perm_append_comm).trans
      (switchedFrom_append bits right left (List.perm_append_comm.nodup_iff.mp nd))
  have valid (e : Edge) (mem : e ∈ right.map (crossingDiagonal b)) :
      e.1 ∈ closedVertices b.gaps b.word.length ∧ e.2 ∈ closedVertices b.gaps b.word.length := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact crossingDiagonal_endpoints b i
  have count := same_side_switch_count_from b (switchedCodeFrom bits left) right distinct.2.1 (!side) tags
  rw [graphComponentCount_after_maximal_switches b bits left distinct.1 maximal _ valid, ← shape] at count
  unfold MaximalSwitchesFrom at maximal
  rwa [maximal] at count

private def secondSideProjectedDiagonals (b : Braid) (bits : Fin b.word.length → Bool)
    (left right : List (Fin b.word.length)) : List Edge :=
  let project := singletonSplitRepresentative b bits left
  right.map fun i => (project (crossingDiagonal b i).1, project (crossingDiagonal b i).2)

private theorem signatureRoots_length_of_maximal_switches (b : Braid) (bits : Fin b.word.length → Bool)
    (left : List (Fin b.word.length)) (nd : left.Nodup) (maximal : MaximalSwitchesFrom b bits left) :
    (signatureRoots (closedVertices b.gaps b.word.length) (singletonSplitSignature b bits left)).length =
      componentCount (rows b.word (switchedCodeFrom bits left)) := by
  have compare := graphComponentCount_after_maximal_switches b bits left nd maximal [] (by simp)
  simp only [List.append_nil] at compare
  have collapsed := graphComponentCount_signature_quotient (closedVertices b.gaps b.word.length)
    (singletonSplitSignature b bits left) [] (closedVertices_nodup _ _) (by simp)
  simp only [List.append_nil, List.map_nil] at collapsed
  have original : graphComponentCount (closedVertices b.gaps b.word.length)
      (closedEdges (rows b.word (switchedCodeFrom bits left))) =
        componentCount (rows b.word (switchedCodeFrom bits left)) := by
    rw [← closedComponents_length, closedComponents]
    simp [graphComponentCount, rows]
  rw [← original, compare]
  simpa only [graphComponentCount, List.foldl_nil, singletons, List.length_map, singletonSplitGraph] using collapsed.symm

/-- In the graph on singleton-split signatures, only the components
touched by a second-side diagonal can contribute a join. -/
theorem two_side_switch_touched_count (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, LoopAt b bits i ∧ smoothingTag b bits i = side)
    (rightSide : ∀ i ∈ right, smoothingTag b bits i = !side) :
    let edges := secondSideProjectedDiagonals b bits left right
    let touched := edgeEndpoints edges
    componentCount (rows b.word (switchedCodeFrom bits (left ++ right))) + 2 * touched.length =
      componentCount (rows b.word bits) + (left ++ right).length + 2 * graphComponentCount touched edges := by
  let vertices := closedVertices b.gaps b.word.length
  let key := singletonSplitSignature b bits left
  let roots := signatureRoots vertices key
  let edges := secondSideProjectedDiagonals b bits left right
  let touched := edgeEndpoints edges
  have count := two_side_switch_count b bits side left right nd leftSide rightSide
  have maximal := same_side_loops_split_from b bits left (List.nodup_append.mp nd).1 side
    (fun i hi => (leftSide i hi).2) (fun i hi => (leftSide i hi).1)
  have valid (e : Edge) (mem : e ∈ right.map (crossingDiagonal b)) : e.1 ∈ vertices ∧ e.2 ∈ vertices := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact crossingDiagonal_endpoints b i
  have rootsLength : roots.length = componentCount (rows b.word bits) + left.length :=
    (signatureRoots_length_of_maximal_switches b bits left (List.nodup_append.mp nd).1 maximal).trans maximal
  have quotient := graphComponentCount_signature_quotient vertices key (right.map (crossingDiagonal b))
    (closedVertices_nodup _ _) valid
  simp only [List.map_map, Function.comp_def] at quotient
  change graphComponentCount vertices (singletonSplitGraph b bits left ++ right.map (crossingDiagonal b)) =
    graphComponentCount roots edges at quotient
  rw [quotient] at count
  have edgeValid (e : Edge) (mem : e ∈ edges) : e.1 ∈ roots ∧ e.2 ∈ roots := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    have endpoints := crossingDiagonal_endpoints b i
    exact ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, endpoints.1, rfl⟩),
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, endpoints.2, rfl⟩)⟩
  have rank := graphComponentCount_touched roots edges (eraseDups_nodup _) edgeValid
  change graphComponentCount roots edges + touched.length = roots.length + graphComponentCount touched edges at rank
  change componentCount (rows b.word (switchedCodeFrom bits (left ++ right))) + 2 * touched.length =
    componentCount (rows b.word bits) + (left ++ right).length + 2 * graphComponentCount touched edges
  rw [List.length_append]
  omega

/-- Compute the switched circle count from the original smoothing and
the individual switches on the chosen first side. -/
def switchesCircleCountFromSingletons (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (chosen : List (Fin b.word.length)) : Nat :=
  let left := chosen.filter (fun i => smoothingTag b bits i == side)
  let right := chosen.filter (fun i => !(smoothingTag b bits i == side))
  let edges := secondSideProjectedDiagonals b bits left right
  let touched := edgeEndpoints edges
  componentCount (rows b.word bits) + chosen.length + 2 * graphComponentCount touched edges - 2 * touched.length

theorem switchesCircleCountFromSingletons_eq (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup)
    (loopOnFirstSide : ∀ i ∈ chosen, smoothingTag b bits i = side → LoopAt b bits i) :
    switchesCircleCountFromSingletons b bits side chosen =
      componentCount (rows b.word (switchedCodeFrom bits chosen)) := by
  let left := chosen.filter (fun i => smoothingTag b bits i == side)
  let right := chosen.filter (fun i => !(smoothingTag b bits i == side))
  have part : (left ++ right).Perm chosen := List.filter_append_perm _ _
  have leftSide (i) (hi : i ∈ left) : LoopAt b bits i ∧ smoothingTag b bits i = side := by
    obtain ⟨mem, tag⟩ := List.mem_filter.mp hi
    have same := beq_iff_eq.mp tag
    exact ⟨loopOnFirstSide i mem same, same⟩
  have rightSide (i) (hi : i ∈ right) : smoothingTag b bits i = !side := by
    have tag : !(smoothingTag b bits i == side) = true := (List.mem_filter.mp hi).2
    cases h : smoothingTag b bits i <;> cases side <;> simp_all
  have count := two_side_switch_touched_count b bits side left right (part.nodup_iff.mpr nd) leftSide rightSide
  rw [switchedFrom_of_perm bits part, part.length_eq] at count
  let edges := secondSideProjectedDiagonals b bits left right
  let touched := edgeEndpoints edges
  change componentCount (rows b.word (switchedCodeFrom bits chosen)) + 2 * touched.length =
    componentCount (rows b.word bits) + chosen.length + 2 * graphComponentCount touched edges at count
  change componentCount (rows b.word bits) + chosen.length + 2 * graphComponentCount touched edges - 2 * touched.length = _
  omega

/-- After splitting a list of same-side loops, each diagonal in a chosen
sublist accounts for a separate component join. Their graph count drops
by exactly the number of diagonals added. -/
theorem undo_same_side_loop_splits_componentCount (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (split undone : List (Fin b.word.length)) (nd : split.Nodup) (sub : undone.Sublist split)
    (tags : ∀ i ∈ split, smoothingTag b bits i = side) (loops : ∀ i ∈ split, LoopAt b bits i) :
    graphComponentCount (closedVertices b.gaps b.word.length)
      (closedEdges (rows b.word (switchedCodeFrom bits split)) ++ undone.map (crossingDiagonal b)) + undone.length =
      componentCount (rows b.word (switchedCodeFrom bits split)) := by
  obtain ⟨kept, order⟩ := sub.exists_perm_append
  have pairND := order.nodup_iff.mp nd
  have keptMem (i) (hi : i ∈ kept) : i ∈ split := order.mem_iff.mpr (List.mem_append_right _ hi)
  have cancelled : switchedCodeFrom (switchedCodeFrom bits split) undone = switchedCodeFrom bits kept := by
    rw [switchedFrom_of_perm bits order, switchedFrom_append bits undone kept pairND]
    funext j
    by_cases inUndone : j ∈ undone <;> simp [switchedCodeFrom, inUndone]
  have undoTag (i) (hi : i ∈ undone) : smoothingTag b (switchedCodeFrom bits split) i = !side := by
    rw [smoothingTag_switched_of_mem b bits split (sub.subset hi), tags i (sub.subset hi)]
  have allSplits := same_side_loops_split_from b bits split nd side tags loops
  have keptSplits := same_side_loops_split_from b bits kept (List.nodup_append.mp pairND).2.1 side
    (fun i hi => tags i (keptMem i hi)) (fun i hi => loops i (keptMem i hi))
  have graph := same_side_switch_count_from b (switchedCodeFrom bits split) undone (sub.nodup nd) (!side) undoTag
  unfold MaximalSwitchesFrom at allSplits keptSplits
  rw [cancelled, keptSplits, allSplits] at graph
  have size := order.length_eq
  rw [List.length_append] at size
  omega

end Jones.Khovanov.Adequacy
