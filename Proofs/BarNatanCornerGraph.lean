import Proofs.BarNatanColoring
import Proofs.KhovanovAdequacy

/-!
# Reduced state graphs of constant braid smoothings

A proper two-coloring of the state circles gives an isolated
idempotent state. For a knot, that state is the canonical one.
-/

namespace Jones.Khovanov.Adequacy

open ComponentGraph ConcreteCube ChainBasis ResolutionComponents BarNatanColoring

def cornerRows (word : BraidWord n) (base : Bool) : ResolvedRows n :=
  rows word (fun _ => base)

@[simp] theorem cornerRows_length (word : BraidWord n) (base : Bool) :
    (cornerRows word base).length = word.length := by simp [cornerRows, rows, orientedRows]

/-- A constant cube coordinate resolves each crossing by the same Boolean choice. -/
theorem cornerRows_map (word : BraidWord n) (base : Bool) :
    cornerRows word base = word.map (smoothingRow base) := by
  have mapped : word.map (smoothingRow base) =
      List.ofFn (fun i : Fin word.length => smoothingRow base word[i.val]) := by
    change _ = List.ofFn (smoothingRow base ∘ fun i : Fin word.length => word[i.val])
    rw [← List.map_ofFn, List.ofFn_getElem]
  rw [cornerRows, ConcreteCube.rows, orientedRows, List.map_ofFn, mapped]
  congr 1
  funext i
  cases h : word[i.val].sign <;> cases base <;> simp [atCrossing, smoothingRow, SmoothingOrientation.toRouting, h]

/-- Choose the head of the circle containing a closure vertex. -/
def circleRepresentative (rs : ResolvedRows n) (x : Vertex) : Vertex :=
  (((closedComponents rs).find? fun c => c.contains x).getD [x]).headD mark

private theorem circleRepresentative_of_mem (rs : ResolvedRows n) {x : Vertex} {c : List Vertex}
    (hc : c ∈ closedComponents rs) (hx : x ∈ c) : circleRepresentative rs x = c.headD mark := by
  have nodup := (closedComponents_flatten_perm rs).nodup_iff.mpr (closedVertices_nodup n rs.length)
  unfold circleRepresentative
  cases found : (closedComponents rs).find? (fun c => c.contains x) with
  | none =>
    have absent := List.find?_eq_none.mp found c hc
    rw [List.contains_iff_mem.mpr hx] at absent
    contradiction
  | some d =>
    have hd := List.mem_of_find?_eq_some found
    have contains := List.find?_some (p := fun c => c.contains x) (a := d) found
    have hx' := List.contains_iff_mem.mp contains
    rw [component_eq_of_mem _ nodup hd hc hx' hx]
    rfl

/-- The two state circles incident to a crossing, represented by
opposite corners of its row. -/
def cornerEdge (word : BraidWord n) (base : Bool) (i : Fin word.length) : Edge :=
  let a := word[i.val].index.val
  let rs := cornerRows word base
  (circleRepresentative rs (i.val,a), circleRepresentative rs (i.val+1,a+1))

/-- The representatives agree exactly when the vertices are on the
same resolution circle. -/
theorem connected_iff_circleRepresentative_eq (rs : ResolvedRows n) {a b : Vertex}
    (ha : a ∈ closedVertices n rs.length) (hb : b ∈ closedVertices n rs.length) :
    Connected (closedEdges rs) a b ↔ circleRepresentative rs a = circleRepresentative rs b := by
  rw [← closedComponents_connected rs ha]
  constructor
  · rintro ⟨c, hc, inA, inB⟩
    rw [circleRepresentative_of_mem rs hc inA, circleRepresentative_of_mem rs hc inB]
  · intro same
    obtain ⟨c, hc, inA, _⟩ := closedComponents_unique_block rs ha
    obtain ⟨d, hd, inB, _⟩ := closedComponents_unique_block rs hb
    have nodup := (closedComponents_flatten_perm rs).nodup_iff.mpr (closedVertices_nodup n rs.length)
    have head_mem (block : List Vertex) (hm : block ∈ closedComponents rs) : block.headD mark ∈ block := by
      have nonempty := closedComponents_nonempty hm
      cases block <;> simp_all
    rw [circleRepresentative_of_mem rs hc inA, circleRepresentative_of_mem rs hd inB] at same
    have eq := component_eq_of_mem _ nodup hc hd (head_mem c hc) (same ▸ head_mem d hd)
    exact ⟨c, hc, inA, eq.symm ▸ inB⟩

theorem corner_diagonal_connected_iff (word : BraidWord n) (base : Bool) (i : Fin word.length) :
    Connected (closedEdges (cornerRows word base)) (i.val, word[i.val].index.val)
      (i.val+1, word[i.val].index.val+1) ↔ (cornerEdge word base i).1 = (cornerEdge word base i).2 := by
  apply connected_iff_circleRepresentative_eq
  · rw [cornerRows_length]
    exact mem_closedVertices.mpr ⟨Nat.le_of_lt i.isLt, Nat.le_of_lt word[i.val].index.isLt⟩
  · rw [cornerRows_length]
    exact mem_closedVertices.mpr ⟨i.isLt, word[i.val].index.isLt⟩

/-- Fix the orientation of an undirected edge by ordering its endpoints. -/
def orderEdge (e : Edge) : Edge :=
  if e.1.1 < e.2.1 ∨ (e.1.1 = e.2.1 ∧ e.1.2 ≤ e.2.2) then e else e.swap

theorem orderEdge_swap (e : Edge) : orderEdge e.swap = orderEdge e := by
  rcases e with ⟨⟨a,b⟩,⟨c,d⟩⟩
  simp only [orderEdge, Prod.swap]
  split <;> split
  · have row : a = c := by omega
    have col : b = d := by omega
    subst c d
    rfl
  · rfl
  · rfl
  · omega

theorem orderEdge_eq_iff {e f : Edge} : orderEdge e = orderEdge f ↔ e = f ∨ e = f.swap := by
  constructor
  · unfold orderEdge
    split <;> split
    · exact Or.inl
    · exact Or.inr
    · intro equal
      exact .inr (by rw [← equal]; rfl)
    · exact fun equal => .inl (congrArg Prod.swap equal)
  · rintro (rfl | rfl)
    · rfl
    · exact orderEdge_swap _

/-- Vertices of the state graph are represented by the heads of their circles. -/
def cornerGraphVertices (word : BraidWord n) (base : Bool) : List Vertex :=
  (closedComponents (cornerRows word base)).map fun c => c.headD mark

@[simp] theorem cornerGraphVertices_length (word : BraidWord n) (base : Bool) :
    (cornerGraphVertices word base).length = componentCount (cornerRows word base) := by
  simp [cornerGraphVertices, closedComponents_length]

/-- One undirected edge for each distinct pair of circles at a crossing. -/
def reducedCornerEdges (word : BraidWord n) (base : Bool) : List Edge :=
  ((List.finRange word.length).map fun i => orderEdge (cornerEdge word base i)).eraseDups

private theorem cornerVertex_representative (word : BraidWord n) (base : Bool)
    {x : Vertex} (hx : x ∈ cornerGraphVertices word base) :
    x ∈ closedVertices n word.length ∧ circleRepresentative (cornerRows word base) x = x := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have head : c.headD mark ∈ c := by
    have nonempty := closedComponents_nonempty hc
    cases c <;> simp_all
  refine ⟨?_, circleRepresentative_of_mem _ hc head⟩
  simpa using (closedComponents_flatten_perm (cornerRows word base)).mem_iff.mp
    (List.mem_flatten.mpr ⟨c, hc, head⟩)

private theorem cornerRepresentative_mem (word : BraidWord n) (base : Bool) {x : Vertex}
    (hx : x ∈ closedVertices n word.length) :
    circleRepresentative (cornerRows word base) x ∈ cornerGraphVertices word base := by
  obtain ⟨c, hc, hm, _⟩ := closedComponents_unique_block (cornerRows word base) (by simpa using hx)
  rw [circleRepresentative_of_mem _ hc hm]
  exact List.mem_map_of_mem hc

theorem cornerGraphVertices_nodup (word : BraidWord n) (base : Bool) :
    (cornerGraphVertices word base).Nodup := by
  let rs := cornerRows word base
  have nodup := (closedComponents_flatten_perm rs).nodup_iff.mpr (closedVertices_nodup n rs.length)
  have blocks := ResolutionLabelDegree.blocks_nodup_of_flatten _ nodup
    (fun _ hc => closedComponents_nonempty hc)
  have head_mem (c : List Vertex) (hc : c ∈ closedComponents rs) : c.headD mark ∈ c := by
    have nonempty := closedComponents_nonempty hc
    cases c <;> simp_all
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ blocks
  intro c d hc hd different equal
  exact different (component_eq_of_mem _ nodup hc hd (head_mem c hc) (equal ▸ head_mem d hd))

theorem reducedCornerEdges_valid (word : BraidWord n) (base : Bool) {e : Edge}
    (he : e ∈ reducedCornerEdges word base) :
    e.1 ∈ cornerGraphVertices word base ∧ e.2 ∈ cornerGraphVertices word base := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp he)
  have left := cornerRepresentative_mem word base (x := (i.val, word[i.val].index.val))
    (mem_closedVertices.mpr ⟨Nat.le_of_lt i.isLt, Nat.le_of_lt word[i.val].index.isLt⟩)
  have right := cornerRepresentative_mem word base (x := (i.val+1, word[i.val].index.val+1))
    (mem_closedVertices.mpr ⟨i.isLt, word[i.val].index.isLt⟩)
  unfold orderEdge
  split
  · exact ⟨left, right⟩
  · exact ⟨right, left⟩

def EdgeBipartite (edges : List Edge) : Prop :=
  ∃ color : Vertex → Bool, ∀ e ∈ edges, color e.1 ≠ color e.2

/-- Each edge of a forest joins distinct components of the remaining list. -/
inductive EdgeForest : List Edge → Prop where
  | nil : EdgeForest []
  | cons {edges : List Edge} (e : Edge) (separate : ¬ Connected edges e.1 e.2)
      (rest : EdgeForest edges) : EdgeForest (e :: edges)

theorem EdgeForest.bipartite {edges : List Edge} (forest : EdgeForest edges) : EdgeBipartite edges := by
  classical
  induction forest with
  | nil => exact ⟨fun _ => false, fun e hm => (List.not_mem_nil hm).elim⟩
  | @cons edges e separate _ ih =>
    obtain ⟨color, proper⟩ := ih
    by_cases different : color e.1 ≠ color e.2
    · exact ⟨color, fun f hf => (List.mem_cons.mp hf).elim (fun h => h ▸ different) (proper f)⟩
    let updated (x : Vertex) := if Connected edges e.1 x then !color x else color x
    refine ⟨updated, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | inRest
    · have same := Classical.not_not.mp different
      simp [updated, Connected.refl, separate, same]
    · have edge : Connected edges f.1 f.2 := .edge inRest
      have path : Connected edges e.1 f.1 ↔ Connected edges e.1 f.2 :=
        ⟨fun h => h.trans edge, fun h => h.trans edge.symm⟩
      by_cases first : Connected edges e.1 f.1
      · simpa [updated, first, path.mp first] using proper f inRest
      · have second : ¬ Connected edges e.1 f.2 := fun h => first (path.mpr h)
        simpa [updated, first, second] using proper f inRest

private theorem connected_replace {edges replacement : List Edge}
    (replace : ∀ e ∈ edges, Connected replacement e.1 e.2) {a b : Vertex}
    (path : Connected edges a b) : Connected replacement a b := by
  induction path with
  | refl x => exact .refl x
  | edge h => exact replace _ h
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

private theorem forest_of_no_return (edges : List Edge)
    (noReturn : ∀ before e after, edges = before ++ e :: after → ¬ Connected (before ++ after) e.1 e.2) :
    EdgeForest edges := by
  induction edges with
  | nil => exact .nil
  | cons e edges ih =>
    refine .cons e (noReturn [] e edges rfl) (ih ?_)
    intro before f after eq path
    have whole : e :: edges = (e :: before) ++ f :: after := by rw [eq]; rfl
    exact noReturn (e :: before) f after whole
      (connected_replace (fun g hg => .edge (List.mem_cons_of_mem _ hg)) path)

/-- A connected graph with one fewer edge than vertex has no cycle. -/
theorem EdgeForest.of_connected_length (vertices : List Vertex) (edges : List Edge)
    (nodup : vertices.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices)
    (connected : ∀ x ∈ vertices, ∀ y ∈ vertices, Connected edges x y)
    (size : edges.length + 1 = vertices.length) : EdgeForest edges := by
  apply forest_of_no_return
  intro before e after rfl path
  have remaining : before ++ after ⊆ before ++ e :: after := by
    intro f hf
    rcases List.mem_append.mp hf with left | right
    · exact List.mem_append_left _ left
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
  have replace (f : Edge) (hf : f ∈ before ++ e :: after) : Connected (before ++ after) f.1 f.2 := by
    rcases List.mem_append.mp hf with left | right
    · exact .edge (List.mem_append_left _ left)
    rcases List.mem_cons.mp right with rfl | inAfter
    · exact path
    · exact .edge (List.mem_append_right _ inAfter)
  have bound := DirectedCutComponents.connected_graph_edge_bound vertices (before ++ after) nodup
    (fun f hf => valid f (remaining hf))
    (fun x hx y hy => connected_replace replace (connected x hx y hy))
  simp only [List.length_append, List.length_cons] at bound size
  omega

private theorem cornerEdge_relation (word : BraidWord n) (base : Bool)
    (rel : Vertex → Vertex → Prop) (symmetric : ∀ {x y}, rel x y → rel y x)
    (allEdges : ∀ e ∈ reducedCornerEdges word base, rel e.1 e.2)
    (i : Fin word.length) : rel (cornerEdge word base i).1 (cornerEdge word base i).2 := by
  have member : orderEdge (cornerEdge word base i) ∈ reducedCornerEdges word base :=
    List.mem_eraseDups.mpr (List.mem_map_of_mem (by simp))
  have related := allEdges _ member
  unfold orderEdge at related
  split at related
  · exact related
  · exact symmetric related

private theorem cornerEdge_colored (word : BraidWord n) (base : Bool)
    (color : Vertex → Bool) (proper : ∀ e ∈ reducedCornerEdges word base, color e.1 ≠ color e.2)
    (i : Fin word.length) :
    color (cornerEdge word base i).1 ≠ color (cornerEdge word base i).2 := by
  exact cornerEdge_relation word base (fun x y => color x ≠ color y) Ne.symm proper i

/-- Lift any data on the state circles to an idempotent corner state,
normalizing the color of the marked circle. -/
theorem corner_state_of_colors (word : BraidWord n) (base : Bool) (color : Vertex → Bool) :
    ∃ s : State word, (∀ i, s.bits i = base) ∧
      ∀ v ∈ closedVertices n word.length,
        s.color v = (color (circleRepresentative (cornerRows word base) v) ==
          color (circleRepresentative (cornerRows word base) mark)) := by
  let rs := cornerRows word base
  let fixed (v : Vertex) := color v == color (circleRepresentative rs mark)
  let labels : Labeling := (closedComponents rs).map fun c => (c, fixed (c.headD mark))
  have valid : labels ∈ labelings (closedComponents rs) := by
    apply (mem_labelings_iff _ _).mpr
    refine ⟨by simp [labels, List.map_map, Function.comp_def], ?_⟩
    intro p hp marked
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    simp [fixed, circleRepresentative_of_mem rs hc marked]
  let s : State word := ⟨fun _ => base, labels, valid⟩
  have rowsLength : rs.length = word.length := by simp [rs, cornerRows, rows, orientedRows]
  refine ⟨s, fun _ => rfl, fun v hv => ?_⟩
  have present : v ∈ closedVertices n rs.length := by simpa [rowsLength] using hv
  obtain ⟨c, hc, hm, _⟩ := closedComponents_unique_block rs present
  change s.color v = fixed (circleRepresentative rs v)
  rw [circleRepresentative_of_mem rs hc hm]
  exact vertexColor_of_circle rs valid (List.mem_map_of_mem hc) hm

theorem corner_colored_crossing (word : BraidWord n) (base : Bool) (color : Vertex → Bool)
    {s : State word} (represented : ∀ v ∈ closedVertices n word.length,
      s.color v = (color (circleRepresentative (cornerRows word base) v) ==
        color (circleRepresentative (cornerRows word base) mark))) (i : Fin word.length) :
    free word s.color i = true ↔ color (cornerEdge word base i).1 = color (cornerEdge word base i).2 := by
  have a : (i.val, word[i.val].index.val) ∈ closedVertices n word.length := by
    exact mem_closedVertices.mpr ⟨Nat.le_of_lt i.isLt, Nat.le_of_lt word[i.val].index.isLt⟩
  have b : (i.val+1, word[i.val].index.val+1) ∈ closedVertices n word.length := by
    exact mem_closedVertices.mpr ⟨i.isLt, word[i.val].index.isLt⟩
  have accepted := ((coloring_iff_rows word s.bits s.color).mp s.colored).2 i
  rw [free_iff_all_equal word i s.color accepted, represented _ a, represented _ b]
  unfold cornerEdge
  generalize color (circleRepresentative (cornerRows word base) mark) = marked
  generalize color (circleRepresentative (cornerRows word base) (i.val, word[i.val].index.val)) = left
  generalize color (circleRepresentative (cornerRows word base) (i.val+1, word[i.val].index.val+1)) = right
  cases marked <;> cases left <;> cases right <;> decide

private theorem exists_forced_corner (word : BraidWord n) (base : Bool)
    (bipartite : EdgeBipartite (reducedCornerEdges word base)) :
    ∃ s : State word, (∀ i, s.bits i = base) ∧ ∀ i, free word s.color i = false := by
  obtain ⟨color, proper⟩ := bipartite
  obtain ⟨s, bits, represented⟩ := corner_state_of_colors word base color
  exact ⟨s, bits, fun i => Bool.eq_false_iff.mpr fun h =>
    cornerEdge_colored word base color proper i ((corner_colored_crossing word base color represented i).mp h)⟩

/-- Collapsing the state circles and identifying parallel edges
keeps the state graph connected for a knot closure. -/
theorem reducedCornerGraph_connected (b : Braid) (knot : IsKnot b) (base : Bool)
    {x y : Vertex} (hx : x ∈ cornerGraphVertices b.word base) (hy : y ∈ cornerGraphVertices b.word base) :
    Connected (reducedCornerEdges b.word base) x y := by
  classical
  apply Classical.byContradiction
  intro disconnected
  let color (u : Vertex) := decide (Connected (reducedCornerEdges b.word base) x u)
  have constant (e : Edge) (he : e ∈ reducedCornerEdges b.word base) : color e.1 = color e.2 := by
    apply Bool.eq_iff_iff.mpr
    simp only [color, decide_eq_true_eq]
    have edge : Connected (reducedCornerEdges b.word base) e.1 e.2 := .edge he
    exact ⟨fun h => h.trans edge, fun h => h.trans edge.symm⟩
  obtain ⟨s, _, represented⟩ := corner_state_of_colors b.word base color
  have allFree (i : Fin b.word.length) : free b.word s.color i = true :=
    (corner_colored_crossing b.word base color represented i).mpr
      (cornerEdge_relation b.word base (fun u v => color u = color v) Eq.symm constant i)
  obtain ⟨gridX, repX⟩ := cornerVertex_representative b.word base hx
  obtain ⟨gridY, repY⟩ := cornerVertex_representative b.word base hy
  have equal := color_eq_of_all_free b knot s allFree gridX gridY
  have left : color x = true := decide_eq_true (.refl x)
  have right : color y = false := decide_eq_false disconnected
  rw [represented x gridX, represented y gridY, repX, repY, left, right] at equal
  cases color (circleRepresentative (cornerRows b.word base) mark) <;> simp at equal

/-- A bipartite graph at a constant corner of a knot forces every
crossing to have the sign associated with that corner. -/
theorem sign_uniform_of_bipartite_corner (b : Braid) (knot : IsKnot b) (base : Bool)
    (bipartite : EdgeBipartite (reducedCornerEdges b.word base)) :
    ∀ c ∈ b.word, c.sign = if base then .negative else .positive := by
  obtain ⟨s, bits, forced⟩ := exists_forced_corner b.word base bipartite
  have canonical := eq_canonical_of_knot_of_forced b knot s forced
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have bit := bits ⟨i,hi⟩
  rw [canonical] at bit
  change canonicalBits b.word ⟨i,hi⟩ = base at bit
  cases base <;> cases sign : b.word[i].sign <;> simp_all [canonicalBits]

theorem detects_for_bipartite_corner (b : Braid) (knot : IsKnot b) (base : Bool)
    (bipartite : EdgeBipartite (reducedCornerEdges b.word base))
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  have uniform := sign_uniform_of_bipartite_corner b knot base bipartite
  cases base
  · exact detects_for_positive b uniform knot unit
  · exact detects_for_negative b uniform knot unit

theorem detects_for_forest_corner (b : Braid) (knot : IsKnot b) (base : Bool)
    (forest : EdgeForest (reducedCornerEdges b.word base))
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_bipartite_corner b knot base forest.bipartite unit

/-- A connected reduced state graph with the tree edge count suffices
for unit-Jones detection. -/
theorem detects_for_corner_tree_count (b : Braid) (knot : IsKnot b) (base : Bool)
    (size : (reducedCornerEdges b.word base).length + 1 = (cornerGraphVertices b.word base).length)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  apply detects_for_forest_corner b knot base _ unit
  exact EdgeForest.of_connected_length _ _ (cornerGraphVertices_nodup b.word base)
    (fun _ => reducedCornerEdges_valid b.word base)
    (fun _ hx _ hy => reducedCornerGraph_connected b knot base hx hy) size

/-- The second-coefficient formula for the given adequate corner is
enough to extend detection to that corner. -/
theorem detects_for_adequate_corner_of_second_coefficient (b : Braid) (knot : IsKnot b)
    (base : Bool) (adequate : IsAdequateAt b base) (unit : jonesCoefficient b = oneCoefficient)
    (second : reducedChainEulerCoefficient b (if base then upperDegree b - 2 else lowerDegree b + 2) =
      paritySign (homologicalDegree b.word (if base then b.word.length else 0)) *
        (((cornerGraphVertices b.word base).length : Int) - 1 - (reducedCornerEdges b.word base).length)) :
    IsUnknot b := by
  have zero : reducedChainEulerCoefficient b (if base then upperDegree b - 2 else lowerDegree b + 2) = 0 := by
    rw [(jonesCoefficient_eq_one_iff b).mp unit]
    cases base
    · simp [oneCoefficient, lowerDegree_eq_zero_of_unit b adequate unit]
    · simp [oneCoefficient, upperDegree_eq_zero_of_unit b adequate unit]
  rw [zero] at second
  have sign : paritySign (homologicalDegree b.word (if base then b.word.length else 0)) ≠ 0 := by
    by_cases even : homologicalDegree b.word (if base then b.word.length else 0) % 2 = 0 <;>
      simp [paritySign, even]
  have count := (Int.mul_eq_zero.mp second.symm).resolve_left sign
  exact detects_for_corner_tree_count b knot base (by omega) unit

end Jones.Khovanov.Adequacy
