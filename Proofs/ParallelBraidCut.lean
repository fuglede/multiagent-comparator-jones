import Proofs.AdequateSecondSum
import Proofs.CutGraphCounts

/-!
# Cutting all selected switches of a braid state

Each selected crossing exchanges the old heads of its two directed
sources. Distinct crossings use disjoint pairs, so every switch is
represented in the same cut graph.
-/

namespace Jones.Khovanov.Adequacy

open ConcreteCube ResolutionComponents SmoothingOrientation ComponentGraph DirectedCutComponents
open CutPermutation BraidFaceQuotient

/-- The left or right directed source of a braid crossing. -/
def saddleSource (word : BraidWord n) (i : Fin word.length) (right : Bool) : Vertex :=
  source i.val (word[i.val].index.val + (if right then 1 else 0))

private theorem saddleSource_injective (word : BraidWord n) {i j : Fin word.length} {a b : Bool}
    (same : saddleSource word i a = saddleSource word j b) : i = j ∧ a = b := by
  obtain ⟨rows, cols⟩ := source_index_injective same
  have eq : i = j := Fin.ext rows
  subst j
  refine ⟨rfl, ?_⟩
  cases a <;> cases b <;> simp_all <;> omega

private theorem saddleSource_valid (word : BraidWord n) (i : Fin word.length) (right : Bool) :
    InGrid n word.length (saddleSource word i right) := by
  have row := i.isLt
  have col := word[i.val].index.isLt
  unfold saddleSource
  cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;>
    unfold source InGrid <;> split <;> constructor <;> omega

private def selectedTails (word : BraidWord n) (chosen : List (Fin word.length)) : List Vertex :=
  chosen.flatMap fun i => [saddleSource word i false, saddleSource word i true]

private theorem mem_selectedTails (word : BraidWord n) (chosen : List (Fin word.length)) (x : Vertex) :
    x ∈ selectedTails word chosen ↔ ∃ i ∈ chosen, ∃ side : Bool, x = saddleSource word i side := by
  rw [selectedTails, List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,mem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.elim (fun h => ⟨i,hi,false,h⟩) (fun h => ⟨i,hi,true,h⟩)
  · rintro ⟨i,hi,side,rfl⟩
    exact ⟨i,hi,by cases side <;> simp⟩

private theorem selectedTails_nodup (word : BraidWord n) (chosen : List (Fin word.length))
    (nodup : chosen.Nodup) : (selectedTails word chosen).Nodup := by
  induction chosen with
  | nil => exact .nil
  | cons i rest ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nodup
    have diff : saddleSource word i false ≠ saddleSource word i true := fun h =>
      Bool.false_ne_true (saddleSource_injective word h).2
    change ([saddleSource word i false, saddleSource word i true] ++ selectedTails word rest).Nodup
    refine List.nodup_append.mpr ⟨by simp [diff], ih nd, ?_⟩
    intro x hx y hy same
    obtain ⟨j,hj,side,rfl⟩ := (mem_selectedTails word rest y).mp hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact fresh ((saddleSource_injective word same).1.symm ▸ hj)

/-- The cut graph of a constant smoothing at all selected crossings. -/
def selectionCut (word : BraidWord n) (base : Bool) (chosen : List (Fin word.length))
    (nodup : chosen.Nodup) : CutGraph where
  vertices := closedVertices n word.length
  successor := successor (orientedRows word (fun _ => base))
  tails := selectedTails word chosen
  vertices_nodup := closedVertices_nodup _ _
  tails_nodup := selectedTails_nodup word chosen nodup
  tails_valid := by
    intro x hx
    obtain ⟨i,_,side,rfl⟩ := (mem_selectedTails word chosen x).mp hx
    exact mem_closedVertices.mpr (saddleSource_valid word i side)
  permutes := by simpa only [orientedRows_length] using successor_vertices_perm (orientedRows word (fun _ => base))

variable {word : BraidWord n} {base : Bool} {chosen : List (Fin word.length)} {nodup : chosen.Nodup}

/-- The selected tail at a given crossing and side. -/
def selectionTail (i : Fin word.length) (hi : i ∈ chosen) (side : Bool) : (selectionCut word base chosen nodup).Tail :=
  ⟨saddleSource word i side, (mem_selectedTails word chosen _).mpr ⟨i,hi,side,rfl⟩⟩

private theorem selectionTail_exists (a : (selectionCut word base chosen nodup).Tail) :
    ∃ (i : Fin word.length) (hi : i ∈ chosen) (side : Bool), a = selectionTail (base := base) (nodup := nodup) i hi side := by
  obtain ⟨i,hi,side,same⟩ := (mem_selectedTails word chosen a.val).mp a.property
  exact ⟨i,hi,side,Subtype.ext same⟩

private theorem mate_exists (a : (selectionCut word base chosen nodup).Tail) :
    ∃ b : (selectionCut word base chosen nodup).Tail, ∃ (i : Fin word.length) (side : Bool),
      a.val = saddleSource word i side ∧ b.val = saddleSource word i (!side) := by
  obtain ⟨i,hi,side,rfl⟩ := selectionTail_exists a
  exact ⟨selectionTail i hi (!side), i, side, rfl, rfl⟩

/-- Exchange the two cut tails at every selected crossing. -/
noncomputable def selectionMate (a : (selectionCut word base chosen nodup).Tail) :
    (selectionCut word base chosen nodup).Tail := (mate_exists a).choose

@[simp] theorem selectionMate_at (i : Fin word.length) (hi : i ∈ chosen) (side : Bool) :
    selectionMate (selectionTail (base := base) (nodup := nodup) i hi side) = selectionTail i hi (!side) := by
  obtain ⟨j,bit,same,mate⟩ := (mate_exists (selectionTail (base := base) (nodup := nodup) i hi side)).choose_spec
  have ⟨rows, sides⟩ := saddleSource_injective word same
  subst j bit
  exact Subtype.ext mate

theorem selectionMate_involutive (a : (selectionCut word base chosen nodup).Tail) :
    selectionMate (selectionMate a) = a := by
  obtain ⟨i,hi,side,rfl⟩ := selectionTail_exists a
  simp

private theorem toggle_successor_at_source (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) (side : Bool) :
    successor (orientedRows word (toggle bits i)) (saddleSource word i side) =
      successor (orientedRows word bits) (saddleSource word i (!side)) := by
  have grid : InGrid n (orientedRows word bits).length (saddleSource word i side) := by
    rw [orientedRows_length]
    exact saddleSource_valid word i side
  have spec : (orientedRows word bits)[i.val]? = some (word[i.val].index, (atCrossing word bits i).2) :=
    rowAt_spec word bits i
  rw [rows_toggle, successor_toggle _ spec _ grid]
  have different : source i.val (word[i.val].index.val+1) ≠ source i.val word[i.val].index.val := by
    intro same
    have columns := (source_index_injective same).2
    omega
  cases side <;> simp [saddleSource, exchangeSources, different]

private theorem toggle_successor_away (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) (x : Vertex) (grid : InGrid n word.length x)
    (away : ∀ side, x ≠ saddleSource word i side) :
    successor (orientedRows word (toggle bits i)) x = successor (orientedRows word bits) x := by
  have hv : InGrid n (orientedRows word bits).length x := by simpa only [orientedRows_length] using grid
  have spec : (orientedRows word bits)[i.val]? = some (word[i.val].index, (atCrossing word bits i).2) :=
    rowAt_spec word bits i
  rw [rows_toggle, successor_toggle _ spec _ hv]
  apply congrArg (successor (orientedRows word bits))
  simp [exchangeSources, show x ≠ source i.val word[i.val].index.val from away false,
    show x ≠ source i.val (word[i.val].index.val+1) from away true]

private theorem switched_successor_away (word : BraidWord n) (base : Bool) (chosen : List (Fin word.length))
    (nodup : chosen.Nodup) (x : Vertex) (grid : InGrid n word.length x) (away : x ∉ selectedTails word chosen) :
    successor (orientedRows word (switchedCode base chosen)) x = successor (orientedRows word (fun _ => base)) x := by
  induction chosen with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nodup
    have off (side : Bool) : x ≠ saddleSource word i side := fun h =>
      away ((mem_selectedTails word _ x).mpr ⟨i,List.mem_cons_self,side,h⟩)
    have offRest : x ∉ selectedTails word rest := by
      intro mem
      obtain ⟨j,hj,side,same⟩ := (mem_selectedTails word rest x).mp mem
      exact away ((mem_selectedTails word _ x).mpr ⟨j,List.mem_cons_of_mem _ hj,side,same⟩)
    rw [switchedCode_cons base rest i fresh, toggle_successor_away word _ i x grid off]
    exact ih nd offRest

private theorem switched_successor_at_source (word : BraidWord n) (base : Bool) (chosen : List (Fin word.length))
    (nodup : chosen.Nodup) (i : Fin word.length) (hi : i ∈ chosen) (side : Bool) :
    successor (orientedRows word (switchedCode base chosen)) (saddleSource word i side) =
      successor (orientedRows word (fun _ => base)) (saddleSource word i (!side)) := by
  induction chosen with
  | nil => exact (List.not_mem_nil hi).elim
  | cons head rest ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nodup
    rw [switchedCode_cons base rest head fresh]
    rcases List.mem_cons.mp hi with rfl | inRest
    · rw [toggle_successor_at_source]
      refine switched_successor_away word base rest nd _ (saddleSource_valid word i (!side)) fun mem => ?_
      obtain ⟨j,hj,other,same⟩ := (mem_selectedTails word rest _).mp mem
      exact fresh ((saddleSource_injective word same).1.symm ▸ hj)
    · have off (other : Bool) : saddleSource word i side ≠ saddleSource word head other := fun same =>
        fresh ((saddleSource_injective word same).1 ▸ inRest)
      rw [toggle_successor_away word _ head _ (saddleSource_valid word i side) off]
      exact ih nd inRest

/-- Reconnecting the selected cut to its paired heads gives precisely
the successor graph of the simultaneously switched smoothing. -/
theorem selection_completed_perm (word : BraidWord n) (base : Bool) (chosen : List (Fin word.length))
    (nodup : chosen.Nodup) : ((selectionCut word base chosen nodup).completedEdges selectionMate).Perm
      (successorEdges (orientedRows word (switchedCode base chosen))) := by
  let g := selectionCut word base chosen nodup
  let changed := orientedRows word (switchedCode base chosen)
  have inside (a : g.Tail) : successor changed a.val = g.successor (selectionMate a).val := by
    obtain ⟨i,hi,side,rfl⟩ := selectionTail_exists a
    rw [selectionMate_at]
    exact switched_successor_at_source word base chosen nodup i hi side
  have outside (v : Vertex) (hv : v ∈ g.kept) : successor changed v = g.successor v := by
    exact switched_successor_away word base chosen nodup v
      (mem_closedVertices.mp (g.mem_kept.mp hv).1) (g.mem_kept.mp hv).2
  simpa [successorEdges, changed, g, selectionCut] using g.completedEdges_perm selectionMate (successor changed) inside outside

private theorem selection_original_perm (word : BraidWord n) (base : Bool) (chosen : List (Fin word.length))
    (nodup : chosen.Nodup) : ((selectionCut word base chosen nodup).completedEdges id).Perm
      (successorEdges (orientedRows word (fun _ => base))) := by
  let g := selectionCut word base chosen nodup
  simpa [successorEdges, g, selectionCut] using g.completedEdges_perm id g.successor (fun _ => rfl) (fun _ _ => rfl)

private theorem original_quotient_iff (a b : (selectionCut word base chosen nodup).Tail) :
    Connected ((selectionCut word base chosen nodup).quotientEdges id) a.val b.val ↔
      Connected (closedEdges (cornerRows word base)) a.val b.val := by
  let g := selectionCut word base chosen nodup
  exact (g.connected_iff_quotient id a b).symm.trans
    ((BraidFaceQuotient.Face.connected_perm (selection_original_perm word base chosen nodup) a.val b.val).trans
      (connected_iff_successorEdges (orientedRows word (fun _ => base)) a.val b.val).symm)

private def sourceRepPair (word : BraidWord n) (base : Bool) (i : Fin word.length) : Edge :=
  (circleRepresentative (cornerRows word base) (saddleSource word i false),
    circleRepresentative (cornerRows word base) (saddleSource word i true))

private theorem sourceRep_orderEq (word : BraidWord n) (base : Bool) (i : Fin word.length) :
    orderEdge (sourceRepPair word base i) = orderEdge (cornerEdge word base i) := by
  let rs := cornerRows word base
  let a := (i.val, word[i.val].index.val)
  let b := (i.val+1, word[i.val].index.val+1)
  have tail (side : Bool) : saddleSource word i side ∈ closedVertices n rs.length := by
    rw [show rs.length = word.length from cornerRows_length word base]
    exact mem_closedVertices.mpr (saddleSource_valid word i side)
  have left : a ∈ closedVertices n rs.length := by
    rw [show rs.length = word.length from cornerRows_length word base]
    exact mem_closedVertices.mpr ⟨Nat.le_of_lt i.isLt, Nat.le_of_lt word[i.val].index.isLt⟩
  have right : b ∈ closedVertices n rs.length := by
    rw [show rs.length = word.length from cornerRows_length word base]
    exact mem_closedVertices.mpr ⟨i.isLt, word[i.val].index.isLt⟩
  apply orderEdge_eq_iff.mpr
  rcases BraidSaddleConnectivity.sources_match_diagonal _ (rowAt_spec word (fun _ => base) i) with
      ⟨p,q⟩ | ⟨p,q⟩
  · exact .inl (Prod.ext ((connected_iff_circleRepresentative_eq rs (tail false) left).mp p)
      ((connected_iff_circleRepresentative_eq rs (tail true) right).mp q))
  · exact .inr (Prod.ext ((connected_iff_circleRepresentative_eq rs (tail false) right).mp p)
      ((connected_iff_circleRepresentative_eq rs (tail true) left).mp q))

private theorem sourceRepPair_ne (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (i : Fin b.word.length) : (sourceRepPair b.word base i).1 ≠ (sourceRepPair b.word base i).2 := by
  intro same
  have separate := cornerEdge_ne_of_adequate b base adequate i
  rcases orderEdge_eq_iff.mp (sourceRep_orderEq b.word base i) with eq | eq
  · exact separate (eq ▸ same)
  · rw [eq] at same
    exact separate same.symm

private theorem selection_rep_iff (a b : (selectionCut word base chosen nodup).Tail) :
    Connected ((selectionCut word base chosen nodup).quotientEdges id) a.val b.val ↔
      circleRepresentative (cornerRows word base) a.val = circleRepresentative (cornerRows word base) b.val := by
  refine (original_quotient_iff a b).trans (connected_iff_circleRepresentative_eq _ ?_ ?_)
  · rw [cornerRows_length]
    exact (selectionCut word base chosen nodup).tail_vertex_valid a
  · rw [cornerRows_length]
    exact (selectionCut word base chosen nodup).tail_vertex_valid b

/-- Adequacy puts every paired pair of tails on different old circles. -/
theorem selectionMate_separate (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (chosen : List (Fin b.word.length)) (nodup : chosen.Nodup)
    (a : (selectionCut b.word base chosen nodup).Tail) :
    ¬ Connected ((selectionCut b.word base chosen nodup).quotientEdges id) a.val (selectionMate a).val := by
  obtain ⟨i,hi,side,rfl⟩ := selectionTail_exists a
  rw [selectionMate_at, selection_rep_iff]
  have different := sourceRepPair_ne b base adequate i
  cases side
  · exact different
  · exact Ne.symm different

private theorem componentCount_two_of_two_colors (vs : List Vertex) (edges : List Edge)
    (nodup : vs.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs)
    (color : Vertex → Bool) (attains : ∀ c : Bool, ∃ v ∈ vs, color v = c)
    (classes : ∀ u ∈ vs, ∀ v ∈ vs, Connected edges u v ↔ color u = color v) :
    graphComponentCount vs edges = 2 := by
  let target : List Vertex := [(0,0),(0,1)]
  let project (v : Vertex) : Vertex := (0, if color v then 1 else 0)
  have projection : graphComponentCount vs edges = graphComponentCount target [] := by
    apply graphComponentCount_eq_of_projection vs target edges [] nodup (by decide : target.Nodup)
      valid (fun _ h => (List.not_mem_nil h).elim) project
    · intro x _
      cases h : color x <;> simp [project, h, target]
    · intro y hy
      simp only [target, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · obtain ⟨x,hx,c⟩ := attains false
        exact ⟨x,hx,by simp [project,c]⟩
      · obtain ⟨x,hx,c⟩ := attains true
        exact ⟨x,hx,by simp [project,c]⟩
    · intro x hx y hy eq
      apply (classes x hx y hy).mpr
      cases cx : color x <;> cases cy : color y <;> simp_all [project]
    · intro e he
      obtain ⟨hx,hy⟩ := valid e he
      have same := (classes e.1 hx e.2 hy).mp (.edge he)
      rw [show project e.1 = project e.2 by simp [project,same]]
      exact .refl _
    · intro _ h
      exact (List.not_mem_nil h).elim
  exact projection

/-- A nonempty parallel class of cuts in an adequate corner meets
exactly two old circles. -/
theorem selection_parallel_quotient_count (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (chosen : List (Fin b.word.length)) (nodup : chosen.Nodup) (nonempty : chosen ≠ [])
    (parallel : ∃ e : Edge, ∀ i ∈ chosen, orderEdge (cornerEdge b.word base i) = e) :
    let g := selectionCut b.word base chosen nodup
    graphComponentCount g.tails (g.quotientEdges id) = 2 := by
  let g := selectionCut b.word base chosen nodup
  let rs := cornerRows b.word base
  obtain ⟨head, headMem⟩ := List.exists_mem_of_ne_nil chosen nonempty
  obtain ⟨edge, uniform⟩ := parallel
  let pair := sourceRepPair b.word base head
  have different : pair.1 ≠ pair.2 := sourceRepPair_ne b base adequate head
  have cover (x : Vertex) (hx : x ∈ g.tails) : circleRepresentative rs x = pair.1 ∨ circleRepresentative rs x = pair.2 := by
    obtain ⟨i,hi,side,rfl⟩ := (mem_selectedTails b.word chosen x).mp hx
    have same := (sourceRep_orderEq b.word base i).trans ((uniform i hi).trans
      ((uniform head headMem).symm.trans (sourceRep_orderEq b.word base head).symm))
    rcases orderEdge_eq_iff.mp same with same | swapped
    · cases side
      · exact .inl (congrArg Prod.fst same)
      · exact .inr (congrArg Prod.snd same)
    · cases side
      · exact .inr (congrArg Prod.fst swapped)
      · exact .inl (congrArg Prod.snd swapped)
  let color (v : Vertex) := circleRepresentative rs v == pair.1
  have byColor (x : Vertex) (hx : x ∈ g.tails) :
      circleRepresentative rs x = if color x then pair.1 else pair.2 := by
    rcases cover x hx with left | right
    · simp [color, left]
    · simp [color, right, beq_eq_false_iff_ne.mpr (Ne.symm different)]
  have valid (e : Edge) (he : e ∈ g.quotientEdges id) : e.1 ∈ g.tails ∧ e.2 ∈ g.tails := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp he
    exact ⟨t.property, (g.nextTail t).property⟩
  apply componentCount_two_of_two_colors g.tails (g.quotientEdges id) g.tails_nodup valid color
  · intro value
    cases value
    · let t := selectionTail (base := base) (nodup := nodup) head headMem true
      exact ⟨t.val,t.property,beq_eq_false_iff_ne.mpr (Ne.symm different)⟩
    · let t := selectionTail (base := base) (nodup := nodup) head headMem false
      exact ⟨t.val,t.property,beq_self_eq_true _⟩
  · intro x hx y hy
    have connected : Connected (g.quotientEdges id) x y ↔
        circleRepresentative rs x = circleRepresentative rs y :=
      selection_rep_iff (base := base) (nodup := nodup) ⟨x,hx⟩ ⟨y,hy⟩
    exact connected.trans ⟨fun h => by simp [color, h], fun h => by rw [byColor x hx, byColor y hy, h]⟩

private theorem selectedTails_length (word : BraidWord n) (chosen : List (Fin word.length)) :
    (selectedTails word chosen).length = 2 * chosen.length := by
  induction chosen with
  | nil => rfl
  | cons i rest ih =>
    change ([saddleSource word i false, saddleSource word i true] ++ selectedTails word rest).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

/-- Reversing the next-tail order gives the saturated circle count for
the corresponding parallel selection in the concrete braid. -/
theorem parallel_selection_count_of_reversed_order (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (chosen : List (Fin b.word.length)) (nodup : chosen.Nodup) (nonempty : chosen ≠ [])
    (parallel : ∃ e : Edge, ∀ i ∈ chosen, orderEdge (cornerEdge b.word base i) = e) :
    let g := selectionCut b.word base chosen nodup
    (∀ a, g.nextTail (selectionMate (g.nextTail a)) = selectionMate a) →
    componentCount (rows b.word (switchedCode base chosen)) + 2 =
      componentCount (cornerRows b.word base) + chosen.length := by
  dsimp only
  intro reverse
  let g := selectionCut b.word base chosen nodup
  have original : graphComponentCount g.vertices (g.completedEdges id) = componentCount (cornerRows b.word base) := by
    change _ = componentCount ((orientedRows b.word (fun _ => base)).map toRouting)
    rw [componentCount_eq_successorGraph, orientedRows_length]
    exact graphComponentCount_perm _ g.vertices_nodup (fun _ => g.completed_valid id)
      (selection_original_perm b.word base chosen nodup)
  have switched : graphComponentCount g.vertices (g.completedEdges selectionMate) =
      componentCount (rows b.word (switchedCode base chosen)) := by
    rw [rows, componentCount_eq_successorGraph, orientedRows_length]
    exact graphComponentCount_perm _ g.vertices_nodup (fun _ => g.completed_valid selectionMate)
      (selection_completed_perm b.word base chosen nodup)
  have count := g.parallel_count_of_reversed_nextTail selectionMate selectionMate_involutive reverse
    (selectionMate_separate b base adequate chosen nodup)
    (selection_parallel_quotient_count b base adequate chosen nodup nonempty parallel)
  have length : g.tails.length = 2 * chosen.length := selectedTails_length b.word chosen
  rw [switched, original, length] at count
  omega

/-- The remaining order property for all nonempty parallel selections
at a corner. -/
def ParallelCutOrdersReverse (b : Braid) (base : Bool) : Prop :=
  ∀ (chosen : List (Fin b.word.length)) (nodup : chosen.Nodup), chosen ≠ [] →
    (∃ e : Edge, ∀ i ∈ chosen, orderEdge (cornerEdge b.word base i) = e) →
    let g := selectionCut b.word base chosen nodup
    ∀ a, g.nextTail (selectionMate (g.nextTail a)) = selectionMate a

theorem parallel_count_saturated_of_reversed_cut_order (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (reverse : ParallelCutOrdersReverse b base) : ParallelCountSaturated b base := by
  intro bits nonempty parallel
  have nodup : (selectedCrossings base bits).Nodup := (List.nodup_finRange _).filter _
  have count := parallel_selection_count_of_reversed_order b base adequate (selectedCrossings base bits)
    nodup nonempty parallel (reverse _ nodup nonempty parallel)
  rwa [switchedCode_selectedCrossings] at count

/-- The reversed cut-order statement is sufficient for detection at
either adequate corner. -/
theorem detects_for_adequate_corner_of_reversed_cut_order (b : Braid) (knot : IsKnot b) (base : Bool)
    (adequate : IsAdequateAt b base) (reverse : ParallelCutOrdersReverse b base)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_adequate_corner_of_second_coefficient b knot base adequate unit
    (adequate_second_coefficient_of_parallel_count b base adequate
      (parallel_count_saturated_of_reversed_cut_order b base adequate reverse))

end Jones.Khovanov.Adequacy
