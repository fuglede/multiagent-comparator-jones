import Proofs.SplitConflictParity

/-! Count the merges of all-loop selections by the rank of the conflict columns. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph ResolutionComponents DirectedCutComponents
open scoped Classical

/-- A Boolean entry of the bipartite loop conflict matrix. -/
noncomputable def cornerConflictEntry (b : Braid) (base : Bool) (i j : Fin b.word.length) : Bool :=
  decide (CornerLoopConflict b base i j)

/-- The given column is an XOR sum of columns from `available`.
Repetitions in a witness contribute only their parity. -/
def CornerConflictColumnSpan (b : Braid) (base : Bool) (left available : List (Fin b.word.length))
    (j : Fin b.word.length) : Prop :=
  ∃ used : List (Fin b.word.length), used ⊆ available ∧ ∀ i ∈ left,
    xorSum (cornerConflictEntry b base i) used = cornerConflictEntry b base i j

/-- Scan the remaining columns, counting a column when it is outside
the span of its predecessors. -/
noncomputable def cornerConflictRankFrom (b : Braid) (base : Bool) (left : List (Fin b.word.length)) :
    List (Fin b.word.length) → List (Fin b.word.length) → Nat
  | _, [] => 0
  | available, j :: rest => (if CornerConflictColumnSpan b base left available j then 0 else 1) +
    cornerConflictRankFrom b base left (available ++ [j]) rest

noncomputable def cornerConflictRank (b : Braid) (base : Bool) (left right : List (Fin b.word.length)) : Nat :=
  cornerConflictRankFrom b base left [] right

theorem cornerConflictRankFrom_append (b : Braid) (base : Bool)
    (left seen initial added : List (Fin b.word.length)) :
    cornerConflictRankFrom b base left seen (initial ++ added) =
      cornerConflictRankFrom b base left seen initial +
        cornerConflictRankFrom b base left (seen ++ initial) added := by
  induction initial generalizing seen with
  | nil => simp [cornerConflictRankFrom]
  | cons j rest ih =>
    simp only [List.cons_append, cornerConflictRankFrom, ih, List.append_assoc, List.nil_append]
    omega

/-- Already-spanned columns add nothing to the rank scan. -/
theorem rankFrom_zero_of_spanned (b : Braid) (base : Bool) (left basis available pending : List (Fin b.word.length))
    (kept : basis ⊆ available) (spanned : ∀ x ∈ pending, CornerConflictColumnSpan b base left basis x) :
    cornerConflictRankFrom b base left available pending = 0 := by
  induction pending generalizing available with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨used, subset, equal⟩ := spanned x List.mem_cons_self
    have span : CornerConflictColumnSpan b base left available x := ⟨used, fun _ h => kept (subset h), equal⟩
    rw [cornerConflictRankFrom, ite_eq_left span, Nat.zero_add]
    exact ih _ (fun _ h => List.mem_append_left _ (kept h)) (fun y h => spanned y (List.mem_cons_of_mem _ h))

private theorem cornerConflictRankFrom_le_length (b : Braid) (base : Bool)
    (left seen cols : List (Fin b.word.length)) :
    cornerConflictRankFrom b base left seen cols ≤ cols.length := by
  induction cols generalizing seen with
  | nil => simp [cornerConflictRankFrom]
  | cons j rest ih =>
    have remaining := ih (seen ++ [j])
    rw [cornerConflictRankFrom, List.length_cons]
    split <;> omega

private theorem cornerConflictRank_append_bounds (b : Braid) (base : Bool)
    (left right added : List (Fin b.word.length)) :
    cornerConflictRank b base left right ≤ cornerConflictRank b base left (right ++ added) ∧
      cornerConflictRank b base left (right ++ added) ≤ cornerConflictRank b base left right + added.length := by
  unfold cornerConflictRank
  rw [cornerConflictRankFrom_append]
  have cap := cornerConflictRankFrom_le_length b base left ([] ++ right) added
  omega

theorem cornerConflictEntry_eq_split_xor (b : Braid) (base : Bool) {i j : Fin b.word.length}
    (hi : CornerLoop b base i) (hj : CornerLoop b base j) (ne : i ≠ j) :
    cornerConflictEntry b base i j =
      (singletonSplitBit b (fun _ => base) i (crossingDiagonal b j).1 ^^
        singletonSplitBit b (fun _ => base) i (crossingDiagonal b j).2) := by
  have initial := (cornerLoop_iff_tails b base i).mp hi
  have ends := crossingDiagonal_endpoints b j
  have before := (crossingDiagonal_connected_iff_loop b (fun _ => base) j).mpr ((cornerLoop_iff_tails b base j).mp hj)
  have bits := singletonSplitBit_eq_iff b (fun _ => base) i initial ends.1 ends.2 before
  have shape : switchedCode base [i] = toggle (fun _ => base) i := by
    funext k
    simp [switchedCode, toggle]
  apply Bool.eq_iff_iff.mpr
  unfold cornerConflictEntry
  rw [decide_eq_true_eq, bne_iff_ne]
  change CornerLoopConflict b base i j ↔ ¬ (singletonSplitBit b (fun _ => base) i (crossingDiagonal b j).1 =
    singletonSplitBit b (fun _ => base) i (crossingDiagonal b j).2)
  rw [bits, crossingDiagonal_connected_iff_loop, ← shape]
  simp [CornerLoopConflict, hi, hj, ne, LoopAt, LoopsCompatible]

private theorem xorSum_map (xs : List α) (g : α → β) (f : β → Bool) :
    xorSum f (xs.map g) = xorSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, xorSum, ih]

private theorem exists_preimage_list (f : α → β) (source : List α) (used : List β)
    (subset : used ⊆ source.map f) : ∃ xs : List α, xs ⊆ source ∧ xs.map f = used := by
  induction used with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons e rest ih =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (subset List.mem_cons_self)
    obtain ⟨xs, smaller, rfl⟩ := ih (fun _ h => subset (List.mem_cons_of_mem _ h))
    exact ⟨x :: xs, fun _ h => (List.mem_cons.mp h).elim (fun h => h ▸ hx) (@smaller _), rfl⟩

private theorem distinct_of_opposite_corner_tags {b : Braid} {base side : Bool} {i j : Fin b.word.length}
    (hi : crossingTag b base i = side) (hj : crossingTag b base j = !side) : i ≠ j := by
  intro same
  have opposite := hi.symm.trans (same ▸ hj)
  cases side <;> contradiction

/-- In the split smoothing, an added right-side diagonal joins an old
component exactly when its column lies outside the span of the earlier
right-side conflict columns. -/
theorem connected_corner_diagonal_iff_conflict_span (b : Braid) (base side : Bool)
    (left available : List (Fin b.word.length)) (nd : left.Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (availableSide : ∀ k ∈ available, CornerLoop b base k ∧ crossingTag b base k = !side)
    (j : Fin b.word.length) (loopJ : CornerLoop b base j) (tagJ : crossingTag b base j = !side) :
    Connected (closedEdges (rows b.word (switchedCode base left)) ++ available.map (crossingDiagonal b))
      (crossingDiagonal b j).1 (crossingDiagonal b j).2 ↔ CornerConflictColumnSpan b base left available j := by
  let diagonal := crossingDiagonal b
  let bits : Fin b.word.length → Bool := fun _ => base
  have original (i) (loop : CornerLoop b base i) :
      Connected (closedEdges (rows b.word bits)) (diagonal i).1 (diagonal i).2 :=
    (crossingDiagonal_connected_iff_loop b bits i).mpr ((cornerLoop_iff_tails b base i).mp loop)
  have eq := connected_added_edges_iff_split_column_sum b bits side left nd
    (fun i hi => (leftSide i hi).2) (fun i hi => (cornerLoop_iff_tails b base i).mp (leftSide i hi).1)
    (available.map diagonal) (fun e mem => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
      exact original k (availableSide k hk).1) (original j loopJ)
  have entry (i) (hi : i ∈ left) (k) (loopK : CornerLoop b base k) (tagK : crossingTag b base k = !side) :
      cornerConflictEntry b base i k =
        (singletonSplitBit b bits i (diagonal k).1 ^^ singletonSplitBit b bits i (diagonal k).2) :=
    cornerConflictEntry_eq_split_xor b base (leftSide i hi).1 loopK
      (distinct_of_opposite_corner_tags (leftSide i hi).2 tagK)
  refine eq.trans ⟨?_, ?_⟩
  · rintro ⟨used, subset, equal⟩
    obtain ⟨columns, listed, rfl⟩ := exists_preimage_list diagonal available used subset
    refine ⟨columns, listed, fun i hi => ?_⟩
    rw [entry i hi j loopJ tagJ, ← equal i hi, xorSum_map]
    exact xorSum_congr columns fun k hk => entry i hi k (availableSide k (listed hk)).1 (availableSide k (listed hk)).2
  · rintro ⟨columns, listed, equal⟩
    refine ⟨columns.map diagonal, ?_, ?_⟩
    · intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact List.mem_map.mpr ⟨k, listed hk, rfl⟩
    · intro i hi
      rw [← entry i hi j loopJ tagJ, ← equal i hi, xorSum_map]
      exact xorSum_congr columns fun k hk => (entry i hi k (availableSide k (listed hk)).1 (availableSide k (listed hk)).2).symm

private theorem graphComponentCount_append_connected (vertices : List Vertex) (edges : List Edge) (e : Edge)
    (nd : vertices.Nodup) (valid : ∀ f ∈ edges, f.1 ∈ vertices ∧ f.2 ∈ vertices)
    (ends : e.1 ∈ vertices ∧ e.2 ∈ vertices) (path : Connected edges e.1 e.2) :
    graphComponentCount vertices (edges ++ [e]) = graphComponentCount vertices edges := by
  refine graphComponentCount_congr _ _ _ nd ?_ valid ?_
  · intro f mem
    rcases List.mem_append.mp mem with original | added
    · exact valid f original
    · exact (List.mem_singleton.mp added).symm ▸ ends
  · intro x y
    constructor
    · intro addedPath
      apply addedPath.map id _ _
      intro f mem
      rcases List.mem_append.mp mem with original | added
      · exact .edge original
      · exact (List.mem_singleton.mp added).symm ▸ path
    · exact fun h => h.map id _ _ (fun _ mem => .edge (List.mem_append_left _ mem))

private theorem graphComponentCount_add_conflict_rank (b : Braid) (base side : Bool)
    (left available remaining : List (Fin b.word.length)) (nd : left.Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ available ++ remaining, CornerLoop b base j ∧ crossingTag b base j = !side) :
    let vertices := closedVertices b.gaps b.word.length
    let initial := closedEdges (rows b.word (switchedCode base left))
    graphComponentCount vertices (initial ++ (available ++ remaining).map (crossingDiagonal b)) +
      cornerConflictRankFrom b base left available remaining =
    graphComponentCount vertices (initial ++ available.map (crossingDiagonal b)) := by
  let vertices := closedVertices b.gaps b.word.length
  let initial := closedEdges (rows b.word (switchedCode base left))
  let diagonal := crossingDiagonal b
  have initialValid (e : Edge) (mem : e ∈ initial) : e.1 ∈ vertices ∧ e.2 ∈ vertices := by
    simpa [initial, vertices, rows] using closedEdges_endpoints mem
  induction remaining generalizing available with
  | nil => simp [cornerConflictRankFrom]
  | cons j rest ih =>
    let current := initial ++ available.map diagonal
    have splitValid (e : Edge) (mem : e ∈ current) : e.1 ∈ vertices ∧ e.2 ∈ vertices := by
      rcases List.mem_append.mp mem with old | added
      · exact initialValid e old
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp added
        exact crossingDiagonal_endpoints b k
    have jSide := rightSide j (List.mem_append_right _ List.mem_cons_self)
    have join := connected_corner_diagonal_iff_conflict_span b base side left available nd leftSide
      (fun k hk => rightSide k (List.mem_append_left _ hk)) j jSide.1 jSide.2
    have countOne : graphComponentCount vertices (current ++ [diagonal j]) +
        (if CornerConflictColumnSpan b base left available j then 0 else 1) = graphComponentCount vertices current := by
      by_cases span : CornerConflictColumnSpan b base left available j
      · rw [ite_eq_left span, Nat.add_zero]
        exact graphComponentCount_append_connected vertices current (diagonal j) (closedVertices_nodup _ _)
          splitValid (crossingDiagonal_endpoints b j) (join.mpr span)
      · rw [ite_eq_right span]
        exact graphComponentCount_append_bridge vertices current (closedVertices_nodup _ _) splitValid
          (crossingDiagonal_endpoints b j).1 (crossingDiagonal_endpoints b j).2 (fun h => span (join.mp h))
    have countRest := ih (available ++ [j]) (by simpa [List.append_assoc] using rightSide)
    change graphComponentCount vertices (initial ++ (available ++ j :: rest).map diagonal) +
      cornerConflictRankFrom b base left available (j :: rest) = graphComponentCount vertices current
    change graphComponentCount vertices (initial ++ ((available ++ [j]) ++ rest).map diagonal) +
      cornerConflictRankFrom b base left (available ++ [j]) rest =
        graphComponentCount vertices (initial ++ (available ++ [j]).map diagonal) at countRest
    simp only [cornerConflictRankFrom, List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
      List.map_nil, current] at countRest countOne ⊢
    omega

/-- For a selection of corner loops from both sides, the number of
merges equals the number of right conflict columns that enlarge their
predecessors' span. -/
theorem corner_loop_switch_count_eq_conflict_rank (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    componentCount (rows b.word (switchedCode base (left ++ right))) +
      2 * cornerConflictRank b base left right = componentCount (cornerRows b.word base) + (left ++ right).length := by
  let bits : Fin b.word.length → Bool := fun _ => base
  have distinct := List.nodup_append.mp nd
  have sideLoops (i) (hi : i ∈ left) : LoopAt b bits i ∧ smoothingTag b bits i = side :=
    ⟨(cornerLoop_iff_tails b base i).mp (leftSide i hi).1, (leftSide i hi).2⟩
  have split := same_side_loops_split_from b bits left distinct.1 side
    (fun i hi => (sideLoops i hi).2) (fun i hi => (sideLoops i hi).1)
  have switched := two_side_switch_count b bits side left right nd sideLoops (fun i hi => (rightSide i hi).2)
  have ranked := graphComponentCount_add_conflict_rank b base side left [] right distinct.1 leftSide (by simpa using rightSide)
  simp only [List.nil_append, List.map_nil, List.append_nil] at ranked
  have original : graphComponentCount (closedVertices b.gaps b.word.length)
      (closedEdges (rows b.word (switchedCode base left))) = componentCount (rows b.word (switchedCode base left)) := by
    rw [← closedComponents_length, closedComponents]
    simp [graphComponentCount, rows]
  rw [original] at ranked
  change componentCount (rows b.word (switchedCode base left)) = componentCount (cornerRows b.word base) + left.length at split
  change componentCount (rows b.word (switchedCode base (left ++ right))) + (componentCount (cornerRows b.word base) + left.length) =
    2 * graphComponentCount (closedVertices b.gaps b.word.length)
      (singletonSplitGraph b bits left ++ right.map (crossingDiagonal b)) + right.length at switched
  have projection := graphComponentCount_after_maximal_switches b bits left distinct.1 split
    (right.map (crossingDiagonal b)) (fun e mem => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      exact crossingDiagonal_endpoints b i)
  rw [← projection] at switched
  change componentCount (rows b.word (switchedCode base (left ++ right))) + (componentCount (cornerRows b.word base) + left.length) =
    2 * graphComponentCount (closedVertices b.gaps b.word.length)
      (closedEdges (rows b.word (switchedCode base left)) ++ right.map (crossingDiagonal b)) + right.length at switched
  rw [split] at ranked
  rw [cornerConflictRank, List.length_append]
  omega

/-- Reordering either side of a realizable loop conflict matrix leaves
the rank unchanged. -/
theorem cornerConflictRank_eq_of_side_perms (b : Braid) (base side : Bool)
    {left right otherLeft otherRight : List (Fin b.word.length)}
    (leftPerm : left.Perm otherLeft) (rightPerm : right.Perm otherRight) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    cornerConflictRank b base left right = cornerConflictRank b base otherLeft otherRight := by
  have order := leftPerm.append rightPerm
  have first := corner_loop_switch_count_eq_conflict_rank b base side left right nd leftSide rightSide
  have second := corner_loop_switch_count_eq_conflict_rank b base side otherLeft otherRight (order.nodup_iff.mp nd)
    (fun i hi => leftSide i (leftPerm.mem_iff.mpr hi)) (fun j hj => rightSide j (rightPerm.mem_iff.mpr hj))
  rw [switched_of_perm base order, order.length_eq] at first
  omega

/-- Transposing a realizable loop conflict matrix leaves its rank unchanged. -/
theorem cornerConflictRank_transpose (b : Braid) (base side : Bool)
    {left right : List (Fin b.word.length)} (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side) :
    cornerConflictRank b base right left = cornerConflictRank b base left right := by
  have swap : (left ++ right).Perm (right ++ left) := List.perm_append_comm
  have count := corner_loop_switch_count_eq_conflict_rank b base side left right nd leftSide rightSide
  have flipped := corner_loop_switch_count_eq_conflict_rank b base (!side) right left (swap.nodup_iff.mp nd)
    rightSide (fun i hi => by simpa using leftSide i hi)
  rw [switched_of_perm base swap, swap.length_eq] at count
  omega

/-- Deleting rows and columns cannot increase the rank or decrease it by
more than the total number of deleted indices. -/
theorem cornerConflictRank_sublist_bounds (b : Braid) (base side : Bool)
    {left right a c : List (Fin b.word.length)} (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (la : a.Sublist left) (rc : c.Sublist right) :
    cornerConflictRank b base a c ≤ cornerConflictRank b base left right ∧
      cornerConflictRank b base left right ≤ cornerConflictRank b base a c +
        (left.length + right.length - (a.length + c.length)) := by
  obtain ⟨moreLeft, lp⟩ := la.exists_perm_append
  obtain ⟨moreRight, rp⟩ := rc.exists_perm_append
  have lSize := lp.length_eq
  have rSize := rp.length_eq
  simp only [List.length_append] at lSize rSize
  have ordered := cornerConflictRank_eq_of_side_perms b base side lp rp nd leftSide rightSide
  have transFull := cornerConflictRank_transpose b base side ((lp.append rp).nodup_iff.mp nd)
    (fun i hi => leftSide i (lp.mem_iff.mpr hi)) (fun j hj => rightSide j (rp.mem_iff.mpr hj))
  have addLeft := cornerConflictRank_append_bounds b base (c ++ moreRight) a moreLeft
  have addRight := cornerConflictRank_append_bounds b base a c moreRight
  rw [transFull, ← ordered] at addLeft
  have transMiddle := cornerConflictRank_transpose b base side
    (((List.Perm.refl a).append rp).nodup_iff.mp ((la.append (List.Sublist.refl right)).nodup nd))
    (fun i hi => leftSide i (la.subset hi)) (fun j hj => rightSide j (rp.mem_iff.mpr hj))
  rw [transMiddle] at addLeft
  omega

end Jones.Khovanov.Adequacy
