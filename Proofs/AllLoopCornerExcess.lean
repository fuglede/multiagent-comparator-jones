import Proofs.IsolatedCompleteLoopCorner
import Proofs.IsolatedLoopPersistence

/-! Relate the all-loop conflict graph to the crossing excess of the braid. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ResolutionComponents SmoothingOrientation ComponentGraph
open scoped Classical

private def verticalCode (b : Braid) (i : Fin b.word.length) : Bool :=
  b.word[i.val].sign == .negative

/-- The crossings that must be switched to reach the vertical resolution. -/
def cornerCapCrossings (b : Braid) (base : Bool) : List (Fin b.word.length) :=
  selectedCrossings base (verticalCode b)

private theorem vertical_code_height (b : Braid) : codeHeight (verticalCode b) = negativeCrossings b.word := by
  have entries := List.map_ofFn (f := fun i : Fin b.word.length => b.word[i.val])
    (g := fun c => c.sign == .negative)
  rw [List.ofFn_getElem] at entries
  change b.word.map (fun c => c.sign == .negative) = List.ofFn (verticalCode b) at entries
  rw [codeHeight, ← entries, List.countP_map, List.countP_eq_length_filter]
  rfl

theorem cornerCapCrossings_length (b : Braid) (base : Bool) :
    (cornerCapCrossings b base).length =
      if base then b.word.length - negativeCrossings b.word else negativeCrossings b.word := by
  rw [cornerCapCrossings, selectedCrossings_length, vertical_code_height]

private theorem vertical_resolution_rows (b : Braid) : ∀ r ∈ rows b.word (verticalCode b), r.2 = .vertical := by
  intro r hr
  unfold rows orientedRows at hr
  obtain ⟨_, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  cases h : b.word[i.val].sign <;> simp [toRouting, atCrossing, verticalCode, h]

private theorem vertical_resolution_circles (b : Braid) : componentCount (rows b.word (verticalCode b)) = b.gaps + 1 :=
  componentCount_all_vertical _ (vertical_resolution_rows b)

/-- Isolated loops in an all-loop corner must be cap-and-cup smoothings.
A vertical isolated loop would persist to the all-vertical resolution,
where the two ends of the crossing lie in different columns. -/
theorem isolated_corner_mem_caps (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) {i : Fin b.word.length}
    (isolated : IsolatedCornerLoop b base i) : i ∈ cornerCapCrossings b base := by
  apply Classical.byContradiction
  intro omitted
  have loop := isolated_corner_loop_survives_switches b base (cornerCapCrossings b base) isolated omitted
    (fun j _ => allLoops j)
  rw [show switchedCode base (cornerCapCrossings b base) = verticalCode b from
    switchedCode_selectedCrossings base (verticalCode b)] at loop
  have connected := (crossingDiagonal_connected_iff_loop b (verticalCode b) i).mpr loop
  have column := vertical_connected_column _ (vertical_resolution_rows b) connected
  simp [crossingDiagonal] at column

/-- An isolated crossing at an all-loop corner is the only letter at
its braid generator. The vertical resolution refines the partition
obtained by switching the isolated crossing, and any second crossing
at the same generator would connect across that partition. -/
theorem isolated_corner_generator_unique (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) {i j : Fin b.word.length}
    (isolated : IsolatedCornerLoop b base i)
    (same : b.word[i.val].index = b.word[j.val].index) : i = j := by
  apply Classical.byContradiction
  intro distinct
  let caps := cornerCapCrossings b base
  let rest := caps.erase i
  let bits : Fin b.word.length → Bool := fun _ => base
  let first := toggle bits i
  have keep : i ∈ caps := isolated_corner_mem_caps b base allLoops isolated
  have capsND : caps.Nodup := (List.nodup_finRange _).filter _
  have listed (x) : x ∈ rest ↔ x ≠ i ∧ x ∈ caps := List.Nodup.mem_erase_iff capsND
  have order : (rest ++ [i]).Perm caps := List.perm_append_comm.trans (List.perm_cons_erase keep).symm
  have head : switchedCodeFrom bits [i] = first := switchedCode_cons base [] i (by simp)
  have code : switchedCodeFrom first rest = verticalCode b := by
    calc
      _ = switchedCodeFrom bits (rest ++ [i]) := by
        rw [← head, switchedFrom_append bits rest [i] (order.nodup_iff.mpr capsND)]
      _ = switchedCode base caps := switched_of_perm base order
      _ = verticalCode b := switchedCode_selectedCrossings base (verticalCode b)
  have compatible {x} (different : x ≠ i) : LoopAt b first x := by
    have h := isolated.2 x different (allLoops x)
    have single : switchedCode base [i] = first := head
    simpa only [LoopsCompatible, single, LoopAt] using h
  have refines {x y : Vertex} (h : Connected (closedEdges (rows b.word (verticalCode b))) x y) :
      Connected (closedEdges (rows b.word first)) x y := by
    rw [← code] at h
    exact loop_switches_refine_components b first rest (fun k hk => compatible ((listed k).mp hk).1) h
  have rowLength : (rows b.word (verticalCode b)).length = b.word.length := by simp [rows]
  have alongColumn {x y : Vertex} (hx : x ∈ closedVertices b.gaps b.word.length)
      (hy : y ∈ closedVertices b.gaps b.word.length) (eq : x.2 = y.2) :
      Connected (closedEdges (rows b.word first)) x y := by
    apply refines
    exact vertical_connected_of_same_column _ (vertical_resolution_rows b) (rowLength ▸ hx) (rowLength ▸ hy) eq
  have endsI := crossingDiagonal_endpoints b i
  have endsJ := crossingDiagonal_endpoints b j
  have left := alongColumn endsI.1 endsJ.1 (congrArg Fin.val same)
  have right := alongColumn endsJ.2 endsI.2 (congrArg (fun x : Fin b.gaps => x.val + 1) same.symm)
  have acrossJ := (crossingDiagonal_connected_iff_loop b first j).mpr (compatible (fun eq => distinct eq.symm))
  have acrossI := (crossingDiagonal_connected_iff_loop b first i).mp (left.trans (acrossJ.trans right))
  have split := (toggle_splits_iff b.word bits i).mpr ((cornerLoop_iff_tails b base i).mp isolated.1)
  exact (split_partitions b.word bits i split).1 acrossI

theorem isolated_corner_generator_count_one (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) {i : Fin b.word.length}
    (isolated : IsolatedCornerLoop b base i) : (b.word.map Crossing.index).count b.word[i.val].index = 1 := by
  let indexAt (j : Fin b.word.length) := b.word[j.val].index
  let all := List.finRange b.word.length
  let same := fun j => indexAt j == indexAt i
  have indexList : all.map indexAt = b.word.map Crossing.index := by
    change (List.ofFn id).map indexAt = _
    rw [List.map_ofFn]
    have mapped := List.map_ofFn (g := Crossing.index) (f := fun j : Fin b.word.length => b.word[j.val])
    rw [List.ofFn_getElem] at mapped
    exact mapped.symm
  have fiber : (all.filter same).Perm [i] := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro j
    simp only [List.mem_filter, same, beq_iff_eq, List.mem_finRange, true_and, List.mem_singleton]
    exact ⟨fun h => (isolated_corner_generator_unique b base allLoops isolated h.symm).symm, fun h => h ▸ rfl⟩
  have length := fiber.length_eq
  change (b.word.map Crossing.index).count (indexAt i) = 1
  rw [← indexList, List.count_eq_length_filter, List.filter_map, List.length_map]
  exact length

/-- If a crossing remains after selecting a list of isolated crossings,
it occupies a gap that is distinct from every gap in that list. -/
theorem isolated_corner_loops_length_lt_gaps_of_remaining_crossing (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (removed : List (Fin b.word.length)) (nd : removed.Nodup)
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i) {j : Fin b.word.length} (remaining : j ∉ removed) :
    removed.length < b.gaps := by
  let indexAt (i : Fin b.word.length) := b.word[i.val].index
  have distinct : (removed.map indexAt).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem (fun {x y} hx _ ne eq => ne (isolated_corner_generator_unique b base allLoops (isolated x hx) eq))
  have fresh : indexAt j ∉ removed.map indexAt := by
    intro h
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp h
    exact remaining ((isolated_corner_generator_unique b base allLoops (isolated i hi) eq) ▸ hi)
  have count := (List.nodup_cons.mpr ⟨fresh, distinct⟩).length_le_of_subset
    (show (indexAt j :: removed.map indexAt) ⊆ List.finRange b.gaps from fun x _ => List.mem_finRange x)
  rw [List.length_cons, List.length_map, List.length_finRange] at count
  omega

/-- At an all-loop corner, the number of distinct isolated crossings is
indexAt most the number of gaps. All of them split in passing to the vertical
resolution, which has one circle per strand. -/
theorem isolated_corner_loops_length_le_gaps (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) (removed : List (Fin b.word.length))
    (nd : removed.Nodup) (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i) : removed.length ≤ b.gaps := by
  let caps := cornerCapCrossings b base
  let marked := fun x => decide (x ∈ removed)
  let rest := caps.filter fun x => !marked x
  have subset : removed ⊆ caps := fun i hi => isolated_corner_mem_caps b base allLoops (isolated i hi)
  have capsND : caps.Nodup := (List.nodup_finRange _).filter _
  have selected : removed.Perm (caps.filter marked) := by
    apply (List.perm_ext_iff_of_nodup nd (capsND.filter _)).mpr
    intro i
    simp only [List.mem_filter, marked, decide_eq_true_eq]
    exact ⟨fun h => ⟨subset h, h⟩, And.right⟩
  have order : (removed ++ rest).Perm caps := (selected.append_right _).trans (List.filter_append_perm marked caps)
  have splits := circleCount_switch_isolated_append b base removed rest
    (order.nodup_iff.mpr capsND) isolated (fun j _ => allLoops j)
  rw [switched_of_perm base order, show switchedCode base caps = verticalCode b from
      switchedCode_selectedCrossings base (verticalCode b), vertical_resolution_circles] at splits
  let remaining := rows b.word (switchedCode base rest)
  obtain ⟨block, member, _, _⟩ := marked_vertex_unique_block remaining
  have positive : 0 < componentCount remaining := by
    rw [← closedComponents_length]
    exact List.length_pos_of_mem member
  change b.gaps + 1 = componentCount remaining + removed.length at splits
  omega

/-- The crossings left after omitting every isolated corner loop. -/
noncomputable def cornerNonisolatedCrossings (b : Braid) (base : Bool) : List (Fin b.word.length) :=
  (List.finRange b.word.length).filter fun i => !decide (IsolatedCornerLoop b base i)

/-- Crossing excess is bounded by the number of nonisolated crossings
at any all-loop corner. -/
theorem crossing_excess_le_nonisolated_crossings (b : Braid) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    b.word.length ≤ b.gaps + (cornerNonisolatedCrossings b base).length := by
  let iso := fun i : Fin b.word.length => decide (IsolatedCornerLoop b base i)
  let all := List.finRange b.word.length
  let removed := all.filter iso
  have size := (List.filter_append_perm iso all).length_eq
  change (removed ++ cornerNonisolatedCrossings b base).length = all.length at size
  rw [List.length_append, show all.length = b.word.length from List.length_finRange] at size
  have gaps := isolated_corner_loops_length_le_gaps b base allLoops removed ((List.nodup_finRange _).filter _)
    (fun i h => of_decide_eq_true (List.mem_filter.mp h).2)
  omega

/-- With one initial circle, the raw corner degree is determined by the
number of cap-and-cup smoothings. -/
theorem cornerQuantum_of_one_circle (b : Braid) (base : Bool)
    (oneCircle : componentCount (cornerRows b.word base) = 1) :
    let capCount : Int := (cornerCapCrossings b base).length
    cornerQuantum b base = if base then 3 * capCount - b.word.length else b.word.length - 3 * capCount := by
  have writhe := length_eq_writhe_add b.word
  have negBound : negativeCrossings b.word ≤ b.word.length := List.length_filter_le _ _
  dsimp only
  rw [cornerCapCrossings_length]
  cases base <;> simp only [cornerRows] at oneCircle <;>
    simp only [cornerQuantum, Bool.false_eq_true, ite_false, ite_true, lowerDegree, upperDegree,
      freeCircles_const_code, oneCircle, Nat.sub_self, Int.natCast_zero, quantumShift, homologicalDegree] <;> omega

/-- Switching precisely the caps gives one circle in each column. -/
theorem cornerCaps_switch_componentCount (b : Braid) (base : Bool) :
    componentCount (rows b.word (switchedCode base (cornerCapCrossings b base))) = b.gaps + 1 := by
  rw [show switchedCode base (cornerCapCrossings b base) = verticalCode b from
    switchedCode_selectedCrossings base (verticalCode b), vertical_resolution_circles]

/-- The number of caps in a one-circle corner equals the braid gaps
plus twice the number of merges encountered on the way to the vertical resolution. -/
theorem cornerCaps_eq_gaps_add_twice_merges (b : Braid) (base : Bool)
    (oneCircle : componentCount (cornerRows b.word base) = 1) :
    ∃ merges, (cornerCapCrossings b base).length = b.gaps + 2 * merges := by
  have nd : (cornerCapCrossings b base).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨merges, loss⟩ := switchedFrom_deficit_even b (fun _ => base) (cornerCapCrossings b base) nd
  change componentCount (rows b.word (switchedCode base (cornerCapCrossings b base))) + 2 * merges =
    componentCount (cornerRows b.word base) + (cornerCapCrossings b base).length at loss
  rw [cornerCaps_switch_componentCount, oneCircle] at loss
  exact ⟨merges, by omega⟩

theorem cornerCaps_le_gaps_add_two_of_no_cap_conflict_minor (b : Braid) (base : Bool)
    (oneCircle : componentCount (cornerRows b.word base) = 1)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (noMinor : ¬ HasNonzeroConflictMinor b base (cornerCapCrossings b base)) :
    (cornerCapCrossings b base).length ≤ b.gaps + 2 := by
  let caps := cornerCapCrossings b base
  have nd : caps.Nodup := (List.nodup_finRange _).filter _
  apply Classical.byContradiction
  intro tooMany
  have tooFew : componentCount (rows b.word (switchedCode base caps)) + 4 ≤
      componentCount (cornerRows b.word base) + caps.length := by
    rw [cornerCaps_switch_componentCount b base, oneCircle]
    obtain ⟨merges, balance⟩ := cornerCaps_eq_gaps_add_twice_merges b base oneCircle
    change caps.length = b.gaps + 2 * merges at balance
    change ¬ caps.length ≤ b.gaps + 2 at tooMany
    omega
  exact noMinor ((corner_loops_two_merges_iff_nonzero_minor b base caps nd (fun i _ => allLoops i)).mpr tooFew)

theorem cornerCaps_le_gaps_add_two_of_no_conflict_minor (b : Braid) (base : Bool)
    (oneCircle : componentCount (cornerRows b.word base) = 1)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (noMinor : ¬ HasNonzeroConflictMinor b base (List.finRange b.word.length)) :
    (cornerCapCrossings b base).length ≤ b.gaps + 2 := by
  apply cornerCaps_le_gaps_add_two_of_no_cap_conflict_minor b base oneCircle allLoops
  rintro ⟨i, j, u, v, _, distinct, tag, minor⟩
  exact noMinor ⟨i, j, u, v, fun a _ => List.mem_finRange a, distinct, tag, minor⟩

/-- A nonzero pivot needs four nonisolated crossings. If there are fewer
than four nonisolated caps, the switches to the vertical resolution incur
at most one merge. -/
theorem cornerCaps_le_gaps_add_two_of_few_nonisolated_caps (b : Braid) (base : Bool)
    (oneCircle : componentCount (cornerRows b.word base) = 1)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (removed : List (Fin b.word.length)) (nd : removed.Nodup)
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (few : (cornerCapCrossings b base).length < removed.length + 4) :
    (cornerCapCrossings b base).length ≤ b.gaps + 2 := by
  apply cornerCaps_le_gaps_add_two_of_no_cap_conflict_minor b base oneCircle allLoops
  rintro ⟨i, j, u, v, inCaps, distinct, _, minor⟩
  let support := [i, j, u, v]
  have absent {x y : Fin b.word.length} (ix : x ∈ removed) : ¬ CornerLoopConflict b base x y := by
    intro edge
    exact edge.2.2.2 ((isolated x ix).2 y edge.2.2.1.symm edge.2.1)
  have absent' {x y : Fin b.word.length} (iy : y ∈ removed) : ¬ CornerLoopConflict b base x y :=
    fun edge => absent iy ((cornerLoopConflict_symm b base x y).mp edge)
  have disjoint : ∀ k ∈ removed, k ∉ support := by
    intro k hk hs
    simp only [support, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · simp [cornerConflictMinor, absent (y := u) hk, absent (y := v) hk] at minor
    · simp [cornerConflictMinor, absent (y := u) hk, absent (y := v) hk] at minor
    · simp [cornerConflictMinor, absent' (x := i) hk, absent' (x := j) hk] at minor
    · simp [cornerConflictMinor, absent' (x := i) hk, absent' (x := j) hk] at minor
  have combined : (removed ++ support).Nodup := List.nodup_append.mpr ⟨nd, distinct, fun _ h _ g eq => disjoint _ h (eq ▸ g)⟩
  have subset : removed ++ support ⊆ cornerCapCrossings b base := fun k h =>
    (List.mem_append.mp h).elim (fun h => isolated_corner_mem_caps b base allLoops (isolated k h)) (fun h => inCaps h)
  have enough := combined.length_le_of_subset subset
  simp [support] at enough
  omega

private theorem all_conflicts_complete_of_isolated_partition (b : Braid) (base side : Bool)
    (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    LoopConflictsCompleteBetweenNonisolated b base (List.finRange b.word.length) := by
  have core {i u : Fin b.word.length} (edge : CornerLoopConflict b base i u) : i ∈ left ++ right := by
    rcases List.mem_append.mp (partition.mem_iff.mpr (List.mem_finRange i)) with hi | hi
    · exact (edge.2.2.2 ((isolated i hi).2 u edge.2.2.1.symm edge.2.1)).elim
    · exact hi
  rintro i _ j _ different ⟨u, _, iu⟩ ⟨v, _, jv⟩
  rcases List.mem_append.mp (core iu) with il | ir <;> rcases List.mem_append.mp (core jv) with jl | jr
  · exact (different ((leftSide i il).2.trans (leftSide j jl).2.symm)).elim
  · exact complete i il j jr
  · exact (cornerLoopConflict_symm b base j i).mp (complete j jl i ir)
  · exact (different ((rightSide i ir).2.trans (rightSide j jr).2.symm)).elim

/-- A unit-Jones knot whose all-loop corner consists of isolated crossings
and a nonempty complete bipartite core has exactly two vertical smoothings
at that corner, and crossing excess at most four. -/
theorem excess_bound_of_complete_loop_core_of_unit (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (removed left right : List (Fin b.word.length))
    (partition : (removed ++ (left ++ right)).Perm (List.finRange b.word.length))
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    b.word.length = (cornerCapCrossings b base).length + 2 ∧ b.word.length ≤ b.gaps + 4 := by
  have allLoops (j) : CornerLoop b base j := by
    rcases List.mem_append.mp (partition.mem_iff.mpr (List.mem_finRange j)) with h | h
    · exact (isolated j h).1
    exact (List.mem_append.mp h).elim (fun h => (leftSide j h).1) (fun h => (rightSide j h).1)
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have sides := complete_loop_core_sizes_of_unit b knot base side unit removed left right partition
    isolated leftSide rightSide leftNonempty rightNonempty complete
  have coreLen : left.length + right.length = 3 := by rcases sides with ⟨l, r⟩ | ⟨l, r⟩ <;> omega
  have length := partition.length_eq
  rw [List.length_append, List.length_append, coreLen, List.length_finRange] at length
  have shifted := (singleton_side_of_complete_loop_core_of_unit b knot base side unit removed left right partition
    isolated leftSide rightSide leftNonempty rightNonempty complete).1
  rw [cornerQuantum_of_one_circle b base oneCircle] at shifted
  have verticalCount : b.word.length = (cornerCapCrossings b base).length + 2 := by
    cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true] at shifted <;> omega
  have full := all_conflicts_complete_of_isolated_partition b base side removed left right partition
    isolated leftSide rightSide complete
  have bound := cornerCaps_le_gaps_add_two_of_no_conflict_minor b base oneCircle allLoops
    ((no_nonzero_conflict_minor_iff_complete b base (List.finRange b.word.length)).mpr full)
  exact ⟨verticalCount, by omega⟩

/-- At an all-loop corner with no two-by-two conflict minor, either all
loops are isolated or the same crossing-excess bound applies to the core. -/
theorem isUnknot_or_excess_le_four_of_all_loops_of_no_conflict_minor (b : Braid) (knot : IsKnot b)
    (base : Bool) (unit : jonesCoefficient b = oneCoefficient)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (noMinor : ¬ HasNonzeroConflictMinor b base (List.finRange b.word.length)) :
    IsUnknot b ∨ b.word.length ≤ b.gaps + 4 := by
  by_cases hasEdge : ∃ i j, CornerLoopConflict b base i j
  · obtain ⟨i, j, edge⟩ := hasEdge
    let tag := crossingTag b base i
    let all := List.finRange b.word.length
    let isIso := fun k => decide (IsolatedCornerLoop b base k)
    let removed := all.filter isIso
    let core := all.filter (fun k => !isIso k)
    let onLeft := fun k => crossingTag b base k == tag
    let left := core.filter onLeft
    let right := core.filter (fun k => !onLeft k)
    have order : (removed ++ (left ++ right)).Perm all :=
      ((List.filter_append_perm onLeft core).append_left removed).trans (List.filter_append_perm isIso all)
    have remove_iff (k) : k ∈ removed ↔ IsolatedCornerLoop b base k := by simp [removed, all, isIso]
    have core_iff (k) : k ∈ core ↔ ¬ IsolatedCornerLoop b base k := by simp [core, all, isIso]
    have left_iff (k) : k ∈ left ↔ (¬ IsolatedCornerLoop b base k) ∧ crossingTag b base k = tag := by
      simp [left, onLeft, core_iff]
    have right_iff (k) : k ∈ right ↔ (¬ IsolatedCornerLoop b base k) ∧ crossingTag b base k = !tag := by
      simp only [right, onLeft, List.mem_filter, core_iff]
      cases crossingTag b base k <;> cases tag <;> simp
    have incident (k) (notIsolated : ¬ IsolatedCornerLoop b base k) : ∃ a, CornerLoopConflict b base k a := by
      apply Classical.byContradiction
      intro noEdge
      exact notIsolated ⟨allLoops k, fun a ne loop => Classical.byContradiction fun incompatible =>
        noEdge ⟨a, allLoops k, loop, ne.symm, incompatible⟩⟩
    have notIsolated {k a} (edge : CornerLoopConflict b base k a) : ¬ IsolatedCornerLoop b base k :=
      fun isolated => edge.2.2.2 (isolated.2 a edge.2.2.1.symm edge.2.1)
    have opposite_of_ne (a b : Bool) (different : a ≠ b) : a = !b := by
      cases a <;> cases b <;> simp_all
    have opposite : crossingTag b base j = !tag :=
      opposite_of_ne _ _ (cornerLoopConflict_different_tags edge).symm
    have nonemptyLeft := List.ne_nil_of_mem ((left_iff i).mpr ⟨notIsolated edge, rfl⟩)
    have nonemptyRight := List.ne_nil_of_mem ((right_iff j).mpr
      ⟨notIsolated ((cornerLoopConflict_symm b base i j).mp edge), opposite⟩)
    have complete := (no_nonzero_conflict_minor_iff_complete b base all).mp noMinor
    have cross (k) (hk : k ∈ left) (a) (ha : a ∈ right) : CornerLoopConflict b base k a := by
      obtain ⟨kIso, kTag⟩ := (left_iff k).mp hk
      obtain ⟨aIso, aTag⟩ := (right_iff a).mp ha
      have different : crossingTag b base k ≠ crossingTag b base a := by
        rw [kTag, aTag]
        cases tag <;> decide
      obtain ⟨u, ku⟩ := incident k kIso
      obtain ⟨v, av⟩ := incident a aIso
      exact complete k (List.mem_finRange k) a (List.mem_finRange a) different
        ⟨u, List.mem_finRange u, ku⟩ ⟨v, List.mem_finRange v, av⟩
    exact Or.inr (excess_bound_of_complete_loop_core_of_unit b knot base tag unit removed left right order
      (fun k h => (remove_iff k).mp h)
      (fun k h => ⟨allLoops k, ((left_iff k).mp h).2⟩)
      (fun k h => ⟨allLoops k, ((right_iff k).mp h).2⟩) nonemptyLeft nonemptyRight cross).2
  · have isolated (i : Fin b.word.length) : IsolatedCornerLoop b base i := by
      refine ⟨allLoops i, fun j ne loop => ?_⟩
      apply Classical.byContradiction
      exact fun incompatible => hasEdge ⟨i, j, allLoops i, loop, ne.symm, incompatible⟩
    exact Or.inl (detects_of_all_isolated_corner_loops b knot base isolated unit)

end Jones.Khovanov.Adequacy
