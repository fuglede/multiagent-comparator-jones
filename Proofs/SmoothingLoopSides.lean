import Proofs.CornerLoopIndependence

/-! Same-side loop selections split from any starting smoothing. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph ResolutionComponents SmoothingOrientation
open RibbonGraph.SaddleTile
open RibbonGraph.SmoothingEmbedding (routed diagonalCorner flippedRows flippedRows_length flippedRows_at
  saddleDiagonal saddleTag same_side_loop_switch_count same_side_switch_count augmentedEdges)
open DirectedCutComponents (graphComponentCount)

/-- The side of a saddle band in the specified smoothing. -/
def smoothingTag (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length) : Bool :=
  switchTag b.word[i.val].index.val (atCrossing b.word bits i).2

private def smoothingRowIndex (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length) :
    Fin (orientedRows b.word bits).length := i.cast (orientedRows_length _ _).symm

private theorem smoothingRow_injective (b : Braid) (bits : Fin b.word.length → Bool) :
    Function.Injective (smoothingRowIndex b bits) :=
  fun _ _ h => Fin.ext (congrArg (fun r => r.val) h)

private theorem smoothingRow_at (b : Braid) (bits : Fin b.word.length → Bool) (i : Fin b.word.length) :
    (orientedRows b.word bits)[(smoothingRowIndex b bits i).val] = atCrossing b.word bits i :=
  Option.some.inj ((List.getElem?_eq_getElem (smoothingRowIndex b bits i).isLt).symm.trans (rowAt_spec _ _ i))

private theorem atCrossing_flipped (b : Braid) (bits : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (i : Fin b.word.length) :
    atCrossing b.word (switchedCodeFrom bits chosen) i =
      ((atCrossing b.word bits i).1, (atCrossing b.word bits i).2 != chosen.contains i) := by
  by_cases mem : i ∈ chosen <;> cases h : bits i <;> cases sign : b.word[i.val].sign <;>
    simp [atCrossing, switchedCodeFrom, mem, h, sign]

theorem smoothingTag_switched_of_mem (b : Braid) (bits : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) {i : Fin b.word.length} (mem : i ∈ chosen) :
    smoothingTag b (switchedCodeFrom bits chosen) i = !(smoothingTag b bits i) := by
  unfold smoothingTag
  rw [atCrossing_flipped, List.contains_iff_mem.mpr mem]
  cases wire : (b.word[i.val].index.val % 2 == 0) <;> cases cap : (atCrossing b.word bits i).2 <;>
    simp [switchTag, wire]

private theorem flippedRows_smoothing (b : Braid) (bits : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) :
    flippedRows (orientedRows b.word bits) (chosen.map (smoothingRowIndex b bits)) =
      orientedRows b.word (switchedCodeFrom bits chosen) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < b.word.length
  · let i : Fin b.word.length := ⟨k, hk⟩
    let r := smoothingRowIndex b bits i
    change (flippedRows (orientedRows b.word bits) (chosen.map (smoothingRowIndex b bits)))[r.val]? =
      (orientedRows b.word (switchedCodeFrom bits chosen))[i.val]?
    have contains : (chosen.map (smoothingRowIndex b bits)).contains r = chosen.contains i := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map]
      exact ⟨fun ⟨j, hj, eq⟩ => (smoothingRow_injective b bits eq) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
    rw [flippedRows_at, smoothingRow_at, contains, rowAt_spec, atCrossing_flipped]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hk),
      List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hk)]

theorem same_side_loops_split_from (b : Braid) (bits : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (side : Bool)
    (same : ∀ i ∈ chosen, smoothingTag b bits i = side)
    (loops : ∀ i ∈ chosen, LoopAt b bits i) : MaximalSwitchesFrom b bits chosen := by
  let rs := orientedRows b.word bits
  let selected := chosen.map (smoothingRowIndex b bits)
  have distinct : selected.Nodup := List.pairwise_map.mpr (nd.imp
    (fun ne eq => ne (smoothingRow_injective b bits eq)))
  have oneSide (r : Fin rs.length) (hr : r ∈ selected) : saddleTag rs r = side := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    change saddleTag (orientedRows b.word bits) (smoothingRowIndex b bits i) = side
    rw [saddleTag, smoothingRow_at]
    exact same i hi
  have connected (r : Fin rs.length) (hr : r ∈ selected) :
      Connected (closedEdges (routed rs)) (diagonalCorner rs r false) (diagonalCorner rs r true) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    have h := (BraidSaddleConnectivity.source_connected_iff_diagonal rs (rowAt_spec b.word bits i)).mp (loops i hi)
    change Connected (closedEdges (routed (orientedRows b.word bits)))
      (diagonalCorner (orientedRows b.word bits) (smoothingRowIndex b bits i) false)
      (diagonalCorner (orientedRows b.word bits) (smoothingRowIndex b bits i) true)
    rw [diagonalCorner, diagonalCorner, smoothingRow_at]
    simpa [BraidSaddleConnectivity.graph, atCrossing, smoothingRowIndex] using h
  have count := same_side_loop_switch_count rs distinct side oneSide connected
  change componentCount (routed (flippedRows (orientedRows b.word bits) (chosen.map (smoothingRowIndex b bits)))) =
    componentCount (rows b.word bits) + (chosen.map (smoothingRowIndex b bits)).length at count
  rw [flippedRows_smoothing, List.length_map] at count
  exact count

/-- The two original diagram vertices identified by a selected saddle. -/
def crossingDiagonal (b : Braid) (i : Fin b.word.length) : Edge :=
  ((i.val, b.word[i.val].index.val), (i.val + 1, b.word[i.val].index.val + 1))

theorem crossingDiagonal_endpoints (b : Braid) (i : Fin b.word.length) :
    (crossingDiagonal b i).1 ∈ closedVertices b.gaps b.word.length ∧
      (crossingDiagonal b i).2 ∈ closedVertices b.gaps b.word.length := by
  have row := i.isLt
  have col := b.word[i.val].index.isLt
  simp only [crossingDiagonal, mem_closedVertices]
  omega

/-- Same-side switches at any smoothing are counted by the graph that
adds the chosen crossing diagonals to the original circle graph. -/
theorem same_side_switch_count_from (b : Braid) (bits : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (side : Bool)
    (same : ∀ i ∈ chosen, smoothingTag b bits i = side) :
    componentCount (rows b.word (switchedCodeFrom bits chosen)) + componentCount (rows b.word bits) =
      2 * graphComponentCount (closedVertices b.gaps b.word.length)
        (closedEdges (rows b.word bits) ++ chosen.map (crossingDiagonal b)) + chosen.length := by
  let rs := orientedRows b.word bits
  let selected := chosen.map (smoothingRowIndex b bits)
  have distinct : selected.Nodup := List.pairwise_map.mpr (nd.imp
    (fun ne eq => ne (smoothingRow_injective b bits eq)))
  have oneSide (r : Fin rs.length) (hr : r ∈ selected) : saddleTag rs r = side := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    change saddleTag (orientedRows b.word bits) (smoothingRowIndex b bits i) = side
    rw [saddleTag, smoothingRow_at]
    exact same i hi
  have diagonal (i : Fin b.word.length) : saddleDiagonal rs (smoothingRowIndex b bits i) = crossingDiagonal b i := by
    change saddleDiagonal (orientedRows b.word bits) (smoothingRowIndex b bits i) = _
    rw [saddleDiagonal, diagonalCorner, diagonalCorner, smoothingRow_at]
    rfl
  have count := same_side_switch_count rs distinct side oneSide
  change componentCount (routed (flippedRows (orientedRows b.word bits) (chosen.map (smoothingRowIndex b bits)))) +
      componentCount (rows b.word bits) =
    2 * graphComponentCount (closedVertices b.gaps (orientedRows b.word bits).length)
      (closedEdges (rows b.word bits) ++ (chosen.map (smoothingRowIndex b bits)).map (saddleDiagonal rs)) +
      (chosen.map (smoothingRowIndex b bits)).length at count
  simpa only [flippedRows_smoothing, orientedRows_length, List.length_map, List.map_map, Function.comp_def,
    diagonal, rows, routed] using count

private theorem switchedFrom_singleton (bits : Fin m → Bool) (i : Fin m) :
    switchedCodeFrom bits [i] = toggle bits i := by
  funext j
  simp [switchedCodeFrom, toggle]

theorem loop_switch_compatible_symm {b : Braid} {bits : Fin b.word.length → Bool} {i j : Fin b.word.length}
    (hi : LoopAt b bits i) (hj : LoopAt b bits j) (ne : i ≠ j) :
    LoopAt b (switchedCodeFrom bits [i]) j ↔ LoopAt b (switchedCodeFrom bits [j]) i := by
  have reverse {u v : Fin b.word.length} (loop : LoopAt b bits u) (distinct : u ≠ v)
      (compatible : LoopAt b (switchedCodeFrom bits [u]) v) : LoopAt b (switchedCodeFrom bits [v]) u := by
    have first := (toggle_splits_iff b.word bits u).mpr loop
    have second := (toggle_splits_iff b.word (switchedCodeFrom bits [u]) v).mpr compatible
    have nd : ([v, u] : List (Fin b.word.length)).Nodup := by simp [distinct.symm]
    have maximal : MaximalSwitchesFrom b bits [v, u] := by
      unfold MaximalSwitchesFrom
      rw [switchedFrom_cons bits [u] v (by simp [distinct.symm])]
      rw [← switchedFrom_singleton] at first
      simp only [List.length_cons, List.length_nil] at *
      omega
    exact ((maximal_switches_from_iff_independent nd).mp maximal).2 v (by simp) u (by simp) distinct.symm
  exact ⟨reverse hi ne, reverse hj ne.symm⟩

/-- Across two lists of distinct loops on opposite sides, only cross-side
pairs can obstruct a sequence of splits. -/
theorem independent_append_iff_cross_side_switches {b : Braid} {bits : Fin b.word.length → Bool}
    {side : Bool} {left right : List (Fin b.word.length)}
    (leftSide : ∀ i ∈ left, LoopAt b bits i ∧ smoothingTag b bits i = side)
    (rightSide : ∀ j ∈ right, LoopAt b bits j ∧ smoothingTag b bits j = !side) :
    IndependentSwitchesFrom b bits (left ++ right) ↔
      ∀ i ∈ left, ∀ j ∈ right, LoopAt b (switchedCodeFrom bits [i]) j := by
  have opposite {i j : Fin b.word.length} (hi : i ∈ left) (hj : j ∈ right) : i ≠ j := by
    intro eq
    have tags := (leftSide i hi).2.symm.trans (eq ▸ (rightSide j hj).2)
    cases side <;> contradiction
  have compatible {i j : Fin b.word.length} (ne : i ≠ j) {tag : Bool}
      (hi : LoopAt b bits i ∧ smoothingTag b bits i = tag)
      (hj : LoopAt b bits j ∧ smoothingTag b bits j = tag) : LoopAt b (switchedCodeFrom bits [i]) j := by
    have nd : ([i, j] : List (Fin b.word.length)).Nodup := by simp [ne]
    have maximal := same_side_loops_split_from b bits [i, j] nd tag
      (fun k hk => (by simpa using hk : k = i ∨ k = j).elim (fun h => h ▸ hi.2) (fun h => h ▸ hj.2))
      (fun k hk => (by simpa using hk : k = i ∨ k = j).elim (fun h => h ▸ hi.1) (fun h => h ▸ hj.1))
    exact ((maximal_switches_from_iff_independent nd).mp maximal).2 i (by simp) j (by simp) ne
  constructor
  · intro independent i hi j hj
    exact independent.2 i (List.mem_append_left _ hi) j (List.mem_append_right _ hj) (opposite hi hj)
  · intro cross
    refine ⟨fun i hi => (List.mem_append.mp hi).elim (fun h => (leftSide i h).1) (fun h => (rightSide i h).1), ?_⟩
    intro i hi j hj ne
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · exact compatible ne (leftSide i hi) (leftSide j hj)
    · exact cross i hi j hj
    · exact (loop_switch_compatible_symm (rightSide i hi).1 (leftSide j hj).1 ne).mpr (cross j hj i hi)
    · exact compatible ne (rightSide i hi) (rightSide j hj)

end Jones.Khovanov.Adequacy
