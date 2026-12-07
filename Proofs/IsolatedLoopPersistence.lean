import Proofs.CornerIsolatedLoop

/-! An isolated loop still splits after other loop crossings are switched. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph ResolutionComponents SmoothingOrientation

private theorem resolvedRowAt (word : BraidWord n) (bits : Fin word.length → Bool) (i : Fin word.length) :
    (rows word bits)[i.val]? = some (toRouting (atCrossing word bits i)) := by
  simp only [rows, List.getElem?_map, rowAt_spec, Option.map_some]

/-- Switching any set of original loops can only disconnect old paths.
Each new row agrees with the row from a single split, so each new edge
individually connects vertices already on one original circle. -/
theorem loop_switches_refine_components (b : Braid) (bits : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) (loops : ∀ i ∈ chosen, LoopAt b bits i)
    {x y : Vertex} (path : Connected (closedEdges (rows b.word (switchedCodeFrom bits chosen))) x y) :
    Connected (closedEdges (rows b.word bits)) x y := by
  let newBits := switchedCodeFrom bits chosen
  have localRow (i : Fin b.word.length) (target : Fin b.word.length → Bool) (same : target i = newBits i)
      (row : Fin b.gaps × Routing) (listed : (row, i.val) ∈ (rows b.word newBits).zipIdx) :
      (row, i.val) ∈ (rows b.word target).zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?, resolvedRowAt] at listed ⊢
    simpa [atCrossing, same] using listed
  induction path with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @edge a z member =>
    rcases List.mem_append.mp member with rowEdge | closure
    · obtain ⟨⟨row, r⟩, listed, edge⟩ := List.mem_flatMap.mp rowEdge
      have size := List.snd_lt_of_mem_zipIdx listed
      have length : (rows b.word newBits).length = b.word.length := by simp [rows]
      change r < (rows b.word newBits).length at size
      rw [length] at size
      let i : Fin b.word.length := ⟨r, size⟩
      by_cases picked : i ∈ chosen
      · have rowSame : toggle bits i i = newBits i := by simp [newBits, toggle, switchedCodeFrom, picked]
        have adjacent : Connected (closedEdges (rows b.word (toggle bits i))) a z :=
          .edge (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(row, r), localRow i _ rowSame row listed, edge⟩))
        have split := (toggle_splits_iff b.word bits i).mpr (loops i picked)
        exact (split_partitions b.word bits i split).2.1 a z adjacent
      · have rowSame : bits i = newBits i := by simp [newBits, switchedCodeFrom, picked]
        exact .edge (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(row, r), localRow i _ rowSame row listed, edge⟩))
    · apply Connected.edge
      apply List.mem_append_right
      simpa [rows] using closure

private theorem toggle_commutes_with_switchedCodeFrom (bits : Fin m → Bool) (i : Fin m) (chosen : List (Fin m)) :
    toggle (switchedCodeFrom bits chosen) i = switchedCodeFrom (toggle bits i) chosen := by
  funext j
  by_cases same : j = i
  · subst j
    by_cases picked : i ∈ chosen <;> simp [picked, toggle, switchedCodeFrom]
  · by_cases picked : j ∈ chosen <;> simp [same, picked, toggle, switchedCodeFrom]

/-- A loop compatible with every selected crossing survives their
switches, even if those crossings have conflicts with one another. -/
theorem loop_survives_switches_of_compatibility (b : Braid) (bits : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) {i : Fin b.word.length} (loop : LoopAt b bits i)
    (compatible : ∀ j ∈ chosen, LoopAt b (toggle bits i) j) :
    LoopAt b (switchedCodeFrom bits chosen) i := by
  let current := switchedCodeFrom bits chosen
  have first := (toggle_splits_iff b.word bits i).mpr loop
  have separate : ¬ LoopAt b (toggle current i) i := by
    unfold current
    rw [toggle_commutes_with_switchedCodeFrom]
    intro joined
    exact (split_partitions b.word bits i first).1 (loop_switches_refine_components b _ chosen compatible joined)
  apply (toggle_splits_iff b.word current i).mp
  apply (toggle_count_cases b.word current i).resolve_left
  intro merged
  apply separate
  apply (toggle_splits_iff b.word (toggle current i) i).mp
  rwa [toggle_twice]

theorem isolated_corner_loop_survives_switches (b : Braid) (base : Bool)
    (chosen : List (Fin b.word.length)) {i : Fin b.word.length}
    (isolated : IsolatedCornerLoop b base i) (omitted : i ∉ chosen)
    (loops : ∀ j ∈ chosen, CornerLoop b base j) : LoopAt b (switchedCode base chosen) i := by
  apply loop_survives_switches_of_compatibility b (fun _ => base) chosen
  · exact (cornerLoop_iff_tails b base i).mp isolated.1
  · intro j hj
    have compatible := isolated.2 j (fun eq => omitted (eq ▸ hj)) (loops j hj)
    have singleton : switchedCode base [i] = toggle (fun _ => base) i := by
      funext k
      simp [switchedCode, toggle]
    simpa only [LoopsCompatible, singleton, LoopAt] using compatible

/-- Each selected isolated corner loop splits one circle after all the
other selected crossings have been switched. -/
theorem circleCount_switch_isolated_append (b : Braid) (base : Bool)
    (removed chosen : List (Fin b.word.length)) (nd : (removed ++ chosen).Nodup)
    (isolated : ∀ i ∈ removed, IsolatedCornerLoop b base i)
    (loops : ∀ i ∈ removed ++ chosen, CornerLoop b base i) :
    componentCount (rows b.word (switchedCode base (removed ++ chosen))) =
      componentCount (rows b.word (switchedCode base chosen)) + removed.length := by
  induction removed with
  | nil => simp
  | cons i removed ih =>
    have ndTail := (List.nodup_cons.mp nd).2
    have fresh := (List.nodup_cons.mp nd).1
    have tailLoops (j) (hj : j ∈ removed ++ chosen) := loops j (List.mem_cons_of_mem _ hj)
    have split := (toggle_splits_iff b.word (switchedCode base (removed ++ chosen)) i).mpr
      (isolated_corner_loop_survives_switches b base (removed ++ chosen) (isolated i List.mem_cons_self) fresh tailLoops)
    rw [List.cons_append, switchedCode_cons base (removed ++ chosen) i fresh, ← split,
      ih ndTail (fun j hj => isolated j (List.mem_cons_of_mem _ hj)) tailLoops, List.length_cons, Nat.add_assoc]

/-- If every crossing is an isolated loop, the opposite corner is adequate. -/
theorem opposite_adequate_of_all_isolated_loops (b : Braid) (base : Bool)
    (isolated : ∀ i : Fin b.word.length, IsolatedCornerLoop b base i) : IsAdequateAt b (!base) := by
  apply adequate_of_no_corner_loop
  intro i
  let chosen := (List.finRange b.word.length).erase i
  have picked (j : Fin b.word.length) : j ∈ chosen ↔ j ≠ i := by
    rw [List.Nodup.mem_erase_iff (List.nodup_finRange _)]
    simp
  have allOthers : switchedCode base chosen = toggle (fun _ => !base) i := by
    funext j
    by_cases same : j = i <;> cases base <;> simp [switchedCode, picked, toggle, same]
  have loop := isolated_corner_loop_survives_switches b base chosen (isolated i)
    (fun h => (picked i).mp h rfl) (fun j _ => (isolated j).1)
  have split := (toggle_splits_iff b.word (switchedCode base chosen) i).mpr loop
  have separate := (split_partitions b.word (switchedCode base chosen) i split).1
  rw [allOthers, toggle_twice] at separate
  exact fun oppositeLoop => separate ((cornerLoop_iff_tails b (!base) i).mp oppositeLoop)

theorem detects_of_all_isolated_corner_loops (b : Braid) (knot : IsKnot b) (base : Bool)
    (isolated : ∀ i : Fin b.word.length, IsolatedCornerLoop b base i)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_adequate_corner b knot (!base) (opposite_adequate_of_all_isolated_loops b base isolated) unit

end Jones.Khovanov.Adequacy
