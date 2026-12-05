import Statement
import Lean

/-!
# Component counts for two-strand smoothings

An open two-strand smoothing has either two through arcs or a top cap and a
bottom cup, along with some internal circles. The algorithm in `Statement`
keeps every vertex. The proof drops past rows from each component and retains
the empty components as a count of the circles that have already closed.
-/

namespace Jones.TL₂

/-- A smoothing is vertical when the flag is false and cap-cup when it is true. -/
def smoothingRows (flags : List Bool) : List (Fin 1 × Routing) :=
  flags.map fun cap => (0, if cap then .capCup else .vertical)

private abbrev Components := List (List Vertex)

private def incident (edge : Edge) (c : List Vertex) : Bool :=
  c.contains edge.1 || c.contains edge.2

private theorem join_eq (cs : Components) (edge : Edge) :
    joinComponents cs edge =
      (cs.filter (incident edge)).flatten :: cs.filter (fun c => !incident edge c) := by
  exact congrArg (fun (t : Components × Components) => t.1.flatten :: t.2)
    List.partition_eq_filter_filter

private def project (keep : Vertex → Bool) (cs : Components) : Components :=
  cs.map (List.filter keep)

private theorem projected_incident (keep : Vertex → Bool) (edge : Edge)
    (h₁ : keep edge.1 = true) (h₂ : keep edge.2 = true) (c : List Vertex) :
    incident edge (c.filter keep) = incident edge c := by
  simp [incident, h₁, h₂]

private theorem project_join (keep : Vertex → Bool) (cs : Components) (edge : Edge)
    (h₁ : keep edge.1 = true) (h₂ : keep edge.2 = true) :
    project keep (joinComponents cs edge) = joinComponents (project keep cs) edge := by
  simp [join_eq, project, List.filter_map, Function.comp_def,
    projected_incident keep edge h₁ h₂]

private def count (cs : Components) (edges : List Edge) : Nat :=
  (edges.foldl joinComponents cs).length

private theorem count_project (keep : Vertex → Bool) (cs : Components) (edges : List Edge)
    (h : ∀ edge ∈ edges, keep edge.1 = true ∧ keep edge.2 = true) :
    count (project keep cs) edges = count cs edges := by
  induction edges generalizing cs with
  | nil => simp [count, project]
  | cons edge edges ih =>
    obtain ⟨h₁, h₂⟩ := h edge (by simp)
    simp only [count, List.foldl_cons]
    rw [← project_join keep cs edge h₁ h₂]
    exact ih _ (fun e he => h e (by simp [he]))

private theorem count_insert_empty (before after : Components) (edges : List Edge) :
    count (before ++ [] :: after) edges = count (before ++ after) edges + 1 := by
  induction edges generalizing before after with
  | nil => simp [count]; omega
  | cons edge edges ih =>
    simp only [count, List.foldl_cons]
    simp only [join_eq, List.filter_append, List.filter_cons, incident, List.contains_nil,
      Bool.or_self, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (_ :: _) _

private theorem join_inert (cs tail : Components) (edge : Edge)
    (h : ∀ c ∈ tail, incident edge c = false) :
    joinComponents (cs ++ tail) edge = joinComponents cs edge ++ tail := by
  have hn : tail.filter (incident edge) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by simp [h c hc]
  have hy : tail.filter (fun c => !incident edge c) = tail :=
    List.filter_eq_self.mpr fun c hc => by simp [h c hc]
  simp [join_eq, hn, hy]

private def singletons (r : Nat) : Components := [[(r, 0)], [(r, 1)]]

private def grid (r len : Nat) : Components :=
  (List.range' r len).flatMap singletons

private theorem grid_cons (r len : Nat) : grid r (len + 1) = singletons r ++ grid (r + 1) len := by
  simp [grid, List.range'_succ]

private theorem grid_mem (r len : Nat) {c : List Vertex} (h : c ∈ grid r len) :
    ∃ v : Vertex, c = [v] ∧ r ≤ v.1 := by
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp h
  obtain ⟨k, _, rfl⟩ := List.mem_range'.mp hi
  have hr : r ≤ r + 1 * k := by omega
  simp only [singletons, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨(_, 0), rfl, hr⟩
  · exact ⟨(_, 1), rfl, hr⟩

private theorem grid_inert (r len : Nat) (edge : Edge)
    (h₁ : edge.1.1 < r) (h₂ : edge.2.1 < r) :
    ∀ c ∈ grid r len, incident edge c = false := by
  intro c hc
  obtain ⟨v, rfl, hv⟩ := grid_mem r len hc
  have ne₁ : v ≠ edge.1 := by intro h; rw [h] at hv; omega
  have ne₂ : v ≠ edge.2 := by intro h; rw [h] at hv; omega
  simp [incident, Ne.symm ne₁, Ne.symm ne₂]

private def dropRow (r : Nat) (v : Vertex) : Bool := v.1 != r

private theorem project_grid (r start len : Nat) (h : r < start) :
    project (dropRow r) (grid start len) = grid start len := by
  unfold project
  calc
    _ = List.map id (grid start len) := by
      apply List.map_congr_left
      intro c hc
      obtain ⟨v, rfl, hv⟩ := grid_mem start len hc
      have hv' : v.1 ≠ r := by omega
      simp [dropRow, hv']
    _ = _ := List.map_id _

private def row (r : Nat) (cap : Bool) : List Edge :=
  if cap then [((r, 0), (r, 1)), ((r + 1, 0), (r + 1, 1))]
  else [((r, 0), (r + 1, 0)), ((r, 1), (r + 1, 1))]

private theorem row_eq (r : Nat) (cap : Bool) :
    rowEdges r (0 : Fin 1) (if cap then .capCup else .vertical) = row r cap := by
  cases cap <;> rfl

private def edgesFrom (r : Nat) : List Bool → List Edge
  | [] => []
  | cap :: flags => row r cap ++ edgesFrom (r + 1) flags

private def closure (r : Nat) : List Edge := [((r, 0), (0, 0)), ((r, 1), (0, 1))]

private theorem edgesFrom_ge (r : Nat) (flags : List Bool) (edge : Edge)
    (h : edge ∈ edgesFrom r flags) : r ≤ edge.1.1 ∧ r ≤ edge.2.1 := by
  induction flags generalizing r with
  | nil => simp [edgesFrom] at h
  | cons cap flags ih =>
    simp only [edgesFrom, List.mem_append] at h
    rcases h with h | h
    · cases cap <;> simp [row] at h <;> rcases h with rfl | rfl <;> simp
    · obtain ⟨h₁, h₂⟩ := ih (r + 1) h
      omega

private theorem remaining_edges_keep (r : Nat) (hr : 0 < r) (flags : List Bool)
    (edge : Edge) (h : edge ∈ edgesFrom (r + 1) flags ++ closure (r + 1 + flags.length)) :
    dropRow r edge.1 = true ∧ dropRow r edge.2 = true := by
  rw [List.mem_append] at h
  rcases h with h | h
  · obtain ⟨h₁, h₂⟩ := edgesFrom_ge (r + 1) flags edge h
    have ne₁ : edge.1.1 ≠ r := by omega
    have ne₂ : edge.2.1 ≠ r := by omega
    simp [dropRow, ne₁, ne₂]
  · have ne₁ : r + 1 + flags.length ≠ r := by omega
    have ne₂ : 0 ≠ r := by omega
    simp [closure] at h
    rcases h with rfl | rfl <;> simp [dropRow, ne₁, ne₂]

private theorem fold_row_grid (r len : Nat) (cap : Bool) (cs : Components) :
    (row r cap).foldl joinComponents (cs ++ grid (r + 1) (len + 1)) =
      (row r cap).foldl joinComponents (cs ++ singletons (r + 1)) ++ grid (r + 2) len := by
  rw [grid_cons, ← List.append_assoc]
  have peel : ∀ l : List Edge, (∀ e ∈ l, e.1.1 < r + 2 ∧ e.2.1 < r + 2) →
      ∀ cs : Components, l.foldl joinComponents (cs ++ grid (r + 2) len) =
        l.foldl joinComponents cs ++ grid (r + 2) len := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro h cs
      obtain ⟨h₁, h₂⟩ := h e (by simp)
      simp only [List.foldl_cons]
      rw [join_inert _ _ _ (grid_inert (r + 2) len e h₁ h₂)]
      exact ih (fun e he => h e (by simp [he])) _
  apply peel
  intro edge he
  cases cap <;> simp [row] at he <;> rcases he with rfl | rfl <;> simp <;> omega

private def throughFront (r : Nat) : Components :=
  [[(0, 1), (r, 1)], [(0, 0), (r, 0)]]

private def topCap (reverse : Bool) : List Vertex :=
  if reverse then [(0, 1), (0, 0)] else [(0, 0), (0, 1)]

private def cup (r : Nat) : List Vertex := [(r, 0), (r, 1)]

private def capCupFront (r : Nat) (reverse : Bool) : Components :=
  [cup r, topCap reverse]

private theorem initial_vertical :
    (row 0 false).foldl joinComponents (singletons 0 ++ singletons 1) = throughFront 1 := by
  decide

private theorem initial_capCup :
    (row 0 true).foldl joinComponents (singletons 0 ++ singletons 1) = capCupFront 1 false := by
  decide

private theorem step_through_vertical (r : Nat) (hr : 0 < r) :
    project (dropRow r) ((row r false).foldl joinComponents (throughFront r ++ singletons (r + 1))) =
      throughFront (r + 1) := by
  have h₀ : 0 ≠ r := by omega
  simp [project, row, throughFront, singletons, join_eq, incident, Ne.symm h₀,
    Prod.mk.injEq]
  have keepTop : (0 != r) = true := by simpa using h₀
  have keepNext : (r + 1 != r) = true := by simp
  simp [List.filter, dropRow, keepTop, keepNext]

private theorem step_through_capCup (r : Nat) (hr : 0 < r) :
    project (dropRow r) ((row r true).foldl joinComponents (throughFront r ++ singletons (r + 1))) =
      capCupFront (r + 1) true := by
  have h₀ : 0 ≠ r := by omega
  simp [project, dropRow, row, throughFront, singletons, join_eq, incident, Ne.symm h₀,
    Prod.mk.injEq, capCupFront, cup, topCap]
  have keepTop : (0 != r) = true := by simpa using h₀
  simp [List.filter, dropRow, keepTop]

private theorem step_capCup_vertical (r : Nat) (hr : 0 < r) (reverse : Bool) :
    project (dropRow r) ((row r false).foldl joinComponents
      (capCupFront r reverse ++ singletons (r + 1))) = capCupFront (r + 1) reverse := by
  have h₀ : 0 ≠ r := by omega
  cases reverse <;>
    simp [project, dropRow, row, singletons, join_eq, incident, h₀, Ne.symm h₀,
      Prod.mk.injEq, capCupFront, cup, topCap]

private theorem step_capCup_capCup (r : Nat) (hr : 0 < r) (reverse : Bool) :
    project (dropRow r) ((row r true).foldl joinComponents
      (capCupFront r reverse ++ singletons (r + 1))) = [cup (r + 1), [], topCap reverse] := by
  have h₀ : 0 ≠ r := by omega
  cases reverse <;>
    simp [project, dropRow, row, singletons, join_eq, incident, h₀, Ne.symm h₀,
      Prod.mk.injEq, capCupFront, cup, topCap]

private theorem close_through (r : Nat) (hr : 0 < r) :
    count (throughFront r) (closure r) = 2 := by
  have h₀ : 0 ≠ r := by omega
  simp [count, throughFront, closure, join_eq, incident, h₀, Ne.symm h₀, Prod.mk.injEq]

private theorem close_capCup (r : Nat) (hr : 0 < r) (reverse : Bool) :
    count (capCupFront r reverse) (closure r) = 1 := by
  have h₀ : 0 ≠ r := by omega
  cases reverse <;>
    simp [count, capCupFront, topCap, cup, closure, join_eq, incident, h₀, Ne.symm h₀, Prod.mk.injEq]

private def finish (r : Nat) (flags : List Bool) (front : Components) : Nat :=
  count (front ++ grid (r + 1) flags.length) (edgesFrom r flags ++ closure (r + flags.length))

private theorem finish_cons (r : Nat) (cap : Bool) (flags : List Bool) (front : Components) :
    finish r (cap :: flags) front =
      finish (r + 1) flags ((row r cap).foldl joinComponents (front ++ singletons (r + 1))) := by
  simp only [finish, edgesFrom, List.length_cons, List.append_assoc, count, List.foldl_append]
  rw [fold_row_grid]
  rw [show r + (flags.length + 1) = r + 1 + flags.length by omega]

private theorem finish_project (r : Nat) (hr : 0 < r) (flags : List Bool)
    (front : Components) :
    finish (r + 1) flags (project (dropRow r) front) = finish (r + 1) flags front := by
  unfold finish
  have hgrid := project_grid r (r + 1 + 1) flags.length (by omega)
  calc
    _ = count (project (dropRow r) (front ++ grid (r + 1 + 1) flags.length)) _ := by
      simp only [project, List.map_append] at hgrid ⊢
      rw [hgrid]
    _ = _ := count_project _ _ _ (remaining_edges_keep r hr flags)

private theorem finish_empty (r : Nat) (flags : List Bool) (before after : Components) :
    finish r flags (before ++ [] :: after) = finish r flags (before ++ after) + 1 := by
  unfold finish
  simpa only [List.append_assoc, List.cons_append] using
    count_insert_empty before (after ++ grid (r + 1) flags.length)
      (edgesFrom r flags ++ closure (r + flags.length))

/-- The number of cap-cup rows in a two-strand smoothing. -/
def capCount (flags : List Bool) : Nat := flags.count true

private theorem finish_capCup (r : Nat) (hr : 0 < r) (flags : List Bool) (reverse : Bool) :
    finish r flags (capCupFront r reverse) = capCount flags + 1 := by
  induction flags generalizing r with
  | nil => simpa [finish, edgesFrom, grid, capCount] using close_capCup r hr reverse
  | cons cap flags ih =>
    rw [finish_cons, ← finish_project r hr]
    cases cap
    · rw [step_capCup_vertical r hr, ih _ (by omega)]
      simp [capCount]
    · rw [step_capCup_capCup r hr]
      change finish (r + 1) flags ([cup (r + 1)] ++ [] :: [topCap reverse]) = _
      rw [finish_empty]
      change finish (r + 1) flags (capCupFront (r + 1) reverse) + 1 = _
      rw [ih _ (by omega)]
      simp [capCount, Nat.add_comm]

private theorem finish_through (r : Nat) (hr : 0 < r) (flags : List Bool) :
    finish r flags (throughFront r) = if capCount flags = 0 then 2 else capCount flags := by
  induction flags generalizing r with
  | nil => simpa [finish, edgesFrom, grid, capCount] using close_through r hr
  | cons cap flags ih =>
    rw [finish_cons, ← finish_project r hr]
    cases cap
    · rw [step_through_vertical r hr, ih _ (by omega)]
      simp [capCount] <;> rfl
    · rw [step_through_capCup r hr, finish_capCup _ (by omega)]
      simp [capCount]

private theorem edgesFrom_eq (r : Nat) (flags : List Bool) :
    ((smoothingRows flags).zipIdx r).flatMap (fun ((i, routing), j) => rowEdges j i routing) =
      edgesFrom r flags := by
  induction flags generalizing r with
  | nil => rfl
  | cons cap flags ih =>
    simp only [smoothingRows, List.map_cons, List.zipIdx_cons, List.flatMap_cons, edgesFrom, row_eq]
    rw [← ih]
    rfl

/-- All-vertical states close to two circles. With at least one cap and cup,
the first gives one circle on closure and each additional one gives an internal circle. -/
theorem componentCount_smoothingRows (flags : List Bool) :
    componentCount (smoothingRows flags) = if capCount flags = 0 then 2 else capCount flags := by
  have len : (smoothingRows flags).length = flags.length := List.length_map _
  unfold componentCount
  rw [edgesFrom_eq, len, List.range_eq_range' (n := flags.length + 1)]
  change count (grid 0 (flags.length + 1)) (edgesFrom 0 flags ++ closure flags.length) = _
  rw [grid_cons]
  suffices h : finish 0 flags (singletons 0) = (if capCount flags = 0 then 2 else capCount flags) by
    simpa only [finish, Nat.zero_add] using h
  cases flags with
  | nil => decide
  | cons cap flags =>
    rw [finish_cons]
    cases cap
    · rw [initial_vertical, finish_through _ (by decide)]
      simp [capCount] <;> rfl
    · rw [initial_capCup, finish_capCup _ (by decide)]
      simp [capCount]

end Jones.TL₂
