import Statement
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas

/-!
# Frontier compression for the component fold

Process the exact row edges one row at a time. Once a row has been
processed, later edges touch only the top and the new frontier and
future rows. The lists of vertices can discard the intervening row.
Empty component slots still record completed interior circles.
-/

namespace Jones.ComponentFrontier

abbrev Components := List (List Vertex)

private def incident (edge : Edge) (c : List Vertex) : Bool :=
  c.contains edge.1 || c.contains edge.2

private theorem join_eq (cs : Components) (edge : Edge) :
    joinComponents cs edge =
      (cs.filter (incident edge)).flatten :: cs.filter (not ∘ incident edge) := by
  rw [joinComponents, List.partition_eq_filter_filter]
  rfl

private theorem join_unaffected (a b : Components) (e : Edge)
    (miss : ∀ c ∈ b, incident e c = false) :
    joinComponents (a ++ b) e = joinComponents a e ++ b := by
  have iy : b.filter (incident e) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa only [Bool.not_eq_true] using miss)
  have iny : b.filter (not ∘ incident e) = b :=
    List.filter_eq_self.mpr (by simpa only [Function.comp_apply, Bool.not_eq_true'] using miss)
  simp [join_eq, List.filter_append, iy, iny]

private theorem fold_unaffected (es : List Edge) (a b : Components)
    (miss : ∀ e ∈ es, ∀ c ∈ b, incident e c = false) :
    es.foldl joinComponents (a ++ b) = es.foldl joinComponents a ++ b := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons, join_unaffected _ _ _ (miss _ List.mem_cons_self)]
    exact ih _ (fun f hf => miss f (List.mem_cons_of_mem _ hf))

/-- Empty component slots do not participate in any merge. -/
theorem fold_append_empty (es : List Edge) (cs : Components) (k : Nat) :
    es.foldl joinComponents (cs ++ List.replicate k []) =
      es.foldl joinComponents cs ++ List.replicate k [] := by
  apply fold_unaffected
  intro e _ c hc
  have hc' : c = [] := (List.mem_replicate.mp hc).2
  subst c
  rfl

/-- Filter the vertices in each component, retaining empty component slots. -/
def project (keep : Vertex → Bool) (cs : Components) : Components :=
  cs.map (List.filter keep)

private theorem incident_project (keep : Vertex → Bool) (e : Edge) (c : List Vertex)
    (h₁ : keep e.1 = true) (h₂ : keep e.2 = true) :
    incident e (c.filter keep) = incident e c := by
  simp [incident, List.contains_eq_mem, h₁, h₂]

private theorem project_join (keep : Vertex → Bool) (cs : Components) (e : Edge)
    (h₁ : keep e.1 = true) (h₂ : keep e.2 = true) :
    project keep (joinComponents cs e) = joinComponents (project keep cs) e := by
  simp only [join_eq, project, List.map_cons, List.filter_map, Function.comp_def,
    incident_project keep e _ h₁ h₂, List.filter_flatten]

/-- Projection commutes with every remaining merge whose endpoints it keeps. -/
theorem project_fold (keep : Vertex → Bool) (es : List Edge) (cs : Components)
    (avoid : ∀ e ∈ es, keep e.1 = true ∧ keep e.2 = true) :
    project keep (es.foldl joinComponents cs) = es.foldl joinComponents (project keep cs) := by
  induction es generalizing cs with
  | nil => rfl
  | cons e es ih =>
    have he := avoid e List.mem_cons_self
    simp only [List.foldl_cons]
    rw [ih _ (fun f hf => avoid f (List.mem_cons_of_mem _ hf)), project_join keep cs e he.1 he.2]

/-- Closing or further processing after a projection preserves the number
of components whenever all remaining endpoints are kept. -/
theorem project_fold_length (keep : Vertex → Bool) (es : List Edge) (cs : Components)
    (avoid : ∀ e ∈ es, keep e.1 = true ∧ keep e.2 = true) :
    (es.foldl joinComponents cs).length = (es.foldl joinComponents (project keep cs)).length := by
  rw [← project_fold keep es cs avoid]
  simp [project]

/-- The singleton components at a row boundary. -/
def frontier (n r : Nat) : Components :=
  (List.range (n + 1)).map fun col => [(r, col)]

private def remaining (n r count : Nat) : Components :=
  (List.range' r count).flatMap (frontier n)

private theorem remaining_succ (n r count : Nat) :
    remaining n r (count + 1) = frontier n r ++ remaining n (r + 1) count := by
  simp [remaining, List.range'_succ]

private theorem remaining_rows (n r count : Nat) {v : Vertex} {c : List Vertex}
    (hc : c ∈ remaining n r count) (hv : v ∈ c) : r ≤ v.1 := by
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
  obtain ⟨k, _, hiEq⟩ := List.mem_range'.mp hi
  rw [List.mem_singleton.mp hv, hiEq]
  simp

private theorem remaining_unaffected (n r count : Nat) (e : Edge)
    (h₁ : e.1.1 < r) (h₂ : e.2.1 < r) (c : List Vertex) (hc : c ∈ remaining n r count) :
    incident e c = false := by
  have h₁' : e.1 ∉ c := fun he => (Nat.not_le_of_lt h₁) (remaining_rows n r count hc he)
  have h₂' : e.2 ∉ c := fun he => (Nat.not_le_of_lt h₂) (remaining_rows n r count hc he)
  simp [incident, List.contains_eq_mem, h₁', h₂']

/-- Forget the processed row, keeping the top row even when it coincides. -/
def keepAfter (r : Nat) (v : Vertex) : Bool := v.1 == 0 || v.1 != r

private theorem project_remaining (n r start count : Nat) (h : r < start) :
    project (keepAfter r) (remaining n start count) = remaining n start count := by
  calc
    project (keepAfter r) (remaining n start count) = (remaining n start count).map id := by
      apply List.map_inj_left.mpr
      intro c hc
      apply List.filter_eq_self.mpr
      intro v hv
      have hv' : v.1 ≠ r := by
        have := remaining_rows n start count hc hv
        omega
      simp [keepAfter, hv']
    _ = _ := by simp

/-- The edges joining the bottom row to the top row. -/
def closeEdges (n r : Nat) : List Edge :=
  (List.range (n + 1)).map fun col => ((r, col), (0, col))

private abbrev Rows (n : Nat) := List (Fin n × Routing)

private def rowListEdges (n r : Nat) (rows : Rows n) : List Edge :=
  (rows.zipIdx r).flatMap (fun ((i, route), row) => rowEdges row i route) ++
    closeEdges n (r + rows.length)

private theorem rowListEdges_cons (n r : Nat) (row : Fin n × Routing) (rows : Rows n) :
    rowListEdges n r (row :: rows) =
      rowEdges r row.1 row.2 ++ rowListEdges n (r + 1) rows := by
  simp [rowListEdges, List.zipIdx_cons, List.append_assoc, Nat.add_right_comm, Nat.add_assoc]

private theorem row_bounds (r : Nat) (i : Fin n) (route : Routing) (e : Edge)
    (he : e ∈ rowEdges r i route) :
    r ≤ e.1.1 ∧ e.1.1 ≤ r + 1 ∧ r ≤ e.2.1 ∧ e.2.1 ≤ r + 1 := by
  cases route <;>
    simp [rowEdges] at he <;>
    rcases he with rfl | rfl | ⟨_, _, rfl⟩ <;> (try dsimp) <;> omega

private theorem future_edges_kept (n r start : Nat) (rows : Rows n) (h : r < start) :
    ∀ e ∈ rowListEdges n start rows, keepAfter r e.1 = true ∧ keepAfter r e.2 = true := by
  induction rows generalizing start with
  | nil =>
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    have ne : start ≠ r := by omega
    simp [keepAfter, ne]
  | cons row rows ih =>
    intro e he
    rw [rowListEdges_cons, List.mem_append] at he
    rcases he with hr | hs
    · obtain ⟨h₁, _, h₂, _⟩ := row_bounds start row.1 row.2 e hr
      have h₁' : e.1.1 ≠ r := by omega
      have h₂' : e.2.1 ≠ r := by omega
      simp [keepAfter, h₁', h₂']
    · exact ih (start + 1) (by omega) e hs

private def continueCount (n r : Nat) (rows : Rows n) (cs : Components) : Nat :=
  ((rowListEdges n r rows).foldl joinComponents
    (cs ++ remaining n (r + 1) rows.length)).length

/-- Process one row using only the top row and the current frontier. -/
def advance (n r : Nat) (i : Fin n) (route : Routing) (cs : Components) : Components :=
  project (keepAfter r) ((rowEdges r i route).foldl joinComponents (cs ++ frontier n (r + 1)))

private theorem continueCount_cons (n r : Nat) (row : Fin n × Routing) (rows : Rows n)
    (cs : Components) :
    continueCount n r (row :: rows) cs =
      continueCount n (r + 1) rows (advance n r row.1 row.2 cs) := by
  unfold continueCount
  rw [rowListEdges_cons, List.foldl_append, List.length_cons, remaining_succ, ← List.append_assoc]
  rw [fold_unaffected _ _ _ (by
    intro e he c hc
    obtain ⟨_, h₁, _, h₂⟩ := row_bounds _ _ _ _ he
    exact remaining_unaffected n (r + 2) rows.length e (by omega) (by omega) c hc)]
  rw [project_fold_length _ _ _ (future_edges_kept n r (r + 1) rows (by omega))]
  have append (a b : Components) : project (keepAfter r) (a ++ b) =
      project (keepAfter r) a ++ project (keepAfter r) b := List.map_append
  rw [append, project_remaining n r (r + 2) rows.length (by omega)]
  rfl

/-- Process the remaining rows from a specified top and frontier partition. -/
def countFrom (n : Nat) (r : Nat) (cs : Components) : Rows n → Nat
  | [] => ((closeEdges n r).foldl joinComponents cs).length
  | (i, route) :: rows => countFrom n (r + 1) (advance n r i route cs) rows

/-- The component algorithm with interior vertices erased as it advances. -/
def frontierCount (rows : Rows n) : Nat :=
  countFrom n 0 (frontier n 0) rows

private theorem frontierCount_from (n r : Nat) (cs : Components) (rows : Rows n) :
    countFrom n r cs rows = continueCount n r rows cs := by
  induction rows generalizing r cs with
  | nil => simp [countFrom, continueCount, rowListEdges, remaining]
  | cons row rows ih =>
    rw [continueCount_cons]
    exact ih (r + 1) (advance n r row.1 row.2 cs)

/-- The compressed algorithm gives the same count for arbitrary row routings,
including the empty word and one strand. -/
theorem frontierCount_correct (rows : Rows n) : frontierCount rows = componentCount rows := by
  unfold frontierCount
  rw [frontierCount_from]
  simp only [continueCount, rowListEdges, Nat.zero_add, componentCount, closeEdges]
  rw [List.range_eq_range' (n := rows.length + 1), List.range'_succ]
  rfl

end Jones.ComponentFrontier
