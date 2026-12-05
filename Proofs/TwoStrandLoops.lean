import Statement
import Init.Data.List.Lemmas

/-!
# Components of two-strand smoothing states

When a row has been processed, its vertices can be erased if it is an interior
row. The next edges only touch the top row, the current row, and future rows.
Each erased closed component remains as an empty list in the partition.
-/

namespace Jones.TwoStrand

private abbrev Components := List (List Vertex)

private def incident (edge : Edge) (component : List Vertex) : Bool :=
  component.contains edge.1 || component.contains edge.2

private theorem join_eq (cs : Components) (edge : Edge) :
    joinComponents cs edge =
      (cs.filter (incident edge)).flatten :: cs.filter (not ∘ incident edge) := by
  rw [joinComponents, List.partition_eq_filter_filter]
  rfl

private theorem join_append_unaffected (a b : Components) (edge : Edge)
    (miss : ∀ c ∈ b, incident edge c = false) :
    joinComponents (a ++ b) edge = joinComponents a edge ++ b := by
  have iy : b.filter (incident edge) = [] :=
    List.filter_eq_nil_iff.mpr (by simpa only [Bool.not_eq_true] using miss)
  have iny : b.filter (not ∘ incident edge) = b :=
    List.filter_eq_self.mpr (by simpa only [Function.comp_apply, Bool.not_eq_true'] using miss)
  simp [join_eq, List.filter_append, iy, iny]

private theorem fold_unaffected (edges : List Edge) (a b : Components)
    (miss : ∀ edge ∈ edges, ∀ c ∈ b, incident edge c = false) :
    edges.foldl joinComponents (a ++ b) = edges.foldl joinComponents a ++ b := by
  induction edges generalizing a with
  | nil => rfl
  | cons edge edges ih =>
    rw [List.foldl_cons, List.foldl_cons, join_append_unaffected _ _ _ (miss edge (by simp))]
    exact ih _ (fun e he => miss e (by simp [he]))

private def forget (row : Nat) (cs : Components) : Components :=
  cs.map (List.filter fun v => v.1 != row)

private theorem incident_forget (r : Nat) (e : Edge) (c : List Vertex)
    (h₁ : e.1.1 ≠ r) (h₂ : e.2.1 ≠ r) :
    incident e (c.filter fun v => v.1 != r) = incident e c := by
  simp [incident, List.contains_eq_mem, h₁, h₂]

private theorem forget_join (r : Nat) (cs : Components) (e : Edge)
    (h₁ : e.1.1 ≠ r) (h₂ : e.2.1 ≠ r) :
    forget r (joinComponents cs e) = joinComponents (forget r cs) e := by
  simp only [join_eq, forget, List.map_cons, List.filter_map, Function.comp_def,
    incident_forget r e _ h₁ h₂, List.filter_flatten]

private theorem forget_fold (r : Nat) (edges : List Edge) (cs : Components)
    (avoid : ∀ e ∈ edges, e.1.1 ≠ r ∧ e.2.1 ≠ r) :
    (edges.foldl joinComponents cs).length =
      (edges.foldl joinComponents (forget r cs)).length := by
  have commute : forget r (edges.foldl joinComponents cs) =
      edges.foldl joinComponents (forget r cs) := by
    induction edges generalizing cs with
    | nil => rfl
    | cons e edges ih =>
      have he := avoid e (by simp)
      simp only [List.foldl_cons]
      rw [ih _ (fun f hf => avoid f (by simp [hf])), forget_join r cs e he.1 he.2]
  rw [← commute]
  simp [forget]

private def singletons (r count : Nat) : Components :=
  (List.range' r count).flatMap fun i => [[(i, 0)], [(i, 1)]]

private theorem singletons_succ (r n : Nat) :
    singletons r (n + 1) = [[(r, 0)], [(r, 1)]] ++ singletons (r+1) n := by
  simp [singletons, List.range'_succ]

private theorem singleton_row (r n : Nat) {v : Vertex} {c : List Vertex}
    (hc : c ∈ singletons r n) (hv : v ∈ c) : r ≤ v.1 := by
  simp only [singletons, List.mem_flatMap, List.mem_range', List.mem_cons,
    List.not_mem_nil, or_false] at hc
  obtain ⟨_, ⟨i, _, rfl⟩, rfl | rfl⟩ := hc <;> simp_all

private theorem singletons_unaffected (r n : Nat) (e : Edge)
    (h₁ : e.1.1 < r) (h₂ : e.2.1 < r) (c : List Vertex) (hc : c ∈ singletons r n) :
    incident e c = false := by
  have hm₁ : e.1 ∉ c := fun h => (Nat.not_le_of_lt h₁) (singleton_row r n hc h)
  have hm₂ : e.2 ∉ c := fun h => (Nat.not_le_of_lt h₂) (singleton_row r n hc h)
  simp [incident, List.contains_eq_mem, hm₁, hm₂]

private theorem singletons_forget (r start n : Nat) (h : r < start) :
    forget r (singletons start n) = singletons start n := by
  calc
    forget r (singletons start n) = (singletons start n).map id := by
      apply List.map_inj_left.mpr
      intro c hc
      apply List.filter_eq_self.mpr
      intro v hv
      simpa using Nat.ne_of_gt (Nat.lt_of_lt_of_le h (singleton_row start n hc hv))
    _ = singletons start n := by simp

private def verticalEdges (r : Nat) : List Edge := [((r, 0), (r+1, 0)), ((r, 1), (r+1, 1))]
private def cupEdges (r : Nat) : List Edge := [((r, 0), (r, 1)), ((r+1, 0), (r+1, 1))]
private def closureEdges (r : Nat) : List Edge := [((r, 0), (0, 0)), ((r, 1), (0, 1))]

private theorem rowEdges_vertical (r : Nat) (i : Fin 1) : rowEdges r i .vertical = verticalEdges r := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

private theorem rowEdges_cup (r : Nat) (i : Fin 1) : rowEdges r i .capCup = cupEdges r := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

/-- Two components connecting the current row to the top row. -/
private def through (r : Nat) : Components := [[(0, 1), (r, 1)], [(0, 0), (r, 0)]]

/-- The two pairs of endpoints and the intervening closed components. -/
private def capped (r k : Nat) (reverseTop : Bool) : Components :=
  [(r, 0), (r, 1)] :: List.replicate k [] ++
    [if reverseTop then [(0, 1), (0, 0)] else [(0, 0), (0, 1)]]

private def frontier (r : Nat) : Components := [[(r, 0)], [(r, 1)]]

private theorem initial_vertical :
    (verticalEdges 0).foldl joinComponents (frontier 0 ++ frontier 1) = through 1 := by
  decide

private theorem initial_cup :
    (cupEdges 0).foldl joinComponents (frontier 0 ++ frontier 1) = capped 1 0 false := by
  decide

private theorem through_vertical (r : Nat) (hr : 0 < r) :
    forget r ((verticalEdges r).foldl joinComponents (through r ++ frontier (r+1))) =
      through (r+1) := by
  have h0 : 0 ≠ r := Nat.ne_of_lt hr
  simp [verticalEdges, through, frontier, join_eq, forget, incident, h0]

private theorem through_cup (r : Nat) (hr : 0 < r) :
    forget r ((cupEdges r).foldl joinComponents (through r ++ frontier (r+1))) =
      capped (r+1) 0 true := by
  have h0 : 0 ≠ r := Nat.ne_of_lt hr
  simp [cupEdges, through, frontier, capped, join_eq, forget, incident, h0]

private theorem cap_vertical (r k : Nat) (rev : Bool) (hr : 0 < r) :
    forget r ((verticalEdges r).foldl joinComponents (capped r k rev ++ frontier (r+1))) =
      capped (r+1) k rev := by
  have h0 : 0 ≠ r := Nat.ne_of_lt hr
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  cases rev <;>
    simp [verticalEdges, capped, frontier, join_eq, forget, incident, h0, hr0, List.filter_append]

private theorem cap_cup (r k : Nat) (rev : Bool) (hr : 0 < r) :
    forget r ((cupEdges r).foldl joinComponents (capped r k rev ++ frontier (r+1))) =
      capped (r+1) (k+1) rev := by
  have h0 : 0 ≠ r := Nat.ne_of_lt hr
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  cases rev <;>
    simp [cupEdges, capped, frontier, join_eq, forget, incident, h0, hr0, List.filter_append, List.replicate_succ]

private theorem through_closure (r : Nat) :
    ((closureEdges r).foldl joinComponents (through r)).length = 2 := by
  simp [closureEdges, through, join_eq, incident]

private theorem cap_closure (r k : Nat) (rev : Bool) (hr : 0 < r) :
    ((closureEdges r).foldl joinComponents (capped r k rev)).length = k+1 := by
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  cases rev <;>
    simp [closureEdges, capped, join_eq, incident, hr0, List.filter_append]

/-- A Boolean state choice is true for a cap and cup and false for a vertical smoothing. -/
def smoothingRows (choices : List Bool) : List (Fin 1 × Routing) :=
  choices.map fun cup => (0, if cup then .capCup else .vertical)

/-- Number of cap and cup smoothings in a two-strand state. -/
def cupCount : List Bool → Nat
  | [] => 0
  | false :: choices => cupCount choices
  | true :: choices => cupCount choices + 1

@[simp] theorem cupCount_nil : cupCount [] = 0 := rfl
@[simp] theorem cupCount_false (choices : List Bool) : cupCount (false :: choices) = cupCount choices := rfl
@[simp] theorem cupCount_true (choices : List Bool) :
    cupCount (true :: choices) = cupCount choices + 1 := rfl

private def smoothingEdges (r : Nat) (cup : Bool) : List Edge :=
  if cup then cupEdges r else verticalEdges r

private def pendingEdges (r : Nat) (choices : List Bool) : List Edge :=
  (choices.zipIdx r).flatMap (fun (cup, i) => smoothingEdges i cup) ++
    closureEdges (r + choices.length)

private theorem pendingEdges_cons (r : Nat) (cup : Bool) (choices : List Bool) :
    pendingEdges r (cup :: choices) = smoothingEdges r cup ++ pendingEdges (r+1) choices := by
  simp [pendingEdges, List.zipIdx_cons, List.append_assoc, Nat.add_right_comm, Nat.add_assoc]

private theorem pendingEdges_avoid (r : Nat) (hr : 0 < r) (choices : List Bool) :
    ∀ e ∈ pendingEdges (r+1) choices, e.1.1 ≠ r ∧ e.2.1 ≠ r := by
  suffices general : ∀ (start : Nat), r < start → ∀ e ∈ pendingEdges start choices,
      e.1.1 ≠ r ∧ e.2.1 ≠ r from general _ (by omega)
  induction choices with
  | nil =>
    intro start hs e he
    simp [pendingEdges, closureEdges] at he
    rcases he with rfl | rfl <;> dsimp <;> omega
  | cons cup choices ih =>
    intro start hs e he
    rw [pendingEdges_cons, List.mem_append] at he
    rcases he with he | he
    · cases cup <;> simp [smoothingEdges, verticalEdges, cupEdges] at he <;>
        rcases he with rfl | rfl <;> dsimp <;> omega
    · exact ih _ (by omega) e he

private def run (r : Nat) (choices : List Bool) (cs : Components) : Nat :=
  ((pendingEdges r choices).foldl joinComponents
    (cs ++ singletons (r+1) choices.length)).length

private theorem run_row (r : Nat) (cup : Bool) (choices : List Bool) (cs : Components) :
    run r (cup :: choices) cs =
      ((pendingEdges (r+1) choices).foldl joinComponents
        ((smoothingEdges r cup).foldl joinComponents (cs ++ frontier (r+1)) ++
          singletons (r+2) choices.length)).length := by
  unfold run
  rw [pendingEdges_cons, List.foldl_append, List.length_cons, singletons_succ, ← List.append_assoc]
  congr 2
  apply fold_unaffected
  intro e he
  apply singletons_unaffected
  all_goals
    cases cup <;> simp [smoothingEdges, verticalEdges, cupEdges] at he <;>
      rcases he with rfl | rfl <;> simp <;> omega

private theorem run_next (r : Nat) (hr : 0 < r) (cup : Bool) (choices : List Bool)
    (cs cs' : Components)
    (step : forget r ((smoothingEdges r cup).foldl joinComponents (cs ++ frontier (r+1))) = cs') :
    run r (cup :: choices) cs = run (r+1) choices cs' := by
  rw [run_row, forget_fold _ _ _ (pendingEdges_avoid r hr choices)]
  have forget_append (a b : Components) : forget r (a ++ b) = forget r a ++ forget r b :=
    List.map_append
  rw [forget_append, step, singletons_forget _ _ _ (by omega)]
  rfl

private theorem run_cap (r k : Nat) (rev : Bool) (hr : 0 < r) (choices : List Bool) :
    run r choices (capped r k rev) = k+1+cupCount choices := by
  induction choices generalizing r k with
  | nil => simpa [run, pendingEdges, singletons] using cap_closure r k rev hr
  | cons cup choices ih =>
    cases cup
    · rw [run_next r hr false choices _ _ (cap_vertical r k rev hr),
        ih _ _ (by omega), cupCount_false]
    · rw [run_next r hr true choices _ _ (cap_cup r k rev hr),
        ih _ _ (by omega), cupCount_true]
      omega

private theorem run_through (r : Nat) (hr : 0 < r) (choices : List Bool) :
    run r choices (through r) = if cupCount choices = 0 then 2 else cupCount choices := by
  induction choices generalizing r with
  | nil => simpa [run, pendingEdges, singletons] using through_closure r
  | cons cup choices ih =>
    cases cup
    · rw [run_next r hr false choices _ _ (through_vertical r hr),
        ih _ (by omega), cupCount_false]
    · rw [run_next r hr true choices _ _ (through_cup r hr),
        run_cap _ _ _ (by omega), cupCount_true]
      simp [Nat.add_comm]

private theorem pendingEdges_spec (i : Nat) (choices : List Bool) :
    pendingEdges i choices =
      ((smoothingRows choices).zipIdx i).flatMap (fun ((j, route), r) => rowEdges r j route) ++
        closureEdges (i + choices.length) := by
  induction choices generalizing i with
  | nil => rfl
  | cons cup choices ih =>
    rw [pendingEdges_cons, ih]
    cases cup <;>
      simp [smoothingRows, smoothingEdges, rowEdges_vertical, rowEdges_cup, List.zipIdx_cons,
        Nat.add_right_comm, Nat.add_assoc, List.append_assoc]

/-- The two vertical paths close to two circles. With at least one cap and cup the
outer paths close to one circle, and each additional cap and cup contributes one. -/
theorem smoothing_componentCount (choices : List Bool) :
    componentCount (smoothingRows choices) = if cupCount choices = 0 then 2 else cupCount choices := by
  have h : componentCount (smoothingRows choices) = run 0 choices (frontier 0) := by
    have length_rows : (smoothingRows choices).length = choices.length := List.length_map _
    simp only [componentCount, run, pendingEdges_spec, length_rows, Nat.zero_add]
    rw [List.range_eq_range' (n := choices.length + 1)]
    have hs : singletons 0 (choices.length + 1) = frontier 0 ++ singletons 1 choices.length :=
      singletons_succ 0 choices.length
    rw [← hs]
    rfl
  rw [h]
  cases choices with
  | nil => decide
  | cons cup choices =>
    rw [run_row]
    cases cup
    · change run 1 choices ((verticalEdges 0).foldl joinComponents (frontier 0 ++ frontier 1)) = _
      rw [initial_vertical, run_through _ (by decide), cupCount_false]
    · change run 1 choices ((cupEdges 0).foldl joinComponents (frontier 0 ++ frontier 1)) = _
      rw [initial_cup, run_cap _ _ _ (by decide), cupCount_true]
      simp [Nat.add_comm]

end Jones.TwoStrand
