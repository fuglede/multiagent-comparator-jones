import Proofs.ResolutionComponents
import Proofs.DirectedCutComponents

namespace Jones.SmoothingOrientation

/-- At each row, even columns run down and odd columns run up. -/
def source (row col : Nat) : Vertex :=
  if col % 2 = 0 then (row, col) else (row + 1, col)

def target (row col : Nat) : Vertex :=
  if col % 2 = 0 then (row + 1, col) else (row, col)

theorem source_column (row col : Nat) : (source row col).2 = col := by
  unfold source
  split <;> rfl

theorem target_column (row col : Nat) : (target row col).2 = col := by
  unfold target
  split <;> rfl

/-- The cap and cup exchange the target columns of the two neighboring
sources. The other columns retain their targets. -/
def exchange (index col : Nat) : Nat :=
  if col = index then index + 1 else if col = index + 1 then index else col

theorem exchange_involutive (i c : Nat) : exchange i (exchange i c) = c := by
  by_cases h : c = i
  · subst c
    simp [exchange]
  · by_cases h' : c = i + 1
    · subst c
      simp [exchange]
    · simp [exchange, h, h']

theorem exchange_in_range {i c n : Nat} (hi : i < n) (hc : c ≤ n) :
    exchange i c ≤ n := by
  unfold exchange
  split
  · omega
  · split <;> omega

/-- Directed form of a smoothed row. Index the source vertices by their column. -/
def directedRowEdge (row index : Nat) (capCup : Bool) (col : Nat) : Edge :=
  (source row col, target row (if capCup then exchange index col else col))

private theorem vertical_directions (r c : Nat) :
    directedRowEdge r 0 false c = ((r, c), (r + 1, c)) ∨
      directedRowEdge r 0 false c = ((r + 1, c), (r, c)) := by
  by_cases h : c % 2 = 0 <;> simp [directedRowEdge, source, target, h]

private theorem cap_directions (r i : Nat) :
    (directedRowEdge r i true i = ((r, i), (r, i + 1)) ∧
      directedRowEdge r i true (i + 1) = ((r + 1, i + 1), (r + 1, i))) ∨
    (directedRowEdge r i true i = ((r + 1, i), (r + 1, i + 1)) ∧
      directedRowEdge r i true (i + 1) = ((r, i + 1), (r, i))) := by
  by_cases h : i % 2 = 0
  · have hs : (i + 1) % 2 ≠ 0 := by omega
    exact .inl (by simp [directedRowEdge, exchange, source, target, h, hs])
  · have hs : (i + 1) % 2 = 0 := by omega
    exact .inr (by simp [directedRowEdge, exchange, source, target, h, hs])

private def routing (capCup : Bool) : Routing := if capCup then .capCup else .vertical

/-- Each directed row edge agrees with a row edge up to reversal. -/
theorem directedRowEdge_sound {n r c : Nat} (i : Fin n) (capCup : Bool) (hc : c ≤ n) :
    let e := directedRowEdge r i.val capCup c
    e ∈ rowEdges r i (routing capCup) ∨ e.swap ∈ rowEdges r i (routing capCup) := by
  by_cases h : c = i.val
  · subst c
    cases capCup
    · change directedRowEdge r 0 false i.val ∈ rowEdges r i .vertical ∨ _
      rcases vertical_directions r i.val with he | he
      · rw [he]
        exact .inl (by simp [rowEdges])
      · right
        change (directedRowEdge r 0 false i.val).swap ∈ rowEdges r i .vertical
        rw [he]
        simp [rowEdges]
    · rcases cap_directions r i.val with ⟨he, _⟩ | ⟨he, _⟩
      · change directedRowEdge r i.val true i.val ∈ rowEdges r i .capCup ∨ _
        rw [he]
        exact .inl (by simp [rowEdges])
      · change directedRowEdge r i.val true i.val ∈ rowEdges r i .capCup ∨ _
        rw [he]
        exact .inl (by simp [rowEdges])
  · by_cases h' : c = i.val + 1
    · subst c
      cases capCup
      · change directedRowEdge r 0 false (i.val + 1) ∈ rowEdges r i .vertical ∨ _
        rcases vertical_directions r (i.val + 1) with he | he
        · rw [he]
          exact .inl (by simp [rowEdges])
        · right
          change (directedRowEdge r 0 false (i.val + 1)).swap ∈ rowEdges r i .vertical
          rw [he]
          simp [rowEdges]
      · rcases cap_directions r i.val with ⟨_, he⟩ | ⟨_, he⟩
        · right
          change (directedRowEdge r i.val true (i.val + 1)).swap ∈ rowEdges r i .capCup
          rw [he]
          simp [rowEdges]
        · right
          change (directedRowEdge r i.val true (i.val + 1)).swap ∈ rowEdges r i .capCup
          rw [he]
          simp [rowEdges]
    · have hUnchanged : directedRowEdge r i.val capCup c = directedRowEdge r 0 false c := by
        cases capCup <;> simp [directedRowEdge, exchange, h, h']
      change directedRowEdge r i.val capCup c ∈ rowEdges r i (routing capCup) ∨
        (directedRowEdge r i.val capCup c).swap ∈ rowEdges r i (routing capCup)
      have hm : ((r, c), (r + 1, c)) ∈ rowEdges r i (routing capCup) := by
        apply List.mem_append_right
        exact List.mem_map.mpr ⟨c, List.mem_filter.mpr
          ⟨List.mem_range.mpr (by omega), by simp [h, h']⟩, rfl⟩
      rw [hUnchanged]
      rcases vertical_directions r c with he | he
      · exact .inl (he ▸ hm)
      · exact .inr (by simpa [he] using hm)

/-- Every smoothing edge is represented by a directed row edge. -/
theorem directedRowEdge_complete {n r : Nat} (i : Fin n) (capCup : Bool) {e : Edge}
    (h : e ∈ rowEdges r i (routing capCup)) :
    ∃ c ≤ n, directedRowEdge r i.val capCup c = e ∨
      directedRowEdge r i.val capCup c = e.swap := by
  have hi := i.isLt
  simp only [rowEdges, List.mem_append] at h
  rcases h with hp | ho
  · cases capCup
    · simp only [routing, Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨i.val, by omega, vertical_directions _ _⟩
      · exact ⟨i.val + 1, by omega, vertical_directions _ _⟩
    · simp only [routing, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rcases cap_directions r i.val with ⟨he, _⟩ | ⟨_, he⟩
        · exact ⟨i.val, by omega, .inl he⟩
        · exact ⟨i.val + 1, by omega, .inr he⟩
      · rcases cap_directions r i.val with ⟨_, he⟩ | ⟨he, _⟩
        · exact ⟨i.val + 1, by omega, .inr he⟩
        · exact ⟨i.val, by omega, .inl he⟩
  · obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hRange, hFilter⟩ := List.mem_filter.mp hcol
    have hc : col ≤ n := by simpa [Nat.lt_succ_iff] using hRange
    have hne : col ≠ i.val ∧ col ≠ i.val + 1 := by simpa using hFilter
    refine ⟨col, hc, ?_⟩
    have he : directedRowEdge r i.val capCup col = directedRowEdge r 0 false col := by
      cases capCup <;> simp [directedRowEdge, exchange, hne.1, hne.2]
    rw [he]
    exact vertical_directions _ _

/-- Changing the smoothing swaps exactly the two indicated successors. -/
theorem switch_edges (r i : Nat) :
    directedRowEdge r i true i =
        ((directedRowEdge r i false i).1, (directedRowEdge r i false (i + 1)).2) ∧
    directedRowEdge r i true (i + 1) =
        ((directedRowEdge r i false (i + 1)).1, (directedRowEdge r i false i).2) := by
  simp [directedRowEdge, exchange]

theorem switch_other {r i c : Nat} (h : c ≠ i) (h' : c ≠ i + 1) :
    directedRowEdge r i true c = directedRowEdge r i false c := by
  simp [directedRowEdge, exchange, h, h']

/-- The extra row index m is the edge joining bottom to top. -/
def nextRow (m r : Nat) : Nat := if r < m then r + 1 else 0

def previousRow (m r : Nat) : Nat := if r = 0 then m else r - 1

private theorem nextRow_in_range (m r : Nat) : nextRow m r ≤ m := by
  unfold nextRow
  split <;> omega

private theorem previousRow_in_range {m r : Nat} (h : r ≤ m) : previousRow m r ≤ m := by
  unfold previousRow
  split <;> omega

private theorem nextRow_previousRow {m r : Nat} (hr : r ≤ m) :
    nextRow m (previousRow m r) = r := by
  by_cases h : r = 0
  · subst r
    simp [nextRow, previousRow]
  · have hlt : r - 1 < m := by omega
    simp [previousRow, nextRow, h, hlt]
    omega

private theorem previousRow_nextRow {m r : Nat} (hr : r ≤ m) :
    previousRow m (nextRow m r) = r := by
  by_cases h : r < m
  · simp [nextRow, previousRow, h]
  · have hm : r = m := by omega
    simp [nextRow, previousRow, hm]

/-- Row and column indices for the grid, with the bottom boundary included. -/
def InGrid (n m : Nat) (v : Vertex) : Prop := v.1 ≤ m ∧ v.2 ≤ n

abbrev SmoothRow (n : Nat) := Fin n × Bool

def toRouting (r : SmoothRow n) : Fin n × Routing :=
  (r.1, if r.2 then .capCup else .vertical)

/-- The target column under a row smoothing, with the closure row acting as identity. -/
def columnMatch (rows : List (SmoothRow n)) (v : Vertex) : Vertex :=
  (v.1, match rows[v.1]? with
    | some (i, true) => exchange i.val v.2
    | _ => v.2)

private theorem columnMatch_involutive (rows : List (SmoothRow n)) (v : Vertex) :
    columnMatch rows (columnMatch rows v) = v := by
  rcases v with ⟨r, c⟩
  cases h : rows[r]? with
  | none => simp [columnMatch, h]
  | some a =>
    rcases a with ⟨i, b⟩
    cases b <;> simp [columnMatch, h, exchange_involutive]

private theorem columnMatch_in_grid (rows : List (SmoothRow n)) {v : Vertex}
    (h : InGrid n rows.length v) : InGrid n rows.length (columnMatch rows v) := by
  refine ⟨h.1, ?_⟩
  cases hr : rows[v.1]? with
  | none => simpa [columnMatch, hr] using h.2
  | some a =>
    rcases a with ⟨i, b⟩
    cases b
    · simpa [columnMatch, hr] using h.2
    · simpa [columnMatch, hr] using exchange_in_range i.isLt h.2

private def shiftRows (f : Nat → Nat) (parity : Nat) (v : Vertex) : Vertex :=
  (if v.2 % 2 = parity then f v.1 else v.1, v.2)

private theorem shiftRows_in_grid {m n parity : Nat} {f : Nat → Nat}
    (hf : ∀ r ≤ m, f r ≤ m) {v : Vertex} (h : InGrid n m v) :
    InGrid n m (shiftRows f parity v) := by
  refine ⟨?_, h.2⟩
  change (if v.2 % 2 = parity then f v.1 else v.1) ≤ m
  split
  · exact hf _ h.1
  · exact h.1

private theorem shiftRows_inverse {m n parity : Nat} {f g : Nat → Nat}
    (hf : ∀ r ≤ m, g (f r) = r) {v : Vertex} (h : InGrid n m v) :
    shiftRows g parity (shiftRows f parity v) = v := by
  rcases v with ⟨r, c⟩
  by_cases hp : c % 2 = parity
  · simp [shiftRows, hp, hf r h.1]
  · simp [shiftRows, hp]

/-- A directed edge slot specifies its row and the column of its source.
Odd columns use the following row boundary as source. -/
def tail (m : Nat) (slot : Vertex) : Vertex :=
  shiftRows (nextRow m) 1 slot

private def tailInverse (m : Nat) (v : Vertex) : Vertex :=
  shiftRows (previousRow m) 1 v

/-- Apply the column permutation, then use the following row boundary
as target in even columns. -/
def head (rows : List (SmoothRow n)) (slot : Vertex) : Vertex :=
  shiftRows (nextRow rows.length) 0 (columnMatch rows slot)

private def headInverse (rows : List (SmoothRow n)) (v : Vertex) : Vertex :=
  columnMatch rows (shiftRows (previousRow rows.length) 0 v)

/-- Follow a smoothing circle in its checkerboard orientation. -/
def successor (rows : List (SmoothRow n)) (v : Vertex) : Vertex :=
  head rows (tailInverse rows.length v)

def predecessor (rows : List (SmoothRow n)) (v : Vertex) : Vertex :=
  tail rows.length (headInverse rows v)

private theorem head_in_grid (rows : List (SmoothRow n)) {v : Vertex}
    (h : InGrid n rows.length v) : InGrid n rows.length (head rows v) :=
  shiftRows_in_grid (fun r _ => nextRow_in_range _ r) (columnMatch_in_grid rows h)

private theorem headInverse_in_grid (rows : List (SmoothRow n)) {v : Vertex}
    (h : InGrid n rows.length v) : InGrid n rows.length (headInverse rows v) :=
  columnMatch_in_grid rows (shiftRows_in_grid (fun _ hr => previousRow_in_range hr) h)

private theorem tail_in_grid {m n : Nat} {v : Vertex} (h : InGrid n m v) :
    InGrid n m (tail m v) :=
  shiftRows_in_grid (fun r _ => nextRow_in_range _ r) h

private theorem tailInverse_in_grid {m n : Nat} {v : Vertex} (h : InGrid n m v) :
    InGrid n m (tailInverse m v) :=
  shiftRows_in_grid (fun _ hr => previousRow_in_range hr) h

theorem successor_in_grid (rows : List (SmoothRow n)) {v : Vertex}
    (h : InGrid n rows.length v) : InGrid n rows.length (successor rows v) :=
  head_in_grid rows (tailInverse_in_grid h)

theorem predecessor_in_grid (rows : List (SmoothRow n)) {v : Vertex}
    (h : InGrid n rows.length v) : InGrid n rows.length (predecessor rows v) :=
  tail_in_grid (headInverse_in_grid rows h)

theorem predecessor_successor (rows : List (SmoothRow n)) {v : Vertex}
    (h : InGrid n rows.length v) : predecessor rows (successor rows v) = v := by
  unfold predecessor successor head headInverse
  rw [shiftRows_inverse (fun _ => previousRow_nextRow) (columnMatch_in_grid rows (tailInverse_in_grid h)),
    columnMatch_involutive]
  exact shiftRows_inverse (fun _ => nextRow_previousRow) h

theorem successor_predecessor (rows : List (SmoothRow n)) {v : Vertex}
    (h : InGrid n rows.length v) : successor rows (predecessor rows v) = v := by
  unfold predecessor successor tail tailInverse
  rw [shiftRows_inverse (fun _ => previousRow_nextRow) (headInverse_in_grid rows h)]
  unfold head headInverse
  rw [columnMatch_involutive]
  exact shiftRows_inverse (fun _ => nextRow_previousRow) h

/-- At each ordinary row, the grid permutation uses exactly the oriented local edge. -/
theorem slot_at_row (rows : List (SmoothRow n)) (r c : Nat) (i : Fin n) (capCup : Bool)
    (hr : rows[r]? = some (i, capCup)) :
    (tail rows.length (r, c), head rows (r, c)) = directedRowEdge r i.val capCup c := by
  have hlt : r < rows.length := (List.getElem?_eq_some_iff.mp hr).1
  let d := if capCup then exchange i.val c else c
  have hc : columnMatch rows (r, c) = (r, d) := by
    unfold columnMatch
    change (r, (match rows[r]? with
      | some (j, true) => exchange j.val c
      | _ => c)) = (r, d)
    rw [hr]
    cases capCup <;> rfl
  change (shiftRows (nextRow rows.length) 1 (r, c),
    shiftRows (nextRow rows.length) 0 (columnMatch rows (r, c))) =
      (source r c, target r d)
  rw [hc]
  have hnext : nextRow rows.length r = r + 1 := ite_eq_left hlt
  apply Prod.ext
  · have hpar : c % 2 = 1 ↔ ¬c % 2 = 0 := by omega
    by_cases h : c % 2 = 0 <;> simp [shiftRows, source, hnext, hpar, h]
  · by_cases h : d % 2 = 0 <;> simp [shiftRows, target, hnext, h]

/-- At the final row slot, the grid permutation uses the closure arc. -/
theorem slot_at_closure (rows : List (SmoothRow n)) (c : Nat) :
    let e : Edge := ((rows.length, c), (0, c))
    (tail rows.length (rows.length, c), head rows (rows.length, c)) =
      if c % 2 = 0 then e else e.swap := by
  by_cases hc : c % 2 = 0
  · simp [tail, head, shiftRows, columnMatch, nextRow, hc]
  · have hc' : c % 2 = 1 := by omega
    simp [tail, head, shiftRows, columnMatch, nextRow, hc']

private theorem tail_injective_on_grid {m n : Nat} {s t : Vertex}
    (hs : InGrid n m s) (ht : InGrid n m t) (h : tail m s = tail m t) : s = t := by
  have hh := congrArg (tailInverse m) h
  change shiftRows (previousRow m) 1 (shiftRows (nextRow m) 1 s) =
    shiftRows (previousRow m) 1 (shiftRows (nextRow m) 1 t) at hh
  rw [shiftRows_inverse (fun _ => previousRow_nextRow) hs,
    shiftRows_inverse (fun _ => previousRow_nextRow) ht] at hh
  exact hh

/-- Each vertex is the directed source of one of the row slots. -/
theorem exists_slot_tail {m n : Nat} {v : Vertex} (hv : InGrid n m v) :
    ∃ s, InGrid n m s ∧ tail m s = v :=
  ⟨tailInverse m v,tailInverse_in_grid hv,shiftRows_inverse (fun _ => nextRow_previousRow) hv⟩

theorem successor_at_slot (rows : List (SmoothRow n)) {s : Vertex}
    (hs : InGrid n rows.length s) : successor rows (tail rows.length s) = head rows s := by
  unfold successor tail tailInverse
  rw [shiftRows_inverse (fun _ => previousRow_nextRow) hs]

private theorem head_set (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (hr : rows[r]? = some (i, false)) (s : Vertex) :
    head (rows.set r (i, true)) s =
      if s.1 = r then head rows (s.1, exchange i.val s.2) else head rows s := by
  have hlt : r < rows.length := (List.getElem?_eq_some_iff.mp hr).1
  rcases s with ⟨k, c⟩
  by_cases hk : k = r
  · subst k
    unfold head columnMatch
    simp only [List.length_set, List.getElem?_set_self hlt, hr, ite_true]
  · have hkr := Ne.symm hk
    simp only [head, columnMatch, List.length_set, ite_eq_right hk,
      List.getElem?_set_ne hkr]

/-- At every other vertex the successor is unchanged. At the two indicated
sources the successor values are exchanged. This holds for arbitrary
other smoothing rows in the closure. -/
theorem successor_switch (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (hr : rows[r]? = some (i, false)) (v : Vertex) (hv : InGrid n rows.length v) :
    successor (rows.set r (i, true)) v =
      if v = source r i.val then successor rows (source r (i.val + 1))
      else if v = source r (i.val + 1) then successor rows (source r i.val)
      else successor rows v := by
  have hi := i.isLt
  have hlt : r < rows.length := (List.getElem?_eq_some_iff.mp hr).1
  let s := tailInverse rows.length v
  have hs : InGrid n rows.length s := tailInverse_in_grid hv
  have htail : tail rows.length s = v :=
    shiftRows_inverse (fun _ => nextRow_previousRow) hv
  have hsource (c : Nat) : tail rows.length (r, c) = source r c := by
    exact congrArg Prod.fst (slot_at_row rows r c i false hr)
  have heq {c : Nat} (hc : c ≤ n) : v = source r c ↔ s = (r, c) := by
    rw [← htail, ← hsource]
    exact ⟨tail_injective_on_grid hs ⟨by omega, hc⟩, congrArg (tail rows.length)⟩
  have oldSucc (c : Nat) (hc : c ≤ n) : successor rows (source r c) = head rows (r, c) := by
    rw [← hsource]
    exact successor_at_slot rows ⟨by omega, hc⟩
  change head (rows.set r (i, true)) (tailInverse (rows.set r (i, true)).length v) = _
  rw [List.length_set, head_set rows hr]
  change (if s.1 = r then head rows (s.1, exchange i.val s.2) else head rows s) = _
  simp only [heq (by omega : i.val ≤ n), heq (by omega : i.val + 1 ≤ n),
    oldSucc i.val (by omega), oldSucc (i.val + 1) (by omega)]
  rcases (show ∃ a b, s = (a,b) from ⟨s.1, s.2, rfl⟩) with ⟨a, b, hab⟩
  have old : successor rows v = head rows s := rfl
  by_cases ha : a = r
  · subst a
    by_cases hb : b = i.val
    · simp [hab, exchange, hb]
    · by_cases hb' : b = i.val + 1
      · simp [hab, exchange, hb']
      · simp [old, hab, exchange, hb, hb']
  · simp [old, hab, ha]

open ResolutionComponents ComponentGraph

/-- Each directed slot is one of the smoothed closure edges up to reversal. -/
theorem slot_is_edge (rows : List (SmoothRow n)) {s : Vertex} (hs : InGrid n rows.length s) :
    let e := (tail rows.length s, head rows s)
    e ∈ closedEdges (rows.map toRouting) ∨ e.swap ∈ closedEdges (rows.map toRouting) := by
  rcases s with ⟨r, c⟩
  have hc : c ≤ n := hs.2
  by_cases hr : r < rows.length
  · rcases hR : rows[r] with ⟨i, capCup⟩
    have hrow : rows[r]? = some (i, capCup) := by rw [List.getElem?_eq_getElem hr, hR]
    rw [slot_at_row rows r c i capCup hrow]
    have hLift {e : Edge} (he : e ∈ rowEdges r i (routing capCup)) :
        e ∈ closedEdges (rows.map toRouting) := by
      apply List.mem_append_left
      refine List.mem_flatMap.mpr ⟨((i, routing capCup), r), ?_, he⟩
      apply List.mk_mem_zipIdx_iff_getElem?.mpr
      simp only [List.getElem?_map, hrow, Option.map_some, toRouting, routing]
    exact (directedRowEdge_sound i capCup hc).imp hLift hLift
  · have heq : r = rows.length := by have := hs.1; omega
    subst r
    rw [slot_at_closure]
    have he : ((rows.length, c), (0, c)) ∈ closedEdges (rows.map toRouting) := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), by simp⟩
    by_cases h : c % 2 = 0
    · simp [h, he]
    · simp [h, he]

private theorem slot_represents_edge (rows : List (SmoothRow n)) {e : Edge}
    (he : e ∈ closedEdges (rows.map toRouting)) :
    ∃ s, InGrid n rows.length s ∧
      let d := (tail rows.length s, head rows s)
      d = e ∨ d = e.swap := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨⟨⟨i, u⟩, r⟩, hr, he⟩ := List.mem_flatMap.mp he
    have hr := List.mk_mem_zipIdx_iff_getElem?.mp hr
    simp only [List.getElem?_map] at hr
    obtain ⟨⟨j, c⟩, hrow, heq⟩ := Option.map_eq_some_iff.mp hr
    have hi : j = i := congrArg Prod.fst heq
    have hu : routing c = u := congrArg Prod.snd heq
    subst i
    subst u
    have hlt : r < rows.length := (List.getElem?_eq_some_iff.mp hrow).1
    obtain ⟨col, hcol, hEdge⟩ := directedRowEdge_complete j c he
    refine ⟨(r, col), ⟨by omega, hcol⟩, ?_⟩
    simpa only [slot_at_row rows r col j c hrow] using hEdge
  · obtain ⟨col, hcol, rfl⟩ := List.mem_map.mp he
    have hcol : col ≤ n := by simpa [Nat.lt_succ_iff] using hcol
    refine ⟨(rows.length, col), ⟨Nat.le_refl _, hcol⟩, ?_⟩
    rw [slot_at_closure]
    by_cases h : col % 2 = 0 <;> simp [h]

/-- Edges from the checked permutation on the grid, one for each source vertex. -/
def successorEdges (rows : List (SmoothRow n)) : List Edge :=
  (closedVertices n rows.length).map fun v => (v, successor rows v)

private theorem edge_to_successorEdges (rows : List (SmoothRow n)) {x y : Vertex}
    (h : (x,y) ∈ closedEdges (rows.map toRouting)) :
    Connected (successorEdges rows) x y := by
  obtain ⟨s, hs, hd⟩ := slot_represents_edge rows h
  have hm : (tail rows.length s, head rows s) ∈ successorEdges rows := by
    refine List.mem_map.mpr ⟨tail rows.length s, ?_, ?_⟩
    · exact mem_closedVertices.mpr (tail_in_grid hs)
    · rw [successor_at_slot rows hs]
  rcases hd with hd | hd
  · exact .edge (hd ▸ hm)
  · rw [hd] at hm
    exact (.edge hm : Connected _ y x).symm

private theorem successorEdge_to_closed (rows : List (SmoothRow n)) {x y : Vertex}
    (h : (x,y) ∈ successorEdges rows) :
    Connected (closedEdges (rows.map toRouting)) x y := by
  obtain ⟨v, hv, heq⟩ := List.mem_map.mp h
  have hx : v = x := congrArg Prod.fst heq
  have hy : successor rows v = y := congrArg Prod.snd heq
  subst x
  subst y
  let s := tailInverse rows.length v
  have hv := mem_closedVertices.mp hv
  have hs : InGrid n rows.length s := tailInverse_in_grid hv
  have htail : tail rows.length s = v := shiftRows_inverse (fun _ => nextRow_previousRow) hv
  have hhead : head rows s = successor rows v := rfl
  have he := slot_is_edge rows hs
  rw [htail, hhead] at he
  rcases he with hForward | hBackward
  · exact .edge hForward
  · exact (.edge hBackward : Connected _ (successor rows v) v).symm

private theorem connected_of_edges {es fs : List Edge} {x y : Vertex}
    (h : Connected es x y) (step : ∀ {a b}, (a,b) ∈ es → Connected fs a b) :
    Connected fs x y := by
  induction h with
  | refl _ => exact .refl _
  | edge h => exact step h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Orienting the smoothing circles by the grid permutation preserves their
undirected connectivity exactly. -/
theorem connected_iff_successorEdges (rows : List (SmoothRow n)) (x y : Vertex) :
    Connected (closedEdges (rows.map toRouting)) x y ↔
      Connected (successorEdges rows) x y :=
  ⟨fun h => connected_of_edges h (edge_to_successorEdges rows),
    fun h => connected_of_edges h (successorEdge_to_closed rows)⟩

open DirectedCutComponents

private theorem successorEdges_valid (rows : List (SmoothRow n)) (e : Edge)
    (he : e ∈ successorEdges rows) :
    e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact ⟨hv, mem_closedVertices.mpr (successor_in_grid rows (mem_closedVertices.mp hv))⟩

/-- The oriented successors permute the vertices of the full closure grid. -/
theorem successor_vertices_perm (rows : List (SmoothRow n)) :
    ((closedVertices n rows.length).map (successor rows)).Perm (closedVertices n rows.length) := by
  let vs := closedVertices n rows.length
  have hn := closedVertices_nodup n rows.length
  have hnMap : (vs.map (successor rows)).Nodup := by
    apply List.pairwise_map.mpr
    apply hn.imp_of_mem
    intro x y hx hy ne eq
    have hh := congrArg (predecessor rows) eq
    rw [predecessor_successor rows (mem_closedVertices.mp hx),
      predecessor_successor rows (mem_closedVertices.mp hy)] at hh
    exact ne hh
  apply (List.perm_ext_iff_of_nodup hnMap hn).mpr
  intro v
  constructor
  · intro hm
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
    exact mem_closedVertices.mpr (successor_in_grid rows (mem_closedVertices.mp hx))
  · intro hm
    exact List.mem_map.mpr ⟨predecessor rows v,
      mem_closedVertices.mpr (predecessor_in_grid rows (mem_closedVertices.mp hm)),
      successor_predecessor rows (mem_closedVertices.mp hm)⟩

theorem componentCount_eq_successorGraph (rows : List (SmoothRow n)) :
    componentCount (rows.map toRouting) =
      graphComponentCount (closedVertices n rows.length) (successorEdges rows) := by
  have h := graphComponentCount_congr (closedVertices n rows.length)
    (closedEdges (rows.map toRouting)) (successorEdges rows)
    (closedVertices_nodup _ _)
    (by intro e he; simpa only [List.length_map] using closedEdges_endpoints he)
    (successorEdges_valid rows) (connected_iff_successorEdges rows)
  rw [← closedComponents_length]
  simpa only [closedComponents, graphComponentCount, List.length_map] using h

/-- A vertical-to-cap-and-cup switch splits one circle if the two source
vertices share a circle, and merges two circles if they are separate. -/
theorem componentCount_switch_classified (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (hr : rows[r]? = some (i, false)) :
    let changed := rows.set r (i, true)
    let a := source r i.val
    let b := source r (i.val + 1)
    (Connected (successorEdges rows) a b ∧
        componentCount (rows.map toRouting) + 1 = componentCount (changed.map toRouting)) ∨
      (¬ Connected (successorEdges rows) a b ∧
        componentCount (changed.map toRouting) + 1 = componentCount (rows.map toRouting)) := by
  let changed := rows.set r (i, true)
  let a := source r i.val
  let b := source r (i.val + 1)
  let vs := closedVertices n rows.length
  let f := successor rows
  let g := successor changed
  let es := cutEdges vs f a b
  let restored := es ++ [(a,f a),(b,f b)]
  let swapped := es ++ [(a,f b),(b,f a)]
  have hi := i.isLt
  have hlt : r < rows.length := (List.getElem?_eq_some_iff.mp hr).1
  have ha : a ∈ vs := by
    apply mem_closedVertices.mpr
    unfold a source
    split <;> (constructor <;> dsimp <;> omega)
  have hb : b ∈ vs := by
    apply mem_closedVertices.mpr
    unfold b source
    split <;> (constructor <;> dsimp <;> omega)
  have ne : a ≠ b := by
    intro h
    have hc := congrArg Prod.snd h
    simp [a, b, source_column] at hc
  have hn := closedVertices_nodup n rows.length
  have hm := successor_vertices_perm rows
  have hOld : restored.Perm (successorEdges rows) :=
    restore_edges_perm vs f f a b hn ha hb ne (by intros; rfl)
  have hSwap (x : Vertex) (hx : x ∈ vs) :
      g x = if x = a then f b else if x = b then f a else f x :=
    successor_switch rows hr x (mem_closedVertices.mp hx)
  have hGA : g a = f b := by simpa using hSwap a ha
  have hGB : g b = f a := by simpa [ne.symm] using hSwap b hb
  have hNew : swapped.Perm (successorEdges changed) := by
    have h := restore_edges_perm vs f g a b hn ha hb ne
      (fun x hx h1 h2 => by simpa [h1,h2] using (hSwap x hx).symm)
    simpa only [hGA, hGB, successorEdges, changed, List.length_set] using h
  have hCountOld := graphComponentCount_perm vs hn (successorEdges_valid rows) hOld.symm
  have hCountNew := graphComponentCount_perm vs hn
    (by intro e he; simpa only [changed, List.length_set] using successorEdges_valid changed e he)
    hNew.symm
  have connected : Connected restored a b ↔ Connected (successorEdges rows) a b :=
    ⟨fun path => connected_of_edges path (fun h => .edge (hOld.mem_iff.mp h)),
      fun path => connected_of_edges path (fun h => .edge (hOld.mem_iff.mpr h))⟩
  have countOld : componentCount (rows.map toRouting) = graphComponentCount vs restored :=
    (componentCount_eq_successorGraph rows).trans hCountOld
  have countNew : componentCount (changed.map toRouting) = graphComponentCount vs swapped := by
    rw [componentCount_eq_successorGraph, show changed.length = rows.length from List.length_set]
    exact hCountNew
  have classified := swap_componentCount_classified vs f a b hn hm ha hb ne
  rcases classified with ⟨path, split⟩ | ⟨noPath, merge⟩
  · exact .inl ⟨connected.mp path, by rw [countOld, countNew]; exact split⟩
  · exact .inr ⟨fun path => noPath (connected.mpr path), by rw [countOld, countNew]; exact merge⟩

/-- Switching one braid resolution from vertical to cap and cup changes the
number of circles by exactly one. This includes arbitrary other smoothings
and the braid closure arcs. -/
theorem componentCount_switch (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (hr : rows[r]? = some (i, false)) :
    let changed := rows.set r (i, true)
    componentCount (rows.map toRouting) + 1 = componentCount (changed.map toRouting) ∨
      componentCount (changed.map toRouting) + 1 = componentCount (rows.map toRouting) :=
  (componentCount_switch_classified rows hr).imp And.right And.right

/-- When every row is vertical, a single switch joins adjacent circles. -/
theorem componentCount_switch_vertical (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (hr : rows[r]? = some (i, false)) (vertical : ∀ row ∈ rows, row.2 = false) :
    componentCount ((rows.set r (i, true)).map toRouting) + 1 =
      componentCount (rows.map toRouting) := by
  have column (v : Vertex) : (successor rows v).2 = v.2 := by
    unfold successor head
    simp only [tailInverse, shiftRows, columnMatch]
    split
    · rename_i j h
      have hm : (j, true) ∈ rows := List.mem_of_getElem? h
      have impossible := vertical _ hm
      cases impossible
    · rfl
  have pathColumn {x y : Vertex} (path : Connected (successorEdges rows) x y) :
      x.2 = y.2 := by
    induction path with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | edge h =>
      obtain ⟨v, _, eq⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact (column v).symm
  rcases componentCount_switch_classified rows hr with ⟨path, _⟩ | ⟨_, merge⟩
  · have impossible := pathColumn path
    simp [source_column] at impossible
  · exact merge

end Jones.SmoothingOrientation
