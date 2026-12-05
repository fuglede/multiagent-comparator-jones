import Proofs.ClosureRowEdges
import Proofs.GraphComponentProjection

/-!
# An interval of columns in a padded resolution graph

Inside the interval, rows before and after the active block contain
only vertical edges. Collapsing those paths recovers the small closure.
-/

namespace Jones.ResolutionColumnInterval

open ClosureRowEdges ComponentGraph DirectedCutComponents ResolutionComponents

def inColumns (first width : Nat) (col : Nat) : Bool :=
  decide (first ≤ col ∧ col ≤ first + width)

theorem inColumns_iff {first width col : Nat} :
    inColumns first width col = true ↔ first ≤ col ∧ col ≤ first + width := by
  simp [inColumns]

def liftRow (first : Nat) (fits : first + k ≤ n) (row : Fin k × Routing) : Fin n × Routing :=
  (⟨row.1.val + first, by have := row.1.isLt; omega⟩, row.2)

/-- A row that is vertical on the entire selected column interval. -/
def Neutral (first width : Nat) (row : Fin n × Routing) : Prop :=
  row.2 = .vertical ∨ row.1.val + 1 < first ∨ first + width < row.1.val

def vertices (first width n length : Nat) : List Vertex :=
  (closedVertices n length).filter (fun x => inColumns first width x.2)

def edges (first width : Nat) (rows : Rows n) : List Edge :=
  (closedEdges rows).filter (fun e => inColumns first width e.1.2)

private def embed (skip first : Nat) (x : Vertex) : Vertex := (x.1 + skip, x.2 + first)

private def shiftEdge (skip first : Nat) (e : Edge) : Edge :=
  (embed skip first e.1, embed skip first e.2)

private theorem localPair_shift (skip first r i : Nat) (routing : Routing) :
    (localPair r i routing).map (shiftEdge skip first) = localPair (r + skip) (i + first) routing := by
  cases routing <;> simp [localPair, through, shiftEdge, embed, Nat.add_right_comm]

private theorem localPair_columns {r i : Nat} {routing : Routing} {e : Edge}
    (he : e ∈ localPair r i routing) :
    (e.1.2 = i ∨ e.1.2 = i+1) ∧ (e.2.2 = i ∨ e.2.2 = i+1) := by
  cases routing <;> simp only [localPair, List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl <;> simp [through]

private theorem through_neutral (first width r c : Nat) (row : Fin n × Routing)
    (neutral : Neutral first width row) (inside : inColumns first width c) (bound : c ≤ n) :
    through r c ∈ rowEdges r row.1 row.2 := by
  apply (row_mem_iff _ _ _).mpr
  by_cases a : c = row.1.val
  · have mode : row.2 = .vertical := by
      obtain ⟨hl, hh⟩ := inColumns_iff.mp inside
      rcases neutral with h | h | h
      · exact h
      · omega
      · omega
    exact .inl (by simp [mode, localPair, a])
  · by_cases b : c = row.1.val + 1
    · have mode : row.2 = .vertical := by
        obtain ⟨hl, hh⟩ := inColumns_iff.mp inside
        rcases neutral with h | h | h
        · exact h
        · omega
        · omega
      exact .inl (by simp [mode, localPair, b])
    · exact .inr ⟨c, bound, a, b, rfl⟩

private theorem neutral_edge {first width r : Nat} {row : Fin n × Routing} {e : Edge}
    (neutral : Neutral first width row) (member : e ∈ rowEdges r row.1 row.2)
    (inside : inColumns first width e.1.2) : e = through r e.1.2 := by
  rcases (row_mem_iff _ _ _).mp member with pair | ⟨c, _, _, _, rfl⟩
  · have hit := (localPair_columns pair).1
    obtain ⟨hl, hh⟩ := inColumns_iff.mp inside
    rcases neutral with h | h | h
    · rw [h] at pair
      simp only [localPair, List.mem_cons, List.not_mem_nil, or_false] at pair
      rcases pair with rfl | rfl <;> rfl
    · omega
    · omega
  · rfl

private theorem lifted_row_lift (first skip r : Nat) (fits : first + k ≤ n)
    (row : Fin k × Routing) {e : Edge} (member : e ∈ rowEdges r row.1 row.2) :
    shiftEdge skip first e ∈ rowEdges (r+skip) (liftRow first fits row).1 row.2 := by
  apply (row_mem_iff _ _ _).mpr
  rcases (row_mem_iff _ _ _).mp member with pair | ⟨c, hc, h₁, h₂, rfl⟩
  · left
    rw [show (liftRow first fits row).1.val = row.1.val + first from rfl, ← localPair_shift]
    exact List.mem_map_of_mem pair
  · right
    refine ⟨c+first, by omega, ?_, ?_, ?_⟩
    · change c + first ≠ row.1.val + first
      omega
    · change c + first ≠ row.1.val + first + 1
      omega
    · simp [shiftEdge, embed, through, Nat.add_right_comm]

private theorem lifted_row_project (first skip r : Nat) (fits : first + k ≤ n)
    (row : Fin k × Routing) {e : Edge}
    (member : e ∈ rowEdges (r+skip) (liftRow first fits row).1 row.2)
    (inside : inColumns first k e.1.2) :
    ∃ small ∈ rowEdges r row.1 row.2, shiftEdge skip first small = e := by
  rcases (row_mem_iff _ _ _).mp member with pair | ⟨c, _, h₁, h₂, rfl⟩
  · rw [show (liftRow first fits row).1.val = row.1.val + first from rfl, ← localPair_shift] at pair
    obtain ⟨small, hs, rfl⟩ := List.mem_map.mp pair
    exact ⟨small, (row_mem_iff _ _ _).mpr (.inl hs), rfl⟩
  · change c ≠ row.1.val + first at h₁
    change c ≠ row.1.val + first + 1 at h₂
    change inColumns first k c = true at inside
    have cols := inColumns_iff.mp inside
    refine ⟨through r (c-first), (row_mem_iff _ _ _).mpr
      (.inr ⟨c-first, by omega, by omega, by omega, rfl⟩), ?_⟩
    have hc : c - first + first = c := by omega
    simp [shiftEdge, embed, through, hc, Nat.add_right_comm]

/-- Every edge of the interval graph has both endpoints in the interval
when each row is either neutral or supported inside it. -/
theorem row_mem_columns {first width r : Nat} {row : Fin n × Routing} {e : Edge}
    (spec : Neutral first width row ∨ (first ≤ row.1.val ∧ row.1.val + 1 ≤ first + width))
    (member : e ∈ rowEdges r row.1 row.2) :
    inColumns first width e.1.2 = inColumns first width e.2.2 := by
  rcases (row_mem_iff _ _ _).mp member with pair | ⟨_, _, _, _, rfl⟩
  · obtain ⟨ha, hb⟩ := localPair_columns pair
    have same : e.1.2 = e.2.2 ∨ row.2 ≠ .vertical := by
      cases h : row.2
      · exact .inr (by simp)
      · left
        rw [h] at pair
        simp only [localPair, List.mem_cons, List.not_mem_nil, or_false] at pair
        rcases pair with rfl | rfl <;> rfl
      · exact .inr (by simp)
    rcases same with eq | different
    · rw [eq]
    · rcases spec with (h | h | h) | h
      · exact (different h).elim
      · have a : inColumns first width e.1.2 = false := by simp [inColumns]; omega
        have b : inColumns first width e.2.2 = false := by simp [inColumns]; omega
        rw [a, b]
      · have a : inColumns first width e.1.2 = false := by simp [inColumns]; omega
        have b : inColumns first width e.2.2 = false := by simp [inColumns]; omega
        rw [a, b]
      · rw [inColumns_iff.mpr (by omega), inColumns_iff.mpr (by omega)]
  · rfl

theorem closed_mem_columns {first width : Nat} {rows : Rows n}
    (spec : ∀ row ∈ rows, Neutral first width row ∨ (first ≤ row.1.val ∧ row.1.val + 1 ≤ first + width))
    {e : Edge} (member : e ∈ closedEdges rows) :
    inColumns first width e.1.2 = inColumns first width e.2.2 := by
  rcases (closed_edge_cases rows).mp member with ⟨r, hr, h⟩ | ⟨_, _, rfl⟩
  · exact row_mem_columns (spec _ (List.getElem_mem hr)) h
  · rfl

def placed (first : Nat) (fits : first + k ≤ n) (before after : Rows n) (middle : Rows k) : Rows n :=
  before ++ middle.map (liftRow first fits) ++ after

@[simp] theorem placed_length (first : Nat) (fits : first + k ≤ n)
    (before after : Rows n) (middle : Rows k) :
    (placed first fits before after middle).length = before.length + middle.length + after.length := by
  simp [placed, Nat.add_assoc]

private theorem placed_middle (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (t : Nat) (ht : t < middle.length) :
    (placed first fits before after middle)[t + before.length]'(by simp; omega) =
      liftRow first fits middle[t] := by
  simp only [placed, List.append_assoc]
  rw [List.getElem_append_right (as := before) (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [List.getElem_append_left (as := middle.map (liftRow first fits)) (by simpa)]
  simp

private theorem placed_padding (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (hb : ∀ row ∈ before, Neutral first k row) (ha : ∀ row ∈ after, Neutral first k row)
    (r : Nat) (hr : r < (placed first fits before after middle).length)
    (pad : r < before.length ∨ before.length + middle.length ≤ r) :
    Neutral first k (placed first fits before after middle)[r] := by
  rcases pad with low | high
  · simp only [placed, List.append_assoc]
    rw [List.getElem_append_left (as := before) low]
    exact hb _ (List.getElem_mem low)
  · simp only [placed]
    have h : (before ++ middle.map (liftRow first fits)).length ≤ r := by simpa using high
    rw [List.getElem_append_right (as := before ++ middle.map (liftRow first fits)) h]
    exact ha _ (List.getElem_mem _)

private def squash (skip depth first : Nat) (x : Vertex) : Vertex :=
  (min (x.1 - skip) depth, x.2 - first)

private theorem squash_embed (skip depth first : Nat) {x : Vertex} (h : x.1 ≤ depth) :
    squash skip depth first (embed skip first x) = x := by
  obtain ⟨r,c⟩ := x
  simp [embed, squash, Nat.min_eq_left h]

private theorem vertically_connected (es : List Edge) (lo hi col : Nat) (ordered : lo ≤ hi)
    (all : ∀ r, lo ≤ r → r < hi → through r col ∈ es) :
    Connected es (lo,col) (hi,col) := by
  induction hi with
  | zero =>
    have eq : lo = 0 := by omega
    subst lo
    exact .refl _
  | succ hi ih =>
    by_cases stop : lo = hi + 1
    · subst lo
      exact .refl _
    · exact (ih (by omega) (fun r lower upper => all r lower (by omega))).trans
        (.edge (all hi (by omega) (by omega)))

private theorem mem_vertices {first width n length : Nat} {x : Vertex} :
    x ∈ vertices first width n length ↔
      (x.1 ≤ length ∧ x.2 ≤ n) ∧ inColumns first width x.2 = true := by
  rw [vertices, List.mem_filter, mem_closedVertices]

private theorem padding_edge (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (hb : ∀ row ∈ before, Neutral first k row) (ha : ∀ row ∈ after, Neutral first k row)
    (r c : Nat) (hr : r < (placed first fits before after middle).length)
    (col : inColumns first k c)
    (pad : r < before.length ∨ before.length + middle.length ≤ r) :
    through r c ∈ edges first k (placed first fits before after middle) := by
  have within := inColumns_iff.mp col
  have neutral := placed_padding first fits before after middle hb ha r hr pad
  exact List.mem_filter.mpr ⟨has_row_edge _ hr (through_neutral first k r c _ neutral col (by omega)), col⟩

private theorem connected_squash (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (hb : ∀ row ∈ before, Neutral first k row) (ha : ∀ row ∈ after, Neutral first k row)
    {x : Vertex} (hx : x ∈ vertices first k n (placed first fits before after middle).length) :
    Connected (edges first k (placed first fits before after middle)) x
      (embed before.length first (squash before.length middle.length first x)) := by
  obtain ⟨⟨time, _⟩, col⟩ := mem_vertices.mp hx
  obtain ⟨r,c⟩ := x
  change r ≤ _ at time
  change inColumns first k c = true at col
  have recoverCol : c - first + first = c := by have := (inColumns_iff.mp col).1; omega
  by_cases low : r < before.length
  · have eq : r - before.length = 0 := by omega
    simp only [squash, embed, eq, Nat.zero_min, Nat.zero_add, recoverCol]
    apply vertically_connected _ _ _ _ (by omega)
    exact fun t _ upper => padding_edge first fits before after middle hb ha t c (by rw [placed_length]; omega)
      col (.inl upper)
  · by_cases high : before.length + middle.length < r
    · have eq : min (r - before.length) middle.length = middle.length := Nat.min_eq_right (by omega)
      simp only [squash, embed, eq, recoverCol]
      apply Connected.symm
      apply vertically_connected _ _ _ _ (by omega)
      exact fun t lower upper => padding_edge first fits before after middle hb ha t c (by omega) col
        (.inr (by omega))
    · have eq : min (r - before.length) middle.length + before.length = r := by
        rw [Nat.min_eq_left (by omega)]
        omega
      simp only [squash, embed, eq, recoverCol]
      exact .refl _

private theorem embed_in_interval (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) {x : Vertex} (hx : x ∈ closedVertices k middle.length) :
    embed before.length first x ∈ vertices first k n (placed first fits before after middle).length := by
  obtain ⟨ht, hc⟩ := mem_closedVertices.mp hx
  apply mem_vertices.mpr
  rw [placed_length]
  refine ⟨⟨?_, ?_⟩, inColumns_iff.mpr ⟨?_, ?_⟩⟩ <;> dsimp [embed] <;> omega

private theorem placed_spec (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (hb : ∀ row ∈ before, Neutral first k row) (ha : ∀ row ∈ after, Neutral first k row) :
    ∀ row ∈ placed first fits before after middle,
      Neutral first k row ∨ (first ≤ row.1.val ∧ row.1.val + 1 ≤ first + k) := by
  intro row h
  simp only [placed, List.mem_append] at h
  rcases h with (h | h) | h
  · exact .inl (hb _ h)
  · obtain ⟨small, _, rfl⟩ := List.mem_map.mp h
    have := small.1.isLt
    exact .inr ⟨by dsimp [liftRow]; omega, by dsimp [liftRow]; omega⟩
  · exact .inl (ha _ h)

private theorem projected_edge (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (hb : ∀ row ∈ before, Neutral first k row) (ha : ∀ row ∈ after, Neutral first k row)
    (e : Edge) (he : e ∈ edges first k (placed first fits before after middle)) :
    Connected (closedEdges middle) (squash before.length middle.length first e.1)
      (squash before.length middle.length first e.2) := by
  obtain ⟨member, col⟩ := List.mem_filter.mp he
  rcases (closed_edge_cases _).mp member with ⟨r, hr, hRow⟩ | ⟨c, _, rfl⟩
  · by_cases pad : r < before.length ∨ before.length + middle.length ≤ r
    · have neutral := placed_padding first fits before after middle hb ha r hr pad
      rw [neutral_edge neutral hRow col]
      have clamp : min (r - before.length) middle.length = min (r+1 - before.length) middle.length := by
        rcases pad with low | high
        · rw [show r - before.length = 0 by omega, show r+1 - before.length = 0 by omega]
        · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      simp only [squash, through, clamp]
      exact .refl _
    · have ht : r - before.length < middle.length := by omega
      have eq := placed_middle first fits before after middle (r - before.length) ht
      have heq : r - before.length + before.length = r := by omega
      simp only [heq] at eq
      rw [eq] at hRow
      have hShift : e ∈ rowEdges (r - before.length + before.length)
          (liftRow first fits middle[r-before.length]).1 middle[r-before.length].2 := by
        simpa only [heq, liftRow] using hRow
      obtain ⟨small, hs, rfl⟩ := lifted_row_project first before.length (r - before.length)
        fits middle[r-before.length] hShift col
      obtain ⟨s₁, _, s₂, _⟩ := row_edge_positions _ _ _ hs
      simp only [shiftEdge, squash_embed before.length middle.length first (x := small.1) (by omega),
        squash_embed before.length middle.length first (x := small.2) (by omega)]
      exact .edge (has_row_edge middle ht hs)
  · have maxRow : min ((placed first fits before after middle).length - before.length) middle.length =
        middle.length := Nat.min_eq_right (by rw [placed_length]; omega)
    simp only [squash, closure, maxRow, Nat.zero_sub, Nat.zero_min]
    have hc : c - first ≤ k := by
      change inColumns first k c = true at col
      have := inColumns_iff.mp col
      omega
    exact .edge (has_closure middle hc)

private theorem lifted_edge (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (e : Edge) (he : e ∈ closedEdges middle) :
    ∃ x ∈ vertices first k n (placed first fits before after middle).length,
      ∃ y ∈ vertices first k n (placed first fits before after middle).length,
        squash before.length middle.length first x = e.1 ∧ squash before.length middle.length first y = e.2 ∧
        Connected (edges first k (placed first fits before after middle)) x y := by
  rcases (closed_edge_cases _).mp he with ⟨r, hr, hRow⟩ | ⟨c, hc, rfl⟩
  · obtain ⟨hx, hy⟩ := closedEdges_endpoints he
    have height := placed_middle first fits before after middle r hr
    have shifted : shiftEdge before.length first e ∈ closedEdges (placed first fits before after middle) := by
      apply has_row_edge _ (r := r + before.length) (by rw [placed_length]; omega)
      rw [height]
      exact lifted_row_lift first before.length r fits middle[r] hRow
    have col : inColumns first k (e.1.2 + first) := by
      have bound := (mem_closedVertices.mp hx).2
      exact inColumns_iff.mpr ⟨by omega, by omega⟩
    exact ⟨embed before.length first e.1, embed_in_interval first fits before after middle hx,
      embed before.length first e.2, embed_in_interval first fits before after middle hy,
      squash_embed _ _ _ (mem_closedVertices.mp hx).1, squash_embed _ _ _ (mem_closedVertices.mp hy).1,
      .edge (List.mem_filter.mpr ⟨shifted, col⟩)⟩
  · let height := (placed first fits before after middle).length
    have col : inColumns first k (c+first) := inColumns_iff.mpr ⟨by omega, by omega⟩
    have bounds : c + first ≤ n := by omega
    have maxRow : min (height - before.length) middle.length = middle.length :=
      Nat.min_eq_right (by dsimp [height]; rw [placed_length]; omega)
    refine ⟨(height, c+first), mem_vertices.mpr ⟨⟨Nat.le_refl _, bounds⟩, col⟩,
      (0, c+first), mem_vertices.mpr ⟨⟨Nat.zero_le _, bounds⟩, col⟩, ?_, ?_, ?_⟩
    · simp [closure, squash, maxRow]
    · simp [closure, squash]
    · exact .edge (List.mem_filter.mpr ⟨has_closure _ bounds, col⟩)

/-- Vertical padding before and after the active rows leaves the number
of circles on the selected column interval unchanged. -/
theorem count_placed (first : Nat) (fits : first + k ≤ n) (before after : Rows n)
    (middle : Rows k) (hb : ∀ row ∈ before, Neutral first k row) (ha : ∀ row ∈ after, Neutral first k row) :
    graphComponentCount (vertices first k n (placed first fits before after middle).length)
      (edges first k (placed first fits before after middle)) = componentCount middle := by
  rw [← closedComponents_length]
  apply graphComponentCount_eq_of_projection _ _ _ _ ((closedVertices_nodup _ _).filter _)
    (closedVertices_nodup _ _) ?_ (fun _ => closedEdges_endpoints)
    (squash before.length middle.length first) ?_ ?_ ?_
    (projected_edge first fits before after middle hb ha)
    (lifted_edge first fits before after middle)
  · intro e he
    obtain ⟨h, p⟩ := List.mem_filter.mp he
    obtain ⟨hx, hy⟩ := closedEdges_endpoints h
    exact ⟨mem_vertices.mpr ⟨mem_closedVertices.mp hx, p⟩,
      mem_vertices.mpr ⟨mem_closedVertices.mp hy,
        closed_mem_columns (placed_spec first fits before after middle hb ha) h ▸ p⟩⟩
  · intro x hx
    have c := inColumns_iff.mp (mem_vertices.mp hx).2
    exact mem_closedVertices.mpr ⟨Nat.min_le_right _ _, by dsimp [squash]; omega⟩
  · exact fun x hx => ⟨_, embed_in_interval first fits before after middle hx,
      squash_embed _ _ _ (mem_closedVertices.mp hx).1⟩
  · intro x hx y hy eq
    exact (connected_squash first fits before after middle hb ha hx).trans
      (eq.symm ▸ (connected_squash first fits before after middle hb ha hy).symm)

end Jones.ResolutionColumnInterval
