import Proofs.ResolutionComponents

/-!
# Local edges of a resolution row

The active pair, unaffected vertical edges, and closing arcs are
exposed separately for comparisons of smoothing graphs.
-/

namespace Jones.ClosureRowEdges

open ResolutionComponents

abbrev Rows (n : Nat) := List (Fin n × Routing)

/-- A vertical edge in one column of a row. -/
def through (r c : Nat) : Edge := ((r, c), (r + 1, c))

/-- The bottom-to-top closure edge in one column. -/
def closure (m c : Nat) : Edge := ((m, c), (0, c))

/-- The two edges contributed by the active generator columns. -/
def localPair (r i : Nat) : Routing → List Edge
  | .crossed => [((r, i), (r+1, i+1)), ((r, i+1), (r+1, i))]
  | .vertical => [through r i, through r (i+1)]
  | .capCup => [((r, i), (r, i+1)), ((r+1, i), (r+1, i+1))]

/-- Row edges are either part of the active pair or vertical elsewhere. -/
theorem row_mem_iff {e : Edge} (r : Nat) (i : Fin n) (routing : Routing) :
    e ∈ rowEdges r i routing ↔ e ∈ localPair r i.val routing ∨
      ∃ c, c ≤ n ∧ c ≠ i.val ∧ c ≠ i.val + 1 ∧ through r c = e := by
  change e ∈ localPair r i.val routing ++ _ ↔ _
  rw [List.mem_append]
  refine or_congr Iff.rfl ?_
  simp only [through, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
    bne_iff_ne, Nat.lt_succ_iff]
  constructor
  · rintro ⟨c, ⟨h, p, q⟩, eq⟩
    exact ⟨c, h, p, q, eq⟩
  · rintro ⟨c, h, p, q, eq⟩
    exact ⟨c, ⟨h, p, q⟩, eq⟩

theorem row_edge_positions {e : Edge} (r : Nat) (i : Fin n) (routing : Routing)
    (member : e ∈ rowEdges r i routing) :
    (e.1.1 = r ∨ e.1.1 = r+1) ∧ e.1.2 ≤ n ∧
      (e.2.1 = r ∨ e.2.1 = r+1) ∧ e.2.2 ≤ n := by
  have hi := i.isLt
  rcases (row_mem_iff r i routing).mp member with pair | ⟨c, hc, _, _, rfl⟩
  · cases routing <;> simp only [localPair, List.mem_cons, List.not_mem_nil, or_false] at pair <;>
      rcases pair with rfl | rfl <;> simp [through] <;> omega
  · exact ⟨.inl rfl, hc, .inr rfl, hc⟩

/-- A closure edge is an edge of a smoothing row or a bottom-to-top arc. -/
theorem closed_edge_cases (rows : Rows n) {e : Edge} :
    e ∈ closedEdges rows ↔
      (∃ r, ∃ hr : r < rows.length, e ∈ rowEdges r rows[r].1 rows[r].2) ∨
        ∃ c, c ≤ n ∧ closure rows.length c = e := by
  unfold closedEdges
  rw [List.mem_append]
  refine or_congr ?_ ?_
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨⟨⟨i, routing⟩, r⟩, member, he⟩
      obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp member
      have bound : k < rows.length := by simpa using hk
      simp only [List.getElem_zipIdx, Nat.zero_add] at eq
      have rowEq : rows[k] = (i, routing) := congrArg Prod.fst eq
      have indexEq : k = r := congrArg Prod.snd eq
      subst r
      exact ⟨k, bound, by simpa only [rowEq] using he⟩
    · rintro ⟨r, hr, he⟩
      refine ⟨(rows[r], r), List.mem_iff_getElem.mpr ⟨r, by simpa using hr, ?_⟩, he⟩
      simp
  · simp only [closure, List.mem_map, List.mem_range, Nat.lt_succ_iff]

theorem has_row_edge (rows : Rows n) {r : Nat} (hr : r < rows.length)
    {e : Edge} (he : e ∈ rowEdges r rows[r].1 rows[r].2) : e ∈ closedEdges rows :=
  (closed_edge_cases rows).mpr (.inl ⟨r, hr, he⟩)

theorem has_closure (rows : Rows n) {c : Nat} (hc : c ≤ n) :
    closure rows.length c ∈ closedEdges rows :=
  (closed_edge_cases rows).mpr (.inr ⟨c, hc, rfl⟩)

end Jones.ClosureRowEdges
