import Proofs.ClosureRowEdges
import Proofs.SmoothingOrientation
import Init.Data.List.Nat.Count

/-!
# Smoothing switches with disjoint cap pairs

A missing cap pair gives a cut between its columns. A present
cap pair connects its columns at every height when no other
cap uses either column.
-/

namespace Jones.DisjointCapSwitch

open ClosureRowEdges ComponentGraph ResolutionComponents SmoothingOrientation

/-- Distinct generators used for cap-and-cup rows have disjoint column pairs. -/
def DisjointCaps (rows : List (SmoothRow n)) : Prop :=
  ∀ i j : Fin n, (i,true) ∈ rows → (j,true) ∈ rows → i ≠ j →
    i.val+1 < j.val ∨ j.val+1 < i.val

private theorem rowEdge (rows : List (SmoothRow n)) {r : Nat} (hr : r < rows.length)
    {e : Edge} (he : e ∈ rowEdges r rows[r].1 (toRouting rows[r]).2) :
    e ∈ closedEdges (rows.map toRouting) := by
  apply has_row_edge _ (by simpa using hr)
  simpa only [List.getElem_map,toRouting] using he

private theorem row_stays_on_side (r : Nat) (row : SmoothRow n) (i : Fin n)
    (missing : row ≠ (i,true)) (e : Edge) (he : e ∈ rowEdges r row.1 (toRouting row).2) :
    e.1.2 ≤ i.val ↔ e.2.2 ≤ i.val := by
  obtain ⟨j,cup⟩ := row
  rcases (row_mem_iff _ _ _).mp he with inside | ⟨c,_,_,_,rfl⟩
  · cases cup
    · simp only [toRouting,↓reduceIte,Bool.false_eq_true,localPair,List.mem_cons,List.not_mem_nil,
        or_false] at inside
      rcases inside with rfl | rfl <;> rfl
    · have different : j.val ≠ i.val := fun h => missing (by rw [Fin.ext h])
      simp only [toRouting,↓reduceIte,localPair,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl <;> dsimp <;> omega
  · rfl

private theorem paths_stay_on_side (rows : List (SmoothRow n)) (i : Fin n)
    (missing : (i,true) ∉ rows) {x y : Vertex}
    (path : Connected (closedEdges (rows.map toRouting)) x y) : x.2 ≤ i.val ↔ y.2 ≤ i.val := by
  induction path with
  | refl => exact Iff.rfl
  | edge he =>
    rcases (closed_edge_cases _).mp he with ⟨r,hr,hm⟩ | ⟨c,_,eq⟩
    · have valid : r < rows.length := by simpa using hr
      have noCap : rows[r] ≠ (i,true) := fun h => missing (h ▸ List.getElem_mem valid)
      simp only [List.getElem_map] at hm
      exact row_stays_on_side r _ i noCap _ hm
    · have h₁ := congrArg (fun e : Edge => e.1.2) eq
      have h₂ := congrArg (fun e : Edge => e.2.2) eq
      simp only [closure] at h₁ h₂
      omega
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- With no other cap at the gap, replacing its vertical smoothing merges
the two circles on the opposite sides of the gap. -/
theorem merge_if_no_cap (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (vert : rows[r]? = some (i,false)) (missing : (i,true) ∉ rows) :
    componentCount ((rows.set r (i,true)).map toRouting) + 1 = componentCount (rows.map toRouting) := by
  rcases componentCount_switch_classified rows vert with ⟨path,_⟩ | ⟨_,merge⟩
  · have inClosed := (connected_iff_successorEdges rows _ _).mpr path
    have same := paths_stay_on_side rows i missing inClosed
    simp only [source_column] at same
    omega
  · exact merge

private theorem through_of_vertical (r : Nat) (j : Fin n) (c : Nat) (bound : c ≤ n) :
    through r c ∈ rowEdges r j .vertical := by
  apply (row_mem_iff _ _ _).mpr
  by_cases first : c = j.val
  · exact .inl (by simp [localPair,first])
  by_cases second : c = j.val+1
  · exact .inl (by simp [localPair,second])
  · exact .inr ⟨c,bound,first,second,rfl⟩

private theorem through_of_disjoint (r : Nat) (j : Fin n) (c : Nat) (bound : c ≤ n)
    (first : c ≠ j.val) (second : c ≠ j.val+1) :
    through r c ∈ rowEdges r j .capCup :=
  (row_mem_iff _ _ _).mpr (.inr ⟨c,bound,first,second,rfl⟩)

/-- The row has a vertical edge on both columns of the given gap. -/
def PassesGap (i : Fin n) (row : SmoothRow n) : Prop :=
  row.2 = false ∨ i.val+1 < row.1.val ∨ row.1.val+1 < i.val

private theorem pair_through_row (rows : List (SmoothRow n)) (i : Fin n) {r : Nat}
    (hr : r < rows.length) (clear : PassesGap i rows[r]) :
    Connected (closedEdges (rows.map toRouting)) (r,i.val) (r,i.val+1) ↔
      Connected (closedEdges (rows.map toRouting)) (r+1,i.val) (r+1,i.val+1) := by
  have atColumn (c : Nat) (endpoint : c = i.val ∨ c = i.val+1) :
      Connected (closedEdges (rows.map toRouting)) (r,c) (r+1,c) := by
    have bound := i.isLt
    have col : c ≤ n := by omega
    apply Connected.edge
    apply rowEdge rows hr
    rcases eq : rows[r] with ⟨j,b⟩
    rw [eq] at clear
    rcases clear with vertical | far
    · have h : b = false := vertical
      subst b
      exact through_of_vertical _ _ _ col
    · cases b
      · exact through_of_vertical _ _ _ col
      · change i.val+1 < j.val ∨ j.val+1 < i.val at far
        exact through_of_disjoint r j c col (by omega) (by omega)
  have first := atColumn i.val (.inl rfl)
  have second := atColumn (i.val+1) (.inr rfl)
  exact ⟨fun h => first.symm.trans (h.trans second),fun h => first.trans (h.trans second.symm)⟩

private theorem pair_through_interval (rows : List (SmoothRow n)) (i : Fin n) (first distance : Nat)
    (bound : first+distance ≤ rows.length)
    (clear : ∀ r (hr : r < rows.length), first ≤ r → r < first+distance → PassesGap i rows[r]) :
    Connected (closedEdges (rows.map toRouting)) (first,i.val) (first,i.val+1) ↔
      Connected (closedEdges (rows.map toRouting)) (first+distance,i.val) (first+distance,i.val+1) := by
  induction distance with
  | zero => rfl
  | succ distance ih =>
    exact (ih (by omega) (fun r hr start stop => clear r hr start (by omega))).trans
      (pair_through_row rows i (r := first+distance) (by omega)
        (clear (first+distance) (by omega) (by omega) (by omega)))

private theorem paired_of_cap (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (cap : rows[r]? = some (i,true)) :
    Connected (closedEdges (rows.map toRouting)) (r,i.val) (r,i.val+1) ∧
      Connected (closedEdges (rows.map toRouting)) (r+1,i.val) (r+1,i.val+1) := by
  obtain ⟨hr,hasRow⟩ := List.getElem?_eq_some_iff.mp cap
  constructor
  · apply Connected.edge
    apply rowEdge rows hr
    rw [hasRow]
    exact (row_mem_iff _ _ _).mpr (.inl List.mem_cons_self)
  · apply Connected.edge
    apply rowEdge rows hr
    rw [hasRow]
    exact (row_mem_iff _ _ _).mpr (.inl (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem pair_at_every_height (rows : List (SmoothRow n)) (i : Fin n)
    (apart : ∀ j : Fin n, (j,true) ∈ rows → j ≠ i → i.val+1 < j.val ∨ j.val+1 < i.val)
    (present : (i,true) ∈ rows) (r : Nat) (bound : r ≤ rows.length) :
    Connected (closedEdges (rows.map toRouting)) (r,i.val) (r,i.val+1) := by
  let es := closedEdges (rows.map toRouting)
  let paired (k : Nat) := Connected es (k,i.val) (k,i.val+1)
  have pairAtCap (k : Nat) (hk : k < rows.length) (atCap : rows[k] = (i,true)) :
      paired k ∧ paired (k+1) :=
    paired_of_cap rows (List.getElem?_eq_some_iff.mpr ⟨hk,atCap⟩)
  have step (k : Nat) (hk : k < rows.length) : paired (k+1) ↔ paired k := by
    by_cases cap : rows[k] = (i,true)
    · exact ⟨fun _ => (pairAtCap k hk cap).1,fun _ => (pairAtCap k hk cap).2⟩
    apply (pair_through_row rows i hk ?_).symm
    rcases eq : rows[k] with ⟨j,b⟩
    cases b
    · exact .inl rfl
    · have diff : j ≠ i := fun h => cap (by simpa [h] using eq)
      have member : (j,true) ∈ rows := eq ▸ List.getElem_mem hk
      exact .inr (apart j member diff)
  have toFirst (k : Nat) (hk : k ≤ rows.length) : paired k ↔ paired 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (step k (by omega)).trans (ih (by omega))
  obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp present
  exact (toFirst r bound).mpr ((toFirst k (by omega)).mp (pairAtCap k hk h).1)

/-- A vertical smoothing with both strands on a common circle at its top
splits that circle when changed to a cap and cup. -/
theorem split_if_paired_at_height (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (vert : rows[r]? = some (i,false))
    (atHeight : Connected (closedEdges (rows.map toRouting)) (r,i.val) (r,i.val+1)) :
    componentCount (rows.map toRouting) + 1 = componentCount ((rows.set r (i,true)).map toRouting) := by
  obtain ⟨hr,hasRow⟩ := List.getElem?_eq_some_iff.mp vert
  have toSource (c : Nat) (hc : c ≤ n) :
      Connected (closedEdges (rows.map toRouting)) (r,c) (source r c) := by
    unfold source
    split
    · exact .refl _
    · apply Connected.edge
      apply rowEdge rows hr
      rw [hasRow]
      exact through_of_vertical r i c hc
  have hi := i.isLt
  have path := (toSource i.val (by omega)).symm.trans (atHeight.trans (toSource (i.val+1) (by omega)))
  have oriented := (connected_iff_successorEdges rows _ _).mp path
  rcases componentCount_switch_classified rows vert with ⟨_,split⟩ | ⟨notConn,_⟩
  · exact split
  · exact (notConn oriented).elim

/-- At a vertical row of a cap pair used elsewhere, the switch splits a
circle when the remaining cap pairs use disjoint columns. -/
theorem split_if_cap (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (vert : rows[r]? = some (i,false)) (disjoint : DisjointCaps rows)
    (present : (i,true) ∈ rows) :
    componentCount (rows.map toRouting) + 1 = componentCount ((rows.set r (i,true)).map toRouting) := by
  have bound := (List.getElem?_eq_some_iff.mp vert).1
  exact split_if_paired_at_height rows vert
    (pair_at_every_height rows i (fun j hj diff => disjoint i j present hj diff.symm) present r (by omega))

/-- Removing a repeated cap loses a circle if the two occurrences are
separated only by rows that leave both columns vertical. -/
theorem merge_if_cap_across_interval (rows : List (SmoothRow n)) {r j : Nat} {i : Fin n}
    (atCap : rows[r]? = some (i,true)) (witness : rows[j]? = some (i,true)) (different : r ≠ j)
    (clear : ∀ k (hk : k < rows.length), (r < k ∧ k < j ∨ j < k ∧ k < r) → PassesGap i rows[k]) :
    componentCount ((rows.set r (i,false)).map toRouting) + 1 = componentCount (rows.map toRouting) := by
  obtain ⟨hr,old⟩ := List.getElem?_eq_some_iff.mp atCap
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp witness
  let after := rows.set r (i,false)
  have len : after.length = rows.length := List.length_set
  have vert : after[r]? = some (i,false) := List.getElem?_set_self hr
  have cap : after[j]? = some (i,true) := by
    simpa [after,List.getElem?_set,different,Ne.symm different] using witness
  have pair := paired_of_cap after cap
  have clearAfter (k : Nat) (hk : k < after.length) (h : r < k ∧ k < j ∨ j < k ∧ k < r) :
      PassesGap i after[k] := by
    have ne : r ≠ k := by omega
    simpa only [after,List.getElem_set_ne ne] using clear k (by omega) h
  have atHeight : Connected (closedEdges (after.map toRouting)) (r,i.val) (r,i.val+1) := by
    by_cases earlier : j < r
    · have endRow : j+1+(r-(j+1)) = r := by omega
      have propagate := pair_through_interval after i (j+1) (r-(j+1)) (by omega) (by
        intro k hk start stop
        exact clearAfter k hk (.inr ⟨by omega,by omega⟩))
      rw [endRow] at propagate
      exact propagate.mp pair.2
    · have endRow : r+(j-r) = j := by omega
      have propagate := pair_through_interval after i r (j-r) (by omega) (by
        intro k hk start stop
        by_cases same : k = r
        · subst k
          have atRow := (List.getElem?_eq_some_iff.mp vert).2
          exact .inl (congrArg Prod.snd atRow)
        · exact clearAfter k hk (.inl ⟨by omega,by omega⟩))
      rw [endRow] at propagate
      exact propagate.mpr pair.1
  have restore : after.set r (i,true) = rows := by simp [after,← old]
  simpa only [restore] using split_if_paired_at_height after vert atHeight

/-- An immediate repeat of a cap at the same gap produces a circle, even
when other caps overlap its columns. -/
theorem merge_if_neighbor_cap (rows : List (SmoothRow n)) {r j : Nat} {i : Fin n}
    (atCap : rows[r]? = some (i,true)) (neighbor : rows[j]? = some (i,true))
    (adjacent : j+1 = r ∨ r+1 = j) :
    componentCount ((rows.set r (i,false)).map toRouting) + 1 = componentCount (rows.map toRouting) :=
  merge_if_cap_across_interval rows atCap neighbor (by omega) (by intro k hk between; omega)

/-- Removing a repeated cap loses a circle when no other cap gap
shares either of its columns. -/
theorem merge_if_repeated_isolated_cap (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (atCap : rows[r]? = some (i,true))
    (apart : ∀ j : Fin n, (j,true) ∈ rows → j ≠ i → i.val+1 < j.val ∨ j.val+1 < i.val)
    (repeated : 2 ≤ rows.count (i,true)) :
    componentCount ((rows.set r (i,false)).map toRouting) + 1 = componentCount (rows.map toRouting) := by
  obtain ⟨hr,old⟩ := List.getElem?_eq_some_iff.mp atCap
  let after := rows.set r (i,false)
  have present : (i,true) ∈ after := by
    have count := List.count_set (a := (i,false)) (b := (i,true)) hr
    rw [old] at count
    simp at count
    exact List.count_pos_iff.mp (by change 0 < (rows.set r (i,false)).count (i,true); omega)
  have subset (j : Fin n) (h : (j,true) ∈ after) : (j,true) ∈ rows := by
    rcases List.mem_or_eq_of_mem_set h with already | impossible
    · exact already
    · cases impossible
  have vert : after[r]? = some (i,false) := List.getElem?_set_self hr
  have length : r ≤ after.length := by simpa [after] using Nat.le_of_lt hr
  have atHeight := pair_at_every_height after i (fun j hj diff => apart j (subset j hj) diff) present r length
  have split := split_if_paired_at_height after vert atHeight
  have restore : after.set r (i,true) = rows := by simp [after,← old]
  simpa only [restore] using split

/-- Removing one of at least two uses of a cap pair loses a circle when
all distinct cap gaps have disjoint column pairs. -/
theorem merge_if_repeated_cap (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (atCap : rows[r]? = some (i,true)) (disjoint : DisjointCaps rows)
    (repeated : 2 ≤ rows.count (i,true)) :
    componentCount ((rows.set r (i,false)).map toRouting) + 1 = componentCount (rows.map toRouting) :=
  merge_if_repeated_isolated_cap rows atCap
    (fun j hj diff => disjoint i j (List.mem_of_getElem? atCap) hj diff.symm) repeated

end Jones.DisjointCapSwitch
