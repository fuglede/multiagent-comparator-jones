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

private theorem pair_at_every_height (rows : List (SmoothRow n)) (i : Fin n)
    (disjoint : DisjointCaps rows) (present : (i,true) ∈ rows) (r : Nat) (bound : r ≤ rows.length) :
    Connected (closedEdges (rows.map toRouting)) (r,i.val) (r,i.val+1) := by
  let es := closedEdges (rows.map toRouting)
  let paired (k : Nat) := Connected es (k,i.val) (k,i.val+1)
  have pairAtCap (k : Nat) (hk : k < rows.length) (atCap : rows[k] = (i,true)) :
      paired k ∧ paired (k+1) := by
    constructor
    · apply Connected.edge
      apply rowEdge rows hk
      rw [atCap]
      exact (row_mem_iff _ _ _).mpr (.inl List.mem_cons_self)
    · apply Connected.edge
      apply rowEdge rows hk
      rw [atCap]
      exact (row_mem_iff _ _ _).mpr (.inl (List.mem_cons_of_mem _ List.mem_cons_self))
  have step (k : Nat) (hk : k < rows.length) : paired (k+1) ↔ paired k := by
    by_cases cap : rows[k] = (i,true)
    · exact ⟨fun _ => (pairAtCap k hk cap).1,fun _ => (pairAtCap k hk cap).2⟩
    have vert (c : Nat) (endPoint : c = i.val ∨ c = i.val+1) :
        Connected es (k,c) (k+1,c) := by
      have size := i.isLt
      have col : c ≤ n := by omega
      apply Connected.edge
      apply rowEdge rows hk
      rcases eq : rows[k] with ⟨j,b⟩
      cases b
      · exact through_of_vertical k j c col
      · have diff : j ≠ i := fun h => cap (by simpa [h] using eq)
        have member : (j,true) ∈ rows := eq ▸ List.getElem_mem hk
        have far := disjoint i j present member diff.symm
        exact through_of_disjoint k j c col (by omega) (by omega)
    have x := vert i.val (.inl rfl)
    have y := vert (i.val+1) (.inr rfl)
    exact ⟨fun p => x.trans (p.trans y.symm), fun p => x.symm.trans (p.trans y)⟩
  have toFirst (k : Nat) (hk : k ≤ rows.length) : paired k ↔ paired 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (step k (by omega)).trans (ih (by omega))
  obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp present
  exact (toFirst r bound).mpr ((toFirst k (by omega)).mp (pairAtCap k hk h).1)

/-- At a vertical row of a cap pair used elsewhere, the switch splits a
circle when the remaining cap pairs use disjoint columns. -/
theorem split_if_cap (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (vert : rows[r]? = some (i,false)) (disjoint : DisjointCaps rows)
    (present : (i,true) ∈ rows) :
    componentCount (rows.map toRouting) + 1 = componentCount ((rows.set r (i,true)).map toRouting) := by
  obtain ⟨hr,hasRow⟩ := List.getElem?_eq_some_iff.mp vert
  have atHeight := pair_at_every_height rows i disjoint present r (by omega)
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

/-- Removing one of at least two uses of a cap pair loses a circle. -/
theorem merge_if_repeated_cap (rows : List (SmoothRow n)) {r : Nat} {i : Fin n}
    (atCap : rows[r]? = some (i,true)) (disjoint : DisjointCaps rows)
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
  have remains : DisjointCaps after :=
    fun j k hj hk diff => disjoint j k (subset j hj) (subset k hk) diff
  have vert : after[r]? = some (i,false) := List.getElem?_set_self hr
  have split := split_if_cap after vert remains present
  have restore : after.set r (i,true) = rows := by simp [after,← old]
  simpa only [restore] using split

end Jones.DisjointCapSwitch
