import Proofs.JonesCyclicInvariance
import Proofs.BraidReversal

/-! Reversing the row order preserves the normalized Jones state sum. -/

namespace Jones.BraidOrderSymmetry

open ComponentGraph ResolutionComponents
open StabilizationSmoothing (Rows)

private def reverseVertex (height : Nat) (v : Vertex) : Vertex := (height-v.1, v.2)

private theorem reverseVertex_valid {n height : Nat} {v : Vertex}
    (member : v ∈ closedVertices n height) : reverseVertex height v ∈ closedVertices n height := by
  obtain ⟨_, col⟩ := mem_closedVertices.mp member
  exact mem_closedVertices.mpr ⟨Nat.sub_le .., col⟩

private theorem reverseVertex_twice {n height : Nat} {v : Vertex}
    (member : v ∈ closedVertices n height) : reverseVertex height (reverseVertex height v) = v := by
  have row := (mem_closedVertices.mp member).1
  obtain ⟨r,c⟩ := v
  change r ≤ height at row
  have same : height-(height-r) = r := by omega
  simp [reverseVertex, same]

private theorem reverse_rowEdge {n height r : Nat} (within : r < height)
    (i : Fin n) (route : Routing) (e : Edge) (member : e ∈ rowEdges r i route) :
    Connected (rowEdges (height-(r+1)) i route) (reverseVertex height e.1) (reverseVertex height e.2) := by
  have high : height-r = (height-(r+1))+1 := by omega
  rcases List.mem_append.mp member with pair | other
  · cases route <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at pair <;>
      rcases pair with rfl | rfl <;> simp only [reverseVertex, high] <;>
      first
      | (apply Connected.edge; simp [rowEdges]; done)
      | (apply Connected.symm; apply Connected.edge; simp [rowEdges]; done)
  · obtain ⟨c, listed, rfl⟩ := List.mem_map.mp other
    apply Connected.symm
    apply Connected.edge
    change ((height-(r+1),c), (height-r,c)) ∈ rowEdges (height-(r+1)) i route
    rw [high]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨c,listed,rfl⟩)

private theorem reverse_closedEdge (rows : Rows n) (e : Edge) (member : e ∈ closedEdges rows) :
    Connected (closedEdges rows.reverse) (reverseVertex rows.length e.1) (reverseVertex rows.length e.2) := by
  rcases List.mem_append.mp member with body | closure
  · obtain ⟨⟨⟨i,route⟩,r⟩, listed, rowEdge⟩ := List.mem_flatMap.mp body
    obtain ⟨within, entry⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp listed)
    have reversed : ((i,route),rows.length-(r+1)) ∈ rows.reverse.zipIdx := by
      apply List.mk_mem_zipIdx_iff_getElem?.mpr
      have inside : rows.length-(r+1) < rows.reverse.length := by simpa only [List.length_reverse] using
        (show rows.length-(r+1) < rows.length by omega)
      refine List.getElem?_eq_some_iff.mpr ⟨inside,?_⟩
      rw [List.getElem_reverse]
      simpa only [show rows.length-1-(rows.length-(r+1)) = r by omega] using entry
    have path := reverse_rowEdge within i route e rowEdge
    exact path.map id _ _ (fun edge h => .edge
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,reversed,h⟩)))
  · obtain ⟨col, listed, rfl⟩ := List.mem_map.mp closure
    apply Connected.symm
    apply Connected.edge
    exact List.mem_append_right _ (List.mem_map.mpr ⟨col,listed,by simp [reverseVertex]⟩)

/-- Flipping the resolution from top to bottom preserves its number of circles. -/
theorem componentCount_reverse (rows : Rows n) : componentCount rows.reverse = componentCount rows := by
  symm
  rw [← closedComponents_length, ← closedComponents_length]
  apply graphComponentCount_eq_of_projection _ _
    (closedEdges rows) (closedEdges rows.reverse)
    (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    (fun _ => closedEdges_endpoints) (fun _ => closedEdges_endpoints)
    (reverseVertex rows.length) ?_ ?_ ?_ (reverse_closedEdge rows) ?_
  · intro v member
    simpa only [List.length_reverse] using reverseVertex_valid member
  · intro v member
    rw [List.length_reverse] at member
    exact ⟨reverseVertex rows.length v, reverseVertex_valid member, reverseVertex_twice member⟩
  · intro x hx y hy same
    have reflected := congrArg (reverseVertex rows.length) same
    rw [reverseVertex_twice hx, reverseVertex_twice hy] at reflected
    subst y
    exact .refl _
  · intro e member
    have ⟨hx,hy⟩ := closedEdges_endpoints member
    rw [List.length_reverse] at hx hy
    refine ⟨reverseVertex rows.length e.1, reverseVertex_valid hx,
      reverseVertex rows.length e.2, reverseVertex_valid hy,
      reverseVertex_twice hx, reverseVertex_twice hy,?_⟩
    simpa only [List.length_reverse, List.reverse_reverse] using reverse_closedEdge rows.reverse e member

/-- Reversal preserves the one-component closure condition. -/
theorem isKnot_reverseWord_iff (b : Braid) : IsKnot (reverseWord b) ↔ IsKnot b := by
  obtain ⟨n,w⟩ := b
  simp only [IsKnot, reverseWord, List.map_reverse, componentCount_reverse]

private theorem interleaved_choices_perm (xs : List α) (first second : α → β) :
    (xs.flatMap fun x => [first x, second x]).Perm (xs.map first ++ xs.map second) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append]
    exact (ih.cons (second x)).cons (first x) |>.trans
      ((List.perm_middle (a := second x) (l₁ := xs.map first) (l₂ := xs.map second)).symm.cons (first x))

private def reverseState (s : Rows n × Int) : Rows n × Int := (s.1.reverse,s.2)

private theorem bracketStates_reverse (w : BraidWord n) :
    (bracketStates w.reverse).Perm ((bracketStates w).map reverseState) := by
  induction w with
  | nil => exact .rfl
  | cons c w ih =>
    rw [List.reverse_cons, bracketStates_append]
    simp only [bracketStates, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.cons_append,
      List.map_flatMap, List.map_cons, List.map_nil, Int.zero_add]
    let first (s : Rows n × Int) := (s.1 ++ [(c.index, Routing.vertical)], s.2 + c.sign.exponent)
    let second (s : Rows n × Int) := (s.1 ++ [(c.index, Routing.capCup)], s.2 - c.sign.exponent)
    have left := (ih.map first).append (ih.map second)
    simp only [List.map_map, Function.comp_def] at left
    have right := (interleaved_choices_perm (bracketStates w)
      (fun s => first (reverseState s)) (fun s => second (reverseState s))).symm
    simpa only [first, second, reverseState, List.reverse_cons, List.append_nil,
      Int.sub_eq_add_neg, Int.zero_add] using left.trans right

private theorem sum_eq_of_perm {left right : List Int} (p : left.Perm right) :
    left.sum = right.sum := by
  induction p <;> simp_all [List.sum_cons] <;> omega

/-- Crossing-order reversal preserves every normalized Jones coefficient. -/
theorem jonesCoefficient_reverseWord (b : Braid) :
    jonesCoefficient (reverseWord b) = jonesCoefficient b := by
  obtain ⟨n,w⟩ := b
  funext e
  simp only [jonesCoefficient, reverseWord, List.map_reverse, List.sum_reverse]
  congr 1
  let weight (s : Rows n × Int) :=
    loopPowerCoefficient (componentCount s.1 - 1) (e + 3 * (w.map fun c => c.sign.exponent).sum - s.2)
  have same := sum_eq_of_perm ((bracketStates_reverse w).map weight)
  simpa only [List.map_map, Function.comp_def, reverseState, weight, componentCount_reverse] using same

end Jones.BraidOrderSymmetry
