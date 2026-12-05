import Proofs.ReidemeisterThreeLocalColors

/-! Lift the local color test over any surrounding strands and suffix. -/

namespace Jones.ReidemeisterThreeSmoothing

open SmoothingBlockReduction ComponentGraph ResolutionComponents
open CutPermutation (Coloring)

variable {n : Nat} (i j : Fin n) (adjacent : i.val+1 = j.val)

/-- Place a local vertex in the three active columns. -/
def placeVertex (p : Vertex) : Vertex := (p.1,i.val+p.2)

include adjacent in
private theorem place_mem (m : Nat) (p : Vertex) (hp : p ∈ closedVertices 2 3) :
    placeVertex i p ∈ closedVertices n (3+m) := by
  obtain ⟨row,col⟩ := mem_closedVertices.mp hp
  have jBound := j.isLt
  exact mem_closedVertices.mpr ⟨by change p.1 ≤ 3+m; omega,by change i.val+p.2 ≤ n; omega⟩

include adjacent in
/-- The selected vertex projects to the independent circle marker in
every width and for every suffix. -/
theorem wide_circle_projects (side : Side) :
    (reduction i j adjacent side .outer).extended (placeVertex i (circleVertex side)) = (0,n+1) := by
  have row : (placeVertex i (circleVertex side)).1 ≤ (rows i j side .outer).length := by
    simp [placeVertex, circleVertex]
  rw [Reduction.extended, ite_eq_left row]
  exact (embed i j adjacent (smallRows side .outer)).reduction_project_marker (localReduction side .outer)
    (circleVertex_mem side) (circle_projects side)

include adjacent in
private theorem local_colored (side : Side) (s : Sector) (tail : Rows n) {u : Vertex → Bool}
    (consistent : Coloring (closedEdges (rows i j side s ++ tail)) u) :
    Coloring (openEdges 0 (smallRows side s)) (u ∘ placeVertex i) := by
  intro x y path
  exact consistent (prefix_connected (rows i j side s) tail ((embed i j adjacent (smallRows side s)).connected_embedded path))

include adjacent in
private theorem col_unoccupied (side : Side) (s : Sector) (tail : Rows n) {u : Vertex → Bool}
    (consistent : Coloring (closedEdges (rows i j side s ++ tail)) u) (r c : Nat) (hr : r ≤ 3) (hc : c ≤ n)
    (outside : ¬∃ k ≤ 2, i.val+k = c) : u (0,c) = u (r,c) := by
  apply consistent (prefix_connected (rows i j side s) tail ?_)
  exact (embed i j adjacent (smallRows side s)).connected_unoccupied r c hr hc (fun k hk eq => outside ⟨k,hk,eq⟩)

include adjacent in
/-- A saddle's diagonal test is agreement on the common top and suffix
vertices, together with the incident-label condition at the extra circle. -/
theorem color_agreement (side : Side) (a : Arrow) (tail : Rows n) {u v : Vertex → Bool}
    (cu : Coloring (closedEdges (rows i j side a.source ++ tail)) u)
    (cv : Coloring (closedEdges (rows i j side a.target ++ tail)) v) :
    (∀ x ∈ closedVertices n (3+tail.length), u x = v x) ↔
    (∀ x ∈ closedVertices n (3+tail.length), x.1 = 0 ∨ 3 ≤ x.1 → u x = v x) ∧
      (∀ p ∈ (a.tie side).toList, circleSideColor side a (u ∘ placeVertex i) (v ∘ placeVertex i) =
        u (placeVertex i (liftBoundary p))) := by
  have localTest := localColor_agreement side a (local_colored i j adjacent side a.source tail cu)
    (local_colored i j adjacent side a.target tail cv)
  constructor
  · intro equality
    have localEq : ∀ x ∈ closedVertices 2 3, (u ∘ placeVertex i) x = (v ∘ placeVertex i) x :=
      fun x hx => equality _ (place_mem i j adjacent tail.length x hx)
    exact ⟨fun x hx _ => equality x hx,(localTest.mp localEq).2⟩
  · rintro ⟨boundary,extra⟩ x hx
    by_cases beyond : x.1 = 0 ∨ 3 ≤ x.1
    · exact boundary x hx beyond
    · have row : x.1 ≤ 3 := by omega
      have col := (mem_closedVertices.mp hx).2
      by_cases active : ∃ k ≤ 2, i.val+k = x.2
      · obtain ⟨k,hk,eq⟩ := active
        have localBoundary (p : Vertex) (hp : p ∈ closedVertices 2 1) :
            (u ∘ placeVertex i) (liftBoundary p) = (v ∘ placeVertex i) (liftBoundary p) := by
          have liftGrid : liftBoundary p ∈ closedVertices 2 3 := by
            have bound := (mem_closedVertices.mp hp).2
            apply mem_closedVertices.mpr
            refine ⟨?_,bound⟩
            change (if p.1 = 0 then 0 else 3) ≤ 3
            split <;> decide
          apply boundary _ (place_mem i j adjacent tail.length _ liftGrid)
          change (if p.1 = 0 then 0 else 3) = 0 ∨ 3 ≤ (if p.1 = 0 then 0 else 3)
          split <;> decide
        have e := (localTest.mpr ⟨localBoundary,extra⟩) (x.1,k) (mem_closedVertices.mpr ⟨row,hk⟩)
        have read : placeVertex i (x.1,k) = x := Prod.ext rfl eq
        simpa only [Function.comp_apply, read] using e
      · have uPath := col_unoccupied i j adjacent side a.source tail cu x.1 x.2 row col active
        have vPath := col_unoccupied i j adjacent side a.target tail cv x.1 x.2 row col active
        have rootGrid : (0,x.2) ∈ closedVertices n (3+tail.length) := mem_closedVertices.mpr ⟨Nat.zero_le _,col⟩
        exact uPath.symm.trans ((boundary _ rootGrid (.inl rfl)).trans vPath)

end Jones.ReidemeisterThreeSmoothing
