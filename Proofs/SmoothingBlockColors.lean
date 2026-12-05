import Proofs.SmoothingBlockReduction
import Proofs.ResolutionLabelDegree

/-! Project colors and circle weights through open blocks that reduce to
 the same boundary diagram with no interior circles. -/

namespace Jones.SmoothingBlockReduction.Reduction

open ComponentGraph ResolutionComponents
open CutPermutation (Coloring)
open Khovanov.ResolutionLabelDegree (totalWeight totalWeight_projection componentsOf)

variable {n : Nat} {left right : Rows n} {diagram : List Edge}

private def boundaryLift (rows : Rows n) (v : Vertex) : Vertex :=
  (if v.1 = 0 then 0 else v.1 + rows.length - 1,v.2)

private theorem boundaryLift_mem (rows tail : Rows n) {v : Vertex} (hv : v ∈ closedVertices n (1+tail.length)) :
    boundaryLift rows v ∈ closedVertices n (rows.length+tail.length) := by
  obtain ⟨hr,hc⟩ := mem_closedVertices.mp hv
  refine mem_closedVertices.mpr ⟨?_,hc⟩
  change (if v.1 = 0 then 0 else v.1 + rows.length - 1) ≤ _
  split <;> omega

private theorem extended_boundaryLift (red : Reduction left diagram 0) {v : Vertex}
    (hc : v.2 ≤ n) : red.extended (boundaryLift left v) = v := by
  cases v with
  | mk r c =>
    by_cases zero : r = 0
    · subst r
      exact red.extended_top c hc
    · change red.extended (if r = 0 then 0 else r + left.length - 1,c) = (r,c)
      rw [ite_eq_right zero, red.extended_late _ _ (by omega) hc]
      exact Prod.ext (by omega) rfl

private theorem extended_mem_zero (red : Reduction left diagram 0) (tail : Rows n) {x : Vertex}
    (hx : x ∈ closedVertices n (left.length + tail.length)) :
    red.extended x ∈ closedVertices n (1+tail.length) := by
  simpa [circleVertices] using red.extended_vertices tail x hx

private def boundaryColor (left : Rows n) (u : Vertex → Bool) (x : Vertex) : Bool := u (boundaryLift left x)

private theorem boundaryColor_colored (red : Reduction left diagram 0) (tail : Rows n) {u : Vertex → Bool}
    (color : Coloring (closedEdges (left ++ tail)) u) : Coloring (diagram ++ contextEdges tail) (boundaryColor left u) := by
  intro x y path
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @edge x y he =>
    have hx : x ∈ closedVertices n (1+tail.length) := by
      simpa [circleVertices] using (red.extended_valid tail _ he).1
    have hy : y ∈ closedVertices n (1+tail.length) := by
      simpa [circleVertices] using (red.extended_valid tail _ he).2
    apply color ((red.extended_connected_iff tail (boundaryLift_mem left tail hx) (boundaryLift_mem left tail hy)).mpr ?_)
    rw [extended_boundaryLift red (mem_closedVertices.mp hx).2, extended_boundaryLift red (mem_closedVertices.mp hy).2]
    exact .edge he

private theorem boundaryColor_project (red : Reduction left diagram 0) (tail : Rows n) {u : Vertex → Bool}
    (color : Coloring (closedEdges (left ++ tail)) u) {x : Vertex} (hx : x ∈ closedVertices n (left.length+tail.length)) :
    u x = boundaryColor left u (red.extended x) := by
  have grid := extended_mem_zero red tail hx
  apply color ((red.extended_connected_iff tail hx (boundaryLift_mem left tail grid)).mpr ?_)
  rw [extended_boundaryLift red (mem_closedVertices.mp grid).2]
  exact .refl _

/-- Read the color in the source closure at the corresponding component
of a second closure with the same reduced prefix diagram. -/
def copyColor (left : Rows n) (red : Reduction right diagram 0) (u : Vertex → Bool) (v : Vertex) : Bool :=
  boundaryColor left u (red.extended v)

theorem copyColor_colored (a : Reduction left diagram 0) (b : Reduction right diagram 0) (tail : Rows n)
    {u : Vertex → Bool} (color : Coloring (closedEdges (left ++ tail)) u) :
    Coloring (closedEdges (right ++ tail)) (copyColor left b u) := by
  intro x y path
  apply boundaryColor_colored a tail color
  apply path.map b.extended _ _
  intro e he
  have ⟨hx,hy⟩ := closedEdges_endpoints he
  exact (b.extended_connected_iff tail (by simpa only [List.length_append] using hx)
    (by simpa only [List.length_append] using hy)).mp (.edge he)

theorem copyColor_top (b : Reduction right diagram 0) (u : Vertex → Bool) (j : Nat) (hj : j ≤ n) :
    copyColor left b u (0,j) = u (0,j) := by
  rw [copyColor, b.extended_top j hj]
  rfl

theorem copyColor_tail (b : Reduction right diagram 0) (u : Vertex → Bool) (r j : Nat) (hj : j ≤ n) :
    copyColor left b u (right.length+r,j) = u (left.length+r,j) := by
  rw [copyColor, b.extended_late _ _ (by omega) hj]
  have height : right.length + r - right.length + 1 = r + 1 := by omega
  rw [height]
  simp [boundaryColor, boundaryLift, Nat.add_comm]

theorem copyColor_roundtrip (a : Reduction left diagram 0) (b : Reduction right diagram 0) (tail : Rows n)
    {u v : Vertex → Bool} (constant : Coloring (closedEdges (left ++ tail)) u)
    (agree : ∀ x ∈ closedVertices n (right.length+tail.length), v x = copyColor left b u x)
    {x : Vertex} (hx : x ∈ closedVertices n (left.length+tail.length)) : copyColor right a v x = u x := by
  have grid := extended_mem_zero a tail hx
  change v (boundaryLift right (a.extended x)) = u x
  rw [agree _ (boundaryLift_mem right tail grid), copyColor, extended_boundaryLift b (mem_closedVertices.mp grid).2]
  exact (boundaryColor_project a tail constant hx).symm

theorem copyColor_relation (a : Reduction left diagram 0) (b : Reduction right diagram 0) (tail : Rows n)
    {u v u' v' : Vertex → Bool} (uColor : Coloring (closedEdges (left ++ tail)) u)
    (vColor : Coloring (closedEdges (left ++ tail)) v)
    (agreeU : ∀ x ∈ closedVertices n (right.length+tail.length), u' x = copyColor left b u x)
    (agreeV : ∀ x ∈ closedVertices n (right.length+tail.length), v' x = copyColor left b v x)
    (rel : Bool → Bool → Prop) :
    (∀ x ∈ closedVertices n (left.length+tail.length), rel (u x) (v x)) ↔
      (∀ x ∈ closedVertices n (right.length+tail.length), rel (u' x) (v' x)) := by
  constructor
  · intro test x hx
    rw [agreeU _ hx, agreeV _ hx]
    exact test _ (boundaryLift_mem left tail (extended_mem_zero b tail hx))
  · intro test x hx
    rw [← copyColor_roundtrip a b tail uColor agreeU hx, ← copyColor_roundtrip a b tail vColor agreeV hx]
    exact test _ (boundaryLift_mem right tail (extended_mem_zero a tail hx))

private theorem totalWeight_project (red : Reduction left diagram 0) (tail : Rows n) (u v : Vertex → Bool)
    (constant : Coloring (diagram ++ contextEdges tail) v)
    (agree : ∀ x ∈ closedVertices n (left.length+tail.length), u x = v (red.extended x)) :
    totalWeight (closedComponents (left ++ tail)) u =
      totalWeight (componentsOf (closedVertices n (1+tail.length)) (diagram ++ contextEdges tail)) v := by
  unfold closedComponents
  rw [List.length_append]
  exact totalWeight_projection _ _ _ _ (closedVertices_nodup _ _) (closedVertices_nodup _ _)
    (fun _ he => by simpa only [List.length_append] using closedEdges_endpoints he)
    (fun e he => by simpa [circleVertices] using red.extended_valid tail e he) red.extended
    (fun _ => extended_mem_zero red tail)
    (fun y hy => red.extended_onto tail y (List.mem_append_left _ hy))
    (fun _ hx _ hy => red.extended_connected_iff tail hx hy) u v constant agree

theorem totalWeight_copyColor (a : Reduction left diagram 0) (b : Reduction right diagram 0) (tail : Rows n)
    {u v : Vertex → Bool} (constant : Coloring (closedEdges (left ++ tail)) u)
    (agree : ∀ x ∈ closedVertices n (right.length+tail.length), v x = copyColor left b u x) :
    totalWeight (closedComponents (left ++ tail)) u = totalWeight (closedComponents (right ++ tail)) v :=
  (totalWeight_project a tail u _ (boundaryColor_colored a tail constant)
    (fun _ => boundaryColor_project a tail constant)).trans
    (totalWeight_project b tail v _ (boundaryColor_colored a tail constant) agree).symm

end Jones.SmoothingBlockReduction.Reduction
