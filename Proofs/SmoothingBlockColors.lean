import Proofs.SmoothingIdentityDiagram
import Proofs.ResolutionLabelDegree

/-! Project colors and circle weights through open blocks that reduce to
 the same boundary diagram, retaining a label for an interior circle. -/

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

private theorem extended_boundaryLift {circles : Nat} (red : Reduction left diagram circles) {v : Vertex}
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

private theorem reduced_grid_edges {circles : Nat} (red : Reduction left diagram circles) (tail : Rows n)
    (e : Edge) (h : e ∈ diagram ++ contextEdges tail) :
    e.1 ∈ closedVertices n (1+tail.length) ∧ e.2 ∈ closedVertices n (1+tail.length) := by
  rcases List.mem_append.mp h with prefixEdge | suffixEdge
  · obtain ⟨hl,hr⟩ := red.diagram_valid e prefixEdge
    have includeGrid (v : Vertex) (hv : v ∈ closedVertices n 1) : v ∈ closedVertices n (1+tail.length) := by
      obtain ⟨row,col⟩ := mem_closedVertices.mp hv
      exact mem_closedVertices.mpr ⟨by omega,col⟩
    exact ⟨includeGrid _ hl, includeGrid _ hr⟩
  · exact contextEdge_valid tail e suffixEdge

private theorem boundaryColor_colored {circles : Nat} (red : Reduction left diagram circles) (tail : Rows n)
    {u : Vertex → Bool} (color : Coloring (closedEdges (left ++ tail)) u) :
    Coloring (diagram ++ contextEdges tail) (boundaryColor left u) := by
  intro x y path
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @edge x y he =>
    obtain ⟨hx,hy⟩ := reduced_grid_edges red tail _ he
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

/-- Without an interior circle, the boundary and suffix determine every color. -/
theorem eq_on_grid_of_exterior (red : Reduction left diagram 0) (tail : Rows n)
    {u v : Vertex → Bool} (uColor : Coloring (closedEdges (left ++ tail)) u)
    (vColor : Coloring (closedEdges (left ++ tail)) v)
    (agree : ∀ x ∈ closedVertices n (left.length+tail.length),
      x.1 = 0 ∨ left.length ≤ x.1 → u x = v x)
    {x : Vertex} (hx : x ∈ closedVertices n (left.length+tail.length)) : u x = v x := by
  rw [boundaryColor_project red tail uColor hx, boundaryColor_project red tail vColor hx]
  have valid := extended_mem_zero red tail hx
  apply agree _ (boundaryLift_mem left tail valid)
  change (if (red.extended x).1 = 0 then 0 else (red.extended x).1 + left.length - 1) = 0 ∨
    left.length ≤ (if (red.extended x).1 = 0 then 0 else (red.extended x).1 + left.length - 1)
  split <;> omega

/-- Read the color in the source closure at the corresponding component
of a second closure with the same reduced prefix diagram. -/
def copyColor (left : Rows n) (red : Reduction right diagram 0) (u : Vertex → Bool) (v : Vertex) : Bool :=
  boundaryColor left u (red.extended v)

theorem copyColor_colored {circles : Nat} (a : Reduction left diagram circles) (b : Reduction right diagram 0) (tail : Rows n)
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

/-- Copying from an equally long prefix with the same boundary colors
recovers a coloring of the target itself. -/
theorem copyColor_self (b : Reduction right diagram 0) (tail : Rows n) {u : Vertex → Bool}
    (sameLength : left.length = right.length) (constant : Coloring (closedEdges (right ++ tail)) u)
    {x : Vertex} (hx : x ∈ closedVertices n (right.length+tail.length)) : copyColor left b u x = u x := by
  unfold copyColor
  have compare (v : Vertex) : boundaryColor left u v = boundaryColor right u v := by
    simp [boundaryColor, boundaryLift, sameLength]
  rw [compare]
  exact (boundaryColor_project b tail constant hx).symm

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

private abbrev circleMarker (n : Nat) : Vertex := (0,n+1)

private theorem oneMarker (n : Nat) : circleVertices n 1 = [circleMarker n] := rfl

private theorem marker_outside (r : Nat) : circleMarker n ∉ closedVertices n r := by
  intro h
  have column := (mem_closedVertices.mp h).2
  change n+1 ≤ n at column
  omega

private theorem projected_or_marker (red : Reduction right diagram 1) (tail : Rows n) {x : Vertex}
    (hx : x ∈ closedVertices n (right.length+tail.length)) :
    red.extended x ∈ closedVertices n (1+tail.length) ∨ red.extended x = circleMarker n := by
  simpa only [oneMarker, List.mem_append, List.mem_singleton] using red.extended_vertices tail x hx

private def markerColor (n : Nat) (color : Vertex → Bool) (extra : Bool) (v : Vertex) : Bool :=
  if v = circleMarker n then extra else color v

private theorem markerColor_grid {r : Nat} (color : Vertex → Bool) (extra : Bool) {v : Vertex}
    (hv : v ∈ closedVertices n r) : markerColor n color extra v = color v := by
  have ordinary : v ≠ circleMarker n := fun h => marker_outside r (h ▸ hv)
  simp [markerColor, ordinary]

private theorem markerColor_colored (red : Reduction right diagram 1) (tail : Rows n) {v : Vertex → Bool}
    (color : Coloring (diagram ++ contextEdges tail) v) (extra : Bool) :
    Coloring (diagram ++ contextEdges tail) (markerColor n v extra) := by
  intro x y path
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @edge x y he =>
    obtain ⟨hx,hy⟩ := reduced_grid_edges red tail _ he
    rw [markerColor_grid _ _ hx, markerColor_grid _ _ hy]
    exact color (.edge he)

/-- Copy the boundary colors and assign the independent interior circle. -/
def copyWithCircle (left : Rows n) (red : Reduction right diagram 1) (u : Vertex → Bool) (extra : Bool)
    (v : Vertex) : Bool := markerColor n (boundaryColor left u) extra (red.extended v)

theorem copyWithCircle_colored (a : Reduction left diagram 0) (b : Reduction right diagram 1) (tail : Rows n)
    {u : Vertex → Bool} (color : Coloring (closedEdges (left ++ tail)) u) (extra : Bool) :
    Coloring (closedEdges (right ++ tail)) (copyWithCircle left b u extra) := by
  intro x y path
  apply markerColor_colored b tail (boundaryColor_colored a tail color) extra
  apply path.map b.extended _ _
  intro e he
  have ⟨hx,hy⟩ := closedEdges_endpoints he
  exact (b.extended_connected_iff tail (by simpa only [List.length_append] using hx)
    (by simpa only [List.length_append] using hy)).mp (.edge he)

theorem copyWithCircle_at_marker (b : Reduction right diagram 1) (u : Vertex → Bool) (extra : Bool) {x : Vertex}
    (hx : b.extended x = (0,n+1)) : copyWithCircle left b u extra x = extra := by
  simp [copyWithCircle, hx, markerColor]

theorem copyWithCircle_top (b : Reduction right diagram 1) (u : Vertex → Bool) (extra : Bool) (j : Nat) (hj : j ≤ n) :
    copyWithCircle left b u extra (0,j) = u (0,j) := by
  unfold copyWithCircle
  have onGrid : (0,j) ∈ closedVertices n 0 := mem_closedVertices.mpr ⟨Nat.le_refl _,hj⟩
  rw [b.extended_top j hj, markerColor_grid _ _ onGrid]
  rfl

theorem copyWithCircle_tail (b : Reduction right diagram 1) (u : Vertex → Bool) (extra : Bool)
    (r j : Nat) (hj : j ≤ n) : copyWithCircle left b u extra (right.length+r,j) = u (left.length+r,j) := by
  rw [copyWithCircle, b.extended_late _ _ (by omega) hj]
  have onGrid : (right.length+r-right.length+1,j) ∈ closedVertices n (right.length+r-right.length+1) :=
    mem_closedVertices.mpr ⟨Nat.le_refl _,hj⟩
  rw [markerColor_grid _ _ onGrid]
  have height : right.length + r - right.length + 1 = r + 1 := by omega
  rw [height]
  simp [boundaryColor, boundaryLift, Nat.add_comm]

/-- Restricting a copied coloring forgets the independent label. -/
theorem forget_copiedCircle (a : Reduction left diagram 0) (b : Reduction right diagram 1) (tail : Rows n)
    {u v : Vertex → Bool} (constant : Coloring (closedEdges (left ++ tail)) u) (extra : Bool)
    (agrees : ∀ x ∈ closedVertices n (right.length+tail.length), v x = copyWithCircle left b u extra x)
    {x : Vertex} (hx : x ∈ closedVertices n (left.length+tail.length)) : copyColor right a v x = u x := by
  have onGrid := extended_mem_zero a tail hx
  change v (boundaryLift right (a.extended x)) = u x
  rw [agrees _ (boundaryLift_mem right tail onGrid), copyWithCircle,
    extended_boundaryLift b (mem_closedVertices.mp onGrid).2, markerColor_grid _ _ onGrid]
  exact (boundaryColor_project a tail constant hx).symm

/-- The non-marker colors and the one marker color recover a coloring. -/
theorem recover_copiedCircle (a : Reduction left diagram 0) (b : Reduction right diagram 1) (tail : Rows n)
    {u v : Vertex → Bool} (constant : Coloring (closedEdges (right ++ tail)) v)
    (agrees : ∀ x ∈ closedVertices n (left.length+tail.length), u x = copyColor right a v x)
    {m x : Vertex} (hm : m ∈ closedVertices n (right.length+tail.length)) (marker : b.extended m = (0,n+1))
    (hx : x ∈ closedVertices n (right.length+tail.length)) : copyWithCircle left b u (v m) x = v x := by
  rcases projected_or_marker b tail hx with grid | hm'
  · unfold copyWithCircle
    rw [markerColor_grid _ _ grid]
    change u (boundaryLift left (b.extended x)) = v x
    rw [agrees _ (boundaryLift_mem left tail grid), copyColor, extended_boundaryLift a (mem_closedVertices.mp grid).2]
    apply constant ((b.extended_connected_iff tail (boundaryLift_mem right tail grid) hx).mpr ?_)
    rw [extended_boundaryLift b (mem_closedVertices.mp grid).2]
    exact .refl _
  · rw [copyWithCircle_at_marker _ _ _ hm']
    apply constant ((b.extended_connected_iff tail hm hx).mpr ?_)
    rw [marker, hm']
    exact .refl _

/-- Coefficient tests on copied colors split into the boundary test and the independent label test. -/
theorem copyWithCircle_relation (a : Reduction left diagram 0) (b : Reduction right diagram 1) (tail : Rows n)
    {u v u' v' : Vertex → Bool} (uColor : Coloring (closedEdges (left ++ tail)) u)
    (vColor : Coloring (closedEdges (left ++ tail)) v) (e f : Bool)
    (agreeU : ∀ x ∈ closedVertices n (right.length+tail.length), u' x = copyWithCircle left b u e x)
    (agreeV : ∀ x ∈ closedVertices n (right.length+tail.length), v' x = copyWithCircle left b v f x)
    (rel : Bool → Bool → Prop) :
    (∀ x ∈ closedVertices n (right.length+tail.length), rel (u' x) (v' x)) ↔
      (∀ x ∈ closedVertices n (left.length+tail.length), rel (u x) (v x)) ∧ rel e f := by
  constructor
  · intro test
    refine ⟨?_,?_⟩
    · intro x hx
      have grid := extended_mem_zero a tail hx
      have result := test _ (boundaryLift_mem right tail grid)
      change rel (copyColor right a u' x) (copyColor right a v' x) at result
      rwa [forget_copiedCircle a b tail uColor e agreeU hx,
        forget_copiedCircle a b tail vColor f agreeV hx] at result
    · obtain ⟨x,hx,marker⟩ := b.extended_onto tail (circleMarker n) (List.mem_append_right _ (by simp [oneMarker]))
      have result := test x hx
      rwa [agreeU _ hx, agreeV _ hx, copyWithCircle_at_marker _ _ _ marker,
        copyWithCircle_at_marker _ _ _ marker] at result
  · rintro ⟨test,extra⟩ x hx
    rw [agreeU _ hx, agreeV _ hx]
    rcases projected_or_marker b tail hx with grid | marker
    · unfold copyWithCircle
      rw [markerColor_grid _ _ grid, markerColor_grid _ _ grid]
      exact test _ (boundaryLift_mem left tail grid)
    · rw [copyWithCircle_at_marker _ _ _ marker, copyWithCircle_at_marker _ _ _ marker]
      exact extra

private theorem totalWeight_marker (red : Reduction right diagram 1) (tail : Rows n)
    (v : Vertex → Bool) (extra : Bool) :
    totalWeight (componentsOf (closedVertices n (1+tail.length) ++ circleVertices n 1) (diagram ++ contextEdges tail))
        (markerColor n v extra) =
      totalWeight (componentsOf (closedVertices n (1+tail.length)) (diagram ++ contextEdges tail)) v +
        Khovanov.ResolutionLabelDegree.labelWeight extra := by
  let grid := closedVertices n (1+tail.length)
  let edges := diagram ++ contextEdges tail
  have valid := reduced_grid_edges red tail
  have missing (e : Edge) (he : e ∈ edges) : e.1 ∉ circleVertices n 1 ∧ e.2 ∉ circleVertices n 1 := by
    have ends := valid e he
    simp only [oneMarker, List.mem_singleton]
    exact ⟨fun h => marker_outside _ (h ▸ ends.1),fun h => marker_outside _ (h ▸ ends.2)⟩
  have parts : componentsOf (grid ++ circleVertices n 1) edges = componentsOf grid edges ++ [[circleMarker n]] := by
    have shape : singletons (grid ++ circleVertices n 1) = singletons grid ++ singletons (circleVertices n 1) :=
      List.map_append
    unfold componentsOf
    rw [shape, fold_append_isolated _ _ _ missing]
    rfl
  change totalWeight (componentsOf (grid ++ circleVertices n 1) edges) _ = _
  rw [parts]
  unfold totalWeight
  rw [List.map_append, List.sum_append]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro c hc
    have head := Khovanov.ResolutionLabelDegree.block_head_mem
      (Khovanov.ResolutionLabelDegree.componentsOf_nonempty valid c hc)
    have onGrid := (Khovanov.ResolutionLabelDegree.componentsOf_flatten grid edges).mem_iff.mp
      (List.mem_flatten.mpr ⟨c,hc,head⟩)
    unfold Khovanov.ResolutionLabelDegree.blockWeight
    rw [markerColor_grid _ _ onGrid]
  · simp [Khovanov.ResolutionLabelDegree.blockWeight, markerColor]

/-- Inserting the interior circle adds exactly the weight of its label. -/
theorem totalWeight_copyWithCircle (a : Reduction left diagram 0) (b : Reduction right diagram 1)
    (tail : Rows n) {u v : Vertex → Bool} (constant : Coloring (closedEdges (left ++ tail)) u) (extra : Bool)
    (agrees : ∀ x ∈ closedVertices n (right.length+tail.length), v x = copyWithCircle left b u extra x) :
    totalWeight (closedComponents (right ++ tail)) v = totalWeight (closedComponents (left ++ tail)) u +
      Khovanov.ResolutionLabelDegree.labelWeight extra := by
  have core := boundaryColor_colored a tail constant
  have old := totalWeight_project a tail u _ core (fun _ => boundaryColor_project a tail constant)
  have new : totalWeight (closedComponents (right ++ tail)) v =
      totalWeight (componentsOf (closedVertices n (1+tail.length) ++ circleVertices n 1)
        (diagram ++ contextEdges tail)) (markerColor n (boundaryColor left u) extra) := by
    unfold closedComponents
    rw [List.length_append]
    exact totalWeight_projection _ _ _ _ (closedVertices_nodup _ _) (reducedVertices_nodup _ _ _)
      (fun _ he => by simpa only [List.length_append] using closedEdges_endpoints he)
      (b.extended_valid tail) b.extended (b.extended_vertices tail) (b.extended_onto tail)
      (fun _ hx _ hy => b.extended_connected_iff tail hx hy) v _ (markerColor_colored b tail core extra) agrees
  rw [new, totalWeight_marker b tail, ← old]

end Jones.SmoothingBlockReduction.Reduction
