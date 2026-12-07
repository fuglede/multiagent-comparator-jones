import Proofs.SmoothingBlockReduction

/-!
# Checking a local smoothing identity

The check projects each interior vertex to an endpoint in its path
component, or to the marker of its interior circle. A successful
check gives a reduction that can be used in any wider braid and
with any suffix.
-/

namespace Jones.SmoothingBlockReduction

open ComponentGraph ResolutionComponents

/-- Compute whether two vertices lie in the same component of a finite graph. -/
def connectedCheck (vertices : List Vertex) (edges : List Edge) (x y : Vertex) : Bool :=
  (edges.foldl joinComponents (singletons vertices)).any fun b => b.contains x && b.contains y

theorem connectedCheck_spec (vertices : List Vertex) (edges : List Edge)
    (nodup : vertices.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices)
    {x y : Vertex} (hx : x ∈ vertices) :
    connectedCheck vertices edges x y = true ↔ Connected edges x y := by
  simpa only [connectedCheck, List.any_eq_true, Bool.and_eq_true,
    List.contains_eq_mem, decide_eq_true_eq, Together] using
      together_fold_iff_connected edges vertices nodup valid hx (y := y)

private def hasBoundary (r : Nat) (v : Vertex) : Bool :=
  v.1 == 0 || v.1 == r

private def openComponents (rows : Rows n) : Components :=
  (openEdges 0 rows).foldl joinComponents (singletons (closedVertices n rows.length))

private def projection (rows : Rows n) (v : Vertex) : Vertex :=
  if v.1 = 0 then (0,v.2)
  else if v.1 = rows.length then (1,v.2)
  else
    let cs := openComponents rows
    let block := (cs.find? (·.contains v)).getD []
    match block.find? (hasBoundary rows.length) with
    | some w => (if w.1 = 0 then 0 else 1,w.2)
    | none => ((cs.filter fun b => !(b.any (hasBoundary rows.length))).findIdx (·.contains v), n+1)

/-- Verify each finite condition that certifies the boundary diagram and
the number of internal circles of an open smoothing block. -/
def check (rows : Rows n) (diagram : List Edge) (circles : Nat) : Bool :=
  let source := closedVertices n rows.length
  let old := openEdges 0 rows
  let target := closedVertices n 1 ++ circleVertices n circles
  let f := projection rows
  decide (0 < rows.length) &&
    ((diagram.all fun e => (closedVertices n 1).contains e.1 && (closedVertices n 1).contains e.2) &&
    ((source.all fun x => target.contains (f x)) &&
    ((target.all fun y => source.any (fun x => f x == y)) &&
    ((source.all fun x => source.all fun y => f x != f y || connectedCheck source old x y) &&
    ((old.all fun e => connectedCheck target diagram (f e.1) (f e.2)) &&
      (diagram.all fun e => source.any fun x => source.any fun y =>
        f x == e.1 && f y == e.2 && connectedCheck source old x y))))))

/-- A successful check certifies the reduction of the open block. -/
def reductionOfCheck (rows : Rows n) (diagram : List Edge) (circles : Nat)
    (pass : check rows diagram circles = true) : Reduction rows diagram circles := by
  let source := closedVertices n rows.length
  let old := openEdges 0 rows
  let target := closedVertices n 1 ++ circleVertices n circles
  let f := projection rows
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, List.contains_eq_mem, beq_iff_eq, bne_iff_ne] at pass
  obtain ⟨positive, diagramValid, vertices, onto, fiber, edges, lifts⟩ := pass
  have validTarget : ∀ e ∈ diagram, e.1 ∈ target ∧ e.2 ∈ target := by
    intro e he
    obtain ⟨hx,hy⟩ := diagramValid e he
    exact ⟨List.mem_append_left _ hx,List.mem_append_left _ hy⟩
  have sourcePath (x y : Vertex) (hx : x ∈ source) (good : connectedCheck source old x y = true) :
      Connected old x y :=
    (connectedCheck_spec _ _ (closedVertices_nodup _ _) (openEdges_valid rows) hx).1 good
  refine {
    height_pos := positive
    project := f
    top := ?_
    bottom := ?_
    diagram_valid := diagramValid
    vertices := vertices
    onto := onto
    fiber := ?_
    edges := ?_
    lifts := ?_ }
  · intro c _
    rfl
  · intro c _
    simp [f, projection, show rows.length ≠ 0 by omega]
  · intro x hx y hy eq
    exact sourcePath x y hx ((fiber x hx y hy).resolve_left (fun ne => ne eq))
  · intro e he
    have mem := vertices e.1 (openEdges_valid rows e he).1
    exact (connectedCheck_spec _ _ (reducedVertices_nodup _ _ _) validTarget mem).1 (edges e he)
  · intro e he
    obtain ⟨x,hx,y,hy,⟨eqx,eqy⟩,good⟩ := lifts e he
    exact ⟨x,hx,y,hy,eqx,eqy,sourcePath x y hx good⟩

/-- The matching edges found by closing each open component to its
boundary endpoints. -/
def boundaryDiagram (rows : Rows n) : List Edge :=
  let boundary := closedVertices n 1
  let restore (v : Vertex) : Vertex := (if v.1 = 0 then 0 else rows.length, v.2)
  let ordinal (v : Vertex) : Nat := v.1 * (n + 1) + v.2
  boundary.flatMap fun x => (boundary.filter fun y =>
    decide (ordinal x < ordinal y) && connectedCheck (closedVertices n rows.length) (openEdges 0 rows)
      (restore x) (restore y)).map fun y => (x,y)

/-- Components that miss both boundaries are interior circles. -/
def interiorCircles (rows : Rows n) : Nat :=
  ((openComponents rows).filter fun block => !(block.any (hasBoundary rows.length))).length

def checkBoundary (rows : Rows n) : Bool := check rows (boundaryDiagram rows) (interiorCircles rows)

end Jones.SmoothingBlockReduction
