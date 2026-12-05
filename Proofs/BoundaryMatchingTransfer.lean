import Proofs.ComponentRelabel

/-!
# Verifying a finite smoothing transfer

A model specifies its boundary diagrams, the result of appending one
smoothing, and the number of loops after closure. Its local laws are
checked on rows zero and one. Relabeling and frontier compression lift
the laws to every row of the graph in `componentCount`.
-/

namespace Jones.BoundaryMatchingTransfer

open ComponentFrontier

/-- A boundary endpoint gives its side (bottom when true) and column. -/
abbrev Endpoint := Bool × Nat
abbrev Diagram := List (List Endpoint)
abbrev Smoothing (n : Nat) := Fin n × Bool

def Smoothing.routing (s : Smoothing n) : Routing := if s.2 then .capCup else .vertical

def smoothingRows (ss : List (Smoothing n)) : List (Fin n × Routing) :=
  ss.map fun s => (s.1, s.routing)

private def endpoint (r : Nat) (p : Endpoint) : Vertex :=
  (if p.1 then r else 0, p.2)

/-- Interpret a boundary diagram at distance `r` from the top. -/
def boundary (r : Nat) (d : Diagram) : Components :=
  d.map (List.map (endpoint r))

structure Model (n : Nat) (M : Type) where
  identity : M
  diagram : M → Diagram
  appendSmoothing : M → Smoothing n → Nat × M
  closes : M → Nat
  empty : countFrom n 0 (frontier n 0) [] = closes identity
  firstRow (s : Smoothing n) :
    LayoutEq (advance n 0 s.1 s.routing (frontier n 0))
      (boundary 1 (diagram (appendSmoothing identity s).2) ++
        List.replicate (appendSmoothing identity s).1 [])
  nextRow (m : M) (s : Smoothing n) :
    LayoutEq (advance n 1 s.1 s.routing (boundary 1 (diagram m)))
      (boundary 2 (diagram (appendSmoothing m s).2) ++
        List.replicate (appendSmoothing m s).1 [])
  closure (m : M) :
    ((closeEdges n 1).foldl joinComponents (boundary 1 (diagram m))).length = closes m

private def heightMap (r : Nat) (v : Vertex) : Vertex :=
  (if v.1 = 0 then 0 else r + (v.1 - 1), v.2)

private theorem heightMap_injective (r : Nat) (hr : 0 < r) : Function.Injective (heightMap r) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hrow := congrArg Prod.fst h
  have hcol := congrArg Prod.snd h
  change x = y at hcol
  change (if i = 0 then 0 else r + (i - 1)) = (if j = 0 then 0 else r + (j - 1)) at hrow
  have hij : i = j := by
    split at hrow <;> split at hrow <;> omega
  rw [hij, hcol]

private theorem heightMap_keepAfter (r : Nat) (hr : 0 < r) (v : Vertex) :
    keepAfter r (heightMap r v) = keepAfter 1 v := by
  rcases v with ⟨i, j⟩
  by_cases h₀ : i = 0
  · simp [heightMap, keepAfter, h₀]
  · apply Bool.eq_iff_iff.mpr
    simp [heightMap, keepAfter, h₀, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] <;> omega

private theorem relabel_boundary (r k : Nat) (d : Diagram) :
    relabel (heightMap r) (boundary (k + 1) d) = boundary (r + k) d := by
  have mapEndpoint (v : Endpoint) : heightMap r (endpoint (k + 1) v) = endpoint (r + k) v := by
    obtain ⟨side, col⟩ := v
    cases side <;> simp [heightMap, endpoint]
  simp [relabel, boundary, List.map_map, Function.comp_def, mapEndpoint]

private theorem relabel_frontier (n r : Nat) :
    relabel (heightMap r) (frontier n 2) = frontier n (r + 1) := by
  simp [relabel, frontier, List.map_map, Function.comp_def, heightMap]

private theorem relabel_edges (n r : Nat) (i : Fin n) (route : Routing) :
    (rowEdges 1 i route).map (relabelEdge (heightMap r)) = rowEdges r i route := by
  cases route <;>
    simp [rowEdges, relabelEdge, heightMap, List.map_map, Function.comp_def]

private theorem relabel_close (n r : Nat) :
    (closeEdges n 1).map (relabelEdge (heightMap r)) = closeEdges n r := by
  simp [closeEdges, List.map_map, Function.comp_def, relabelEdge, heightMap]

private theorem relabel_append (f : Vertex → Vertex) (a b : Components) :
    relabel f (a ++ b) = relabel f a ++ relabel f b := List.map_append

private theorem relabel_advance (r : Nat) (hr : 0 < r) (s : Smoothing n) (d : Diagram) :
    relabel (heightMap r) (advance n 1 s.1 s.routing (boundary 1 d)) =
      advance n r s.1 s.routing (boundary r d) := by
  unfold advance
  rw [relabel_project _ _ _ (heightMap_keepAfter r hr), relabel_fold _ (heightMap_injective r hr),
    relabel_edges, relabel_append, relabel_boundary r 0, relabel_frontier]
  rfl

namespace Model

/-- The modeled number of closed components, including all interior loops. -/
def count (model : Model n M) (m : M) : List (Smoothing n) → Nat
  | [] => model.closes m
  | s :: ss =>
    let step := model.appendSmoothing m s
    step.1 + count model step.2 ss

private theorem advance_boundary (model : Model n M) (r : Nat) (hr : 0 < r) (s : Smoothing n) (m : M) :
    LayoutEq (advance n r s.1 s.routing (boundary r (model.diagram m)))
      (boundary (r + 1) (model.diagram (model.appendSmoothing m s).2) ++
        List.replicate (model.appendSmoothing m s).1 []) := by
  have move := (model.nextRow m s).map_vertices (heightMap r)
  change LayoutEq (relabel (heightMap r) _) (relabel (heightMap r) _) at move
  rw [relabel_advance r hr s, relabel_append, relabel_boundary r 1] at move
  simpa only [relabel, List.map_replicate, List.map_nil] using move

private theorem close_boundary (model : Model n M) (r : Nat) (hr : 0 < r) (m : M) :
    ((closeEdges n r).foldl joinComponents (boundary r (model.diagram m))).length = model.closes m := by
  have move := relabel_fold (heightMap r) (heightMap_injective r hr)
    (boundary 1 (model.diagram m)) (closeEdges n 1)
  rw [relabel_close, relabel_boundary r 0, Nat.add_zero] at move
  rw [← move, relabel_length, model.closure]

private theorem countFrom_boundary (model : Model n M) (ss : List (Smoothing n)) (m : M) (k r : Nat)
    (hr : 0 < r) (cs : Components) (h : LayoutEq cs (boundary r (model.diagram m) ++ List.replicate k [])) :
    countFrom n r cs (smoothingRows ss) = k + model.count m ss := by
  induction ss generalizing m k r cs with
  | nil =>
    change ((closeEdges n r).foldl joinComponents cs).length = k + model.closes m
    rw [(h.fold _).length_eq, fold_append_empty, List.length_append, List.length_replicate,
      model.close_boundary r hr]
    exact Nat.add_comm _ _
  | cons s ss ih =>
    let step := model.appendSmoothing m s
    have move := ((h.advance n r s.1 s.routing).trans (advance_append_empty _ _ _ _ _ _)).trans
      ((model.advance_boundary r hr s m).append (LayoutEq.refl (List.replicate k [])))
    change LayoutEq (advance n r s.1 s.routing cs)
      (boundary (r + 1) (model.diagram step.2) ++ List.replicate step.1 [] ++ List.replicate k []) at move
    rw [List.append_assoc, List.replicate_append_replicate] at move
    change countFrom n (r + 1) (advance n r s.1 s.routing cs) (smoothingRows ss) =
      k + (step.1 + model.count step.2 ss)
    rw [ih step.2 (step.1 + k) (r + 1) (by omega) _ move]
    omega

/-- A verified local transfer computes the defining component count at all lengths. -/
theorem componentCount_eq (model : Model n M) (ss : List (Smoothing n)) :
    componentCount (smoothingRows ss) = model.count model.identity ss := by
  rw [← frontierCount_correct]
  cases ss with
  | nil => exact model.empty
  | cons s ss =>
    let step := model.appendSmoothing model.identity s
    change countFrom n 1 (advance n 0 s.1 s.routing (frontier n 0)) (smoothingRows ss) =
      step.1 + model.count step.2 ss
    exact model.countFrom_boundary ss step.2 step.1 1 (by decide) _ (model.firstRow s)

end Model
end Jones.BoundaryMatchingTransfer
