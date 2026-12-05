import Proofs.ComponentRelabel

/-!
# Components of three-strand smoothing states

The frontier consists of three through strands, or a top cap, a bottom
cup, and one through strand. Each state also has a count of the circles
already closed behind the frontier.
-/

namespace Jones.TL₃

open ComponentFrontier

/-- Boundary matchings on three strands. In the non-through cases, the
two gaps specify the positions of the top cap and bottom cup. -/
inductive Matching where
  | through
  | capCup (top bottom : Fin 2)
  deriving DecidableEq

/-- The gap and whether the row has a cap and cup. -/
abbrev Smoothing := Fin 2 × Bool

def Smoothing.routing (c : Smoothing) : Routing := if c.2 then .capCup else .vertical

def smoothingRows (choices : List Smoothing) : List (Fin 2 × Routing) :=
  choices.map fun c => (c.1, c.routing)

/-- Add one smoothing row. The count is one precisely when the new cap
closes the preceding bottom cup. -/
def appendSmoothing (m : Matching) (c : Smoothing) : Nat × Matching :=
  if c.2 then
    match m with
    | .through => (0, .capCup c.1 c.1)
    | .capCup i j => (if j = c.1 then 1 else 0, .capCup i c.1)
  else (0, m)

/-- The number of circles contributed by closing the current matching. -/
def closes : Matching → Nat
  | .through => 3
  | .capCup i j => if i = j then 2 else 1

/-- Compute the number of circles by a five-matching transfer. -/
def smoothingCount (m : Matching) : List Smoothing → Nat
  | [] => closes m
  | c :: cs =>
    let step := appendSmoothing m c
    step.1 + smoothingCount step.2 cs

private def outside (i : Fin 2) : Nat := if i.val = 0 then 2 else 0

private def boundary (r : Nat) : Matching → Components
  | .through => [[(0, 0), (r, 0)], [(0, 1), (r, 1)], [(0, 2), (r, 2)]]
  | .capCup i j =>
    [[(0, i.val), (0, i.val + 1)], [(r, j.val), (r, j.val + 1)],
      [(0, outside i), (r, outside j)]]

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases z : i.val = 0
  · exact .inl (Fin.ext z)
  · exact .inr (Fin.ext (by omega))

private def heightMap (r : Nat) (v : Vertex) : Vertex :=
  (if v.1 = 0 then 0 else r + (v.1 - 1), v.2)

private theorem heightMap_injective (r : Nat) (hr : 0 < r) : Function.Injective (heightMap r) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hrow := congrArg Prod.fst h
  have hcol : x = y := congrArg Prod.snd h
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

private theorem relabel_boundary (r : Nat) (g : Matching) :
    relabel (heightMap r) (boundary 1 g) = boundary r g := by
  cases g <;> simp [relabel, heightMap, boundary]

private theorem relabel_boundary_next (r : Nat) (g : Matching) :
    relabel (heightMap r) (boundary 2 g) = boundary (r + 1) g := by
  cases g <;> simp [relabel, heightMap, boundary]

private theorem relabel_frontier (r : Nat) :
    relabel (heightMap r) (frontier 2 2) = frontier 2 (r + 1) := by
  simp [relabel, frontier, List.map_map, Function.comp_def, heightMap]

private theorem relabel_edges (r : Nat) (c : Smoothing) :
    (rowEdges 1 c.1 c.routing).map (relabelEdge (heightMap r)) =
      rowEdges r c.1 c.routing := by
  obtain ⟨i, b⟩ := c
  rcases fin_two i with rfl | rfl <;> cases b <;> rfl

private theorem relabel_close (r : Nat) :
    (closeEdges 2 1).map (relabelEdge (heightMap r)) = closeEdges 2 r := by
  simp [closeEdges, List.map_map, Function.comp_def, relabelEdge, heightMap]

private theorem relabel_advance (r : Nat) (hr : 0 < r) (c : Smoothing) (g : Matching) :
    relabel (heightMap r) (advance 2 1 c.1 c.routing (boundary 1 g)) =
      advance 2 r c.1 c.routing (boundary r g) := by
  unfold advance
  rw [relabel_project _ _ _ (heightMap_keepAfter r hr), relabel_fold _ (heightMap_injective r hr),
    relabel_edges]
  have append (a b : Components) :
      relabel (heightMap r) (a ++ b) = relabel (heightMap r) a ++ relabel (heightMap r) b :=
    List.map_append
  rw [append, relabel_boundary, relabel_frontier]

private theorem row_one (g : Matching) (c : Smoothing) :
    LayoutEq (advance 2 1 c.1 c.routing (boundary 1 g))
      (boundary 2 (appendSmoothing g c).2 ++ List.replicate (appendSmoothing g c).1 []) := by
  apply LayoutEq.of_sorted_perm
  obtain ⟨i, b⟩ := c
  cases g with
  | through => rcases fin_two i with rfl | rfl <;> cases b <;> decide +kernel
  | capCup p q =>
    rcases fin_two p with rfl | rfl <;> rcases fin_two q with rfl | rfl <;>
      rcases fin_two i with rfl | rfl <;> cases b <;> decide +kernel

private theorem row_advance (r : Nat) (hr : 0 < r) (g : Matching) (c : Smoothing) :
    LayoutEq (advance 2 r c.1 c.routing (boundary r g))
      (boundary (r + 1) (appendSmoothing g c).2 ++ List.replicate (appendSmoothing g c).1 []) := by
  have move := (row_one g c).map_vertices (heightMap r)
  change LayoutEq (relabel (heightMap r) _) (relabel (heightMap r) _) at move
  rw [relabel_advance r hr c g] at move
  have append (a b : Components) :
      relabel (heightMap r) (a ++ b) = relabel (heightMap r) a ++ relabel (heightMap r) b :=
    List.map_append
  rw [append, relabel_boundary_next] at move
  simpa only [relabel, List.map_replicate, List.map_nil] using move

private theorem first_row (c : Smoothing) :
    LayoutEq (advance 2 0 c.1 c.routing (frontier 2 0))
      (boundary 1 (appendSmoothing .through c).2) := by
  apply LayoutEq.of_sorted_perm
  obtain ⟨i, b⟩ := c
  rcases fin_two i with rfl | rfl <;> cases b <;> decide +kernel

private theorem close_one (g : Matching) :
    ((closeEdges 2 1).foldl joinComponents (boundary 1 g)).length = closes g := by
  cases g with
  | through => decide
  | capCup p q => rcases fin_two p with rfl | rfl <;> rcases fin_two q with rfl | rfl <;> decide +kernel

private theorem close_boundary (r : Nat) (hr : 0 < r) (g : Matching) :
    ((closeEdges 2 r).foldl joinComponents (boundary r g)).length = closes g := by
  have move := relabel_fold (heightMap r) (heightMap_injective r hr) (boundary 1 g) (closeEdges 2 1)
  rw [relabel_close, relabel_boundary] at move
  rw [← move, relabel_length, close_one]

private theorem process_boundary (choices : List Smoothing) (g : Matching) (k r : Nat)
    (hr : 0 < r) (cs : Components) (h : LayoutEq cs (boundary r g ++ List.replicate k [])) :
    countFrom 2 r cs (smoothingRows choices) = k + smoothingCount g choices := by
  induction choices generalizing g k r cs with
  | nil =>
    change ((closeEdges 2 r).foldl joinComponents cs).length = k + closes g
    rw [(h.fold _).length_eq, fold_append_empty, List.length_append, List.length_replicate,
      close_boundary r hr]
    exact Nat.add_comm _ _
  | cons c choices ih =>
    let step := appendSmoothing g c
    have move := ((h.advance 2 r c.1 c.routing).trans (advance_append_empty _ _ _ _ _ _)).trans
      ((row_advance r hr g c).append (LayoutEq.refl (List.replicate k [])))
    change LayoutEq (advance 2 r c.1 c.routing cs)
      (boundary (r + 1) step.2 ++ List.replicate step.1 [] ++ List.replicate k []) at move
    rw [List.append_assoc, List.replicate_append_replicate] at move
    change countFrom 2 (r + 1) (advance 2 r c.1 c.routing cs) (smoothingRows choices) =
      k + (step.1 + smoothingCount step.2 choices)
    rw [ih step.2 (step.1 + k) (r + 1) (by omega) _ move]
    omega

/-- The five-matching transfer computes exactly the number of circles in
every state of the three-strand bracket. -/
theorem smoothing_componentCount (choices : List Smoothing) :
    componentCount (smoothingRows choices) = smoothingCount .through choices := by
  rw [← frontierCount_correct]
  cases choices with
  | nil => decide
  | cons c choices =>
    let step := appendSmoothing .through c
    have noLoop : step.1 = 0 := by
      obtain ⟨i, b⟩ := c
      cases b <;> rfl
    change countFrom 2 1 (advance 2 0 c.1 c.routing (frontier 2 0)) (smoothingRows choices) =
      step.1 + smoothingCount step.2 choices
    exact process_boundary choices step.2 step.1 1 (by decide) _
      (by simpa only [noLoop, List.replicate_zero, List.append_nil] using first_row c)

end Jones.TL₃
