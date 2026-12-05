import Proofs.BoundaryMatchingTransfer

/-!
# Components of three-strand smoothing states

The frontier consists of three through strands, or a top cap, a bottom
cup, and one through strand. Each state also has a count of the circles
already closed behind the frontier.
-/

namespace Jones.TL₃

open ComponentFrontier
open BoundaryMatchingTransfer (Diagram Model boundary)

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

private def diagram : Matching → Diagram
  | .through => [[(false, 0), (true, 0)], [(false, 1), (true, 1)], [(false, 2), (true, 2)]]
  | .capCup i j =>
    [[(false, i.val), (false, i.val + 1)], [(true, j.val), (true, j.val + 1)],
      [(false, outside i), (true, outside j)]]

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases z : i.val = 0
  · exact .inl (Fin.ext z)
  · exact .inr (Fin.ext (by omega))

private theorem row_one (g : Matching) (c : Smoothing) :
    LayoutEq (advance 2 1 c.1 c.routing (boundary 1 (diagram g)))
      (boundary 2 (diagram (appendSmoothing g c).2) ++ List.replicate (appendSmoothing g c).1 []) := by
  apply LayoutEq.of_sorted_perm
  obtain ⟨i, b⟩ := c
  cases g with
  | through => rcases fin_two i with rfl | rfl <;> cases b <;> decide +kernel
  | capCup p q =>
    rcases fin_two p with rfl | rfl <;> rcases fin_two q with rfl | rfl <;>
      rcases fin_two i with rfl | rfl <;> cases b <;> decide +kernel

private theorem first_row (c : Smoothing) :
    LayoutEq (advance 2 0 c.1 c.routing (frontier 2 0))
      (boundary 1 (diagram (appendSmoothing .through c).2) ++
        List.replicate (appendSmoothing .through c).1 []) := by
  apply LayoutEq.of_sorted_perm
  obtain ⟨i, b⟩ := c
  rcases fin_two i with rfl | rfl <;> cases b <;> decide +kernel

private theorem close_one (g : Matching) :
    ((closeEdges 2 1).foldl joinComponents (boundary 1 (diagram g))).length = closes g := by
  cases g with
  | through => decide
  | capCup p q => rcases fin_two p with rfl | rfl <;> rcases fin_two q with rfl | rfl <;> decide +kernel

private def model : Model 2 Matching where
  identity := .through
  diagram := diagram
  appendSmoothing := appendSmoothing
  closes := closes
  empty := by decide +kernel
  firstRow := first_row
  nextRow := row_one
  closure := close_one

private theorem model_count (m : Matching) (ss : List Smoothing) : model.count m ss = smoothingCount m ss := by
  induction ss generalizing m with
  | nil => rfl
  | cons s ss ih =>
    change (appendSmoothing m s).1 + model.count (appendSmoothing m s).2 ss =
      (appendSmoothing m s).1 + smoothingCount (appendSmoothing m s).2 ss
    rw [ih]

/-- The five-matching transfer computes exactly the number of circles in
every state of the three-strand bracket. -/
theorem smoothing_componentCount (choices : List Smoothing) :
    componentCount (smoothingRows choices) = smoothingCount .through choices := by
  rw [← model_count]
  exact model.componentCount_eq choices

end Jones.TL₃
