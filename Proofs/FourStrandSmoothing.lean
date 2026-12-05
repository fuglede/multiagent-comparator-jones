import Proofs.BoundaryMatchingTransfer

/-!
# Four-strand boundary matchings

There are fourteen states. An open matching has four through strands,
or one cap and cup with two through strands, or two caps and two cups.
A fully paired boundary has parallel or nested arcs.
-/

namespace Jones.TL₄

open BoundaryMatchingTransfer ComponentFrontier

inductive Pairing where
  | parallel
  | nested
  deriving DecidableEq

inductive Matching where
  | through
  | oneCup (top bottom : Fin 3)
  | twoCups (top bottom : Pairing)
  deriving DecidableEq

abbrev Smoothing := BoundaryMatchingTransfer.Smoothing 3

def complete (i : Fin 3) : Pairing := if i.val = 1 then .nested else .parallel

/-- Two caps are disjoint precisely when their gaps differ by two. -/
def disjoint (i j : Fin 3) : Bool := i.val + 2 == j.val || j.val + 2 == i.val

def appendCup : Matching → Fin 3 → Nat × Matching
  | .through, i => (0, .oneCup i i)
  | .oneCup p q, i =>
    if q = i then (1, .oneCup p i)
    else if disjoint q i then (0, .twoCups (complete p) .parallel)
    else (0, .oneCup p i)
  | .twoCups p q, i => (if q = complete i then 1 else 0, .twoCups p (complete i))

def appendSmoothing (m : Matching) (s : Smoothing) : Nat × Matching :=
  if s.2 then appendCup m s.1 else (0, m)

def closes : Matching → Nat
  | .through => 4
  | .oneCup p q => if p = q then 3 else if disjoint p q then 1 else 2
  | .twoCups p q => if p = q then 2 else 1

private def singleArc (bottom : Bool) (i : Fin 3) : List Endpoint :=
  [(bottom, i.val), (bottom, i.val + 1)]

private def freeColumns (i : Fin 3) : List Nat :=
  (List.range 4).filter fun col => col != i.val && col != i.val + 1

private def fullArcs (bottom : Bool) : Pairing → Diagram
  | .parallel => [[(bottom, 0), (bottom, 1)], [(bottom, 2), (bottom, 3)]]
  | .nested => [[(bottom, 0), (bottom, 3)], [(bottom, 1), (bottom, 2)]]

private def throughArc (p q : Nat) : List Endpoint := [(false, p), (true, q)]

def diagram : Matching → Diagram
  | .through => (List.range 4).map fun i => throughArc i i
  | .oneCup p q => singleArc false p :: singleArc true q ::
      List.zipWith throughArc (freeColumns p) (freeColumns q)
  | .twoCups p q => fullArcs false p ++ fullArcs true q

theorem fin_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have bound := i.isLt
  by_cases z : i.val = 0
  · exact .inl (Fin.ext z)
  by_cases o : i.val = 1
  · exact .inr (.inl (Fin.ext o))
  · exact .inr (.inr (Fin.ext (by omega)))

private theorem firstRow (s : Smoothing) :
    LayoutEq (advance 3 0 s.1 s.routing (frontier 3 0))
      (boundary 1 (diagram (appendSmoothing .through s).2) ++
        List.replicate (appendSmoothing .through s).1 []) := by
  apply LayoutEq.of_sorted_perm
  obtain ⟨i, b⟩ := s
  rcases fin_three i with rfl | rfl | rfl <;> cases b <;> decide +kernel

private theorem nextRow (m : Matching) (s : Smoothing) :
    LayoutEq (advance 3 1 s.1 s.routing (boundary 1 (diagram m)))
      (boundary 2 (diagram (appendSmoothing m s).2) ++ List.replicate (appendSmoothing m s).1 []) := by
  apply LayoutEq.of_sorted_perm
  obtain ⟨i, b⟩ := s
  cases m with
  | through =>
    rcases fin_three i with rfl | rfl | rfl <;> cases b <;> decide +kernel
  | oneCup p q =>
    rcases fin_three p with rfl | rfl | rfl <;> rcases fin_three q with rfl | rfl | rfl <;>
      rcases fin_three i with rfl | rfl | rfl <;> cases b <;> decide +kernel
  | twoCups p q =>
    cases p <;> cases q <;> rcases fin_three i with rfl | rfl | rfl <;> cases b <;> decide +kernel

private theorem closure (m : Matching) :
    ((closeEdges 3 1).foldl joinComponents (boundary 1 (diagram m))).length = closes m := by
  cases m with
  | through => decide +kernel
  | oneCup p q =>
    rcases fin_three p with rfl | rfl | rfl <;> rcases fin_three q with rfl | rfl | rfl <;> decide +kernel
  | twoCups p q => cases p <;> cases q <;> decide +kernel

/-- The four-strand instance of the boundary transfer. -/
def model : Model 3 Matching where
  identity := .through
  diagram := diagram
  appendSmoothing := appendSmoothing
  closes := closes
  empty := by decide +kernel
  firstRow := firstRow
  nextRow := nextRow
  closure := closure

/-- The fourteen-matchings model counts components for every smoothing state. -/
theorem smoothing_componentCount (ss : List Smoothing) :
    componentCount (smoothingRows ss) = model.count .through ss :=
  model.componentCount_eq ss

end Jones.TL₄
