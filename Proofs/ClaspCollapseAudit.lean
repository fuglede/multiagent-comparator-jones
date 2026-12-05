import Statement

/-!
# Exceptional clasp collapse

The marked arcs of the clasped twist and its exterior are encoded as oriented
component traversals. The two branches at each crossing have distinct ports.
The state sum uses the smoothing weights and writhe correction of `Statement.lean`.
-/

namespace Jones.ClaspCollapseAudit

/-- A visit identifies the crossing and the branch of the traversal. -/
private abbrev Visit := Nat × Bool

private def incoming (v : Visit) : Vertex := (v.1, if v.2 then 2 else 0)
private def outgoing (v : Visit) : Vertex := (v.1, if v.2 then 3 else 1)

private def circleEdges (cs : List Visit) : List Edge :=
  (cs.zip (cs.drop 1 ++ cs.take 1)).map fun (a, b) => (outgoing a, incoming b)

/-- A crossing has branch ports `(0,1)` and `(2,3)`, in incoming-to-outgoing order.
Oriented smoothing reconnects incoming to outgoing on the opposite branch. -/
private def smoothing (i : Nat) (oriented : Bool) : List Edge :=
  if oriented then [((i, 0), (i, 3)), ((i, 2), (i, 1))]
  else [((i, 0), (i, 2)), ((i, 1), (i, 3))]

private def states : List (Nat × Sign) → List (List Edge × Int)
  | [] => [([], 0)]
  | (i, s) :: tail =>
    (states tail).flatMap fun (edges, e) =>
      [(smoothing i true ++ edges, e + s.exponent), (smoothing i false ++ edges, e - s.exponent)]

private def portCoefficient (circles : List (List Visit)) (signs : List Sign) (e : Int) : Int :=
  let arcEdges := circles.flatMap circleEdges
  let vertices := (List.range signs.length).flatMap fun i =>
    [[(i, 0)], [(i, 1)], [(i, 2)], [(i, 3)]]
  let w := (signs.map Sign.exponent).sum
  let normalization : Int := if w % 2 = 0 then 1 else -1
  normalization * (((states (signs.zipIdx.map fun (s, i) => (i, s))).map fun (edges, a) =>
    let loops := ((arcEdges ++ edges).foldl joinComponents vertices).length
    loopPowerCoefficient (loops - 1) (e + 3*w - a)).sum)

/-- Closure along the two remaining crossings of the positive two-braid trefoil
shadow after smoothing the seed. The middle circle is the closed twist used in the
clasping construction. In the actual Reidemeister III output, the two clasp visits
on each exterior strand have exchanged order. -/
private def claspClosure (twists : Nat) (reverseClasps : Bool) : List (List Visit) :=
  let r := twists + 2
  let p := twists + 4
  let ids := List.range' 2 twists
  let left := if reverseClasps then [(0, false), (1, false)] else [(1, false), (0, false)]
  let right := if reverseClasps then [(r, false), (r + 1, false)] else [(r + 1, false), (r, false)]
  [left ++ [(p, false), (p + 1, false)], right ++ [(p, true), (p + 1, true)],
    [(0, true), (1, true)] ++ ids.map (·, false) ++ [(r, true), (r + 1, true)] ++
      ids.reverse.map (·, true)]

/-- The order data immediately after exchanging the two crossing visits
on each of the three strands of each triangle in the length-three picture.
Crossings 2 and 4 now appear as consecutive visits on the twist circle. -/
private def afterTriangleMoves : List (List Visit) :=
  [[(0, false), (1, false), (7, false), (8, false)],
    [(5, false), (6, false), (7, true), (8, true)],
    [(0, true), (2, true), (2, false), (1, true), (3, false),
      (5, true), (4, false), (4, true), (6, true), (3, true)]]

private def deleteKinkVisits (circle : List Visit) : List Visit :=
  circle.filterMap fun (i, branch) =>
    if i = 2 ∨ i = 4 then none
    else some (if i < 2 then i else if i = 3 then 2 else i - 2, branch)

/-- The surviving crossing and the shortened twist retain reversed incidence
at both clasps after removing the two end kinks and relabeling. -/
theorem triangle_output_has_reversed_clasps :
    afterTriangleMoves.map deleteKinkVisits = claspClosure 1 true := by decide

/-- Use the same exterior for the all-positive exceptional state and its
proposed replacement. `reverseClasps` describes the change in incidence
after sliding a crossing across a clasp strand at each end. -/
def exceptionalCoefficient (twists : Nat) (reverseClasps : Bool) (e : Int) : Int :=
  portCoefficient (claspClosure twists reverseClasps) (List.replicate (twists+6) .positive) e

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem exceptional3_at_neg36 : exceptionalCoefficient 3 false (-36) = -1 := by
  decide +kernel

theorem exceptional1_at_neg36 : exceptionalCoefficient 1 false (-36) = 0 := by
  decide +kernel

theorem reversedClasps1_at_neg36 : exceptionalCoefficient 1 true (-36) = -1 := by
  decide +kernel

/-- Removing the two end twists while keeping the original clasp incidence
would change a normalized Jones coefficient for this closure. -/
theorem proposed_collapse_changes_coefficient :
    exceptionalCoefficient 3 false ≠ exceptionalCoefficient 1 false := by
  intro h
  have he := congrFun h (-36)
  rw [exceptional3_at_neg36, exceptional1_at_neg36] at he
  contradiction

end Jones.ClaspCollapseAudit
