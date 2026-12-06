import Proofs.GaussReidemeisterReduction
import Proofs.BracketPortBigon
import Proofs.BracketPortSymmetry

/-! Bracket comparisons for Gauss diagrams. An antiparallel bigon is
reoriented locally, then its six fixed wires are contracted. -/

namespace Jones.GaussReidemeister

open PortBracket

def Event.enter (e : Event) : Vertex := (e.crossing, if e.over then 0 else 2)

def Event.leave (e : Event) : Vertex := (e.crossing, if e.over then 1 else 3)

def overCrossing (e : Event) : PortBracket.Crossing :=
  let under := {e with over := false}
  if e.positive then ⟨under.enter,e.enter,e.leave,under.leave,.positive⟩
  else ⟨e.enter,under.enter,under.leave,e.leave,.negative⟩

def portDiagram (g : Code) : Diagram :=
  ⟨g.flatMap (fun e => [e.enter,e.leave]),
   (g.zip (g.drop 1 ++ g.take 1)).map (fun (e,f) => (e.leave,f.enter)),
   (g.filter Event.over).map overCrossing⟩

private def wireEnd (d : Diagram) (v : Vertex) : Option Vertex :=
  d.wires.findSome? fun (x,y) => if x == v then some y else if y == v then some x else none

private structure BigonData where
  context : Diagram
  first : PortBracket.Crossing
  second : PortBracket.Crossing
  boundary : PortBracket.Crossing

private def bigonData (before after : Code) (c d : Nat) : Option BigonData := do
  let gauss := portDiagram before
  let old := portDiagram after
  let x ← before.find? fun e => e.over && e.crossing == c
  let y ← before.find? fun e => e.over && e.crossing == d
  let first := (overCrossing x).reverseUnder
  let second := (overCrossing y).reverseUnder
  let tl ← wireEnd gauss first.topLeft
  let tr ← wireEnd gauss first.topRight
  let bl ← wireEnd gauss second.bottomLeft
  let br ← wireEnd gauss second.bottomRight
  let boundary : PortBracket.Crossing := ⟨tl,tr,bl,br,first.sign⟩
  let context := {old with wires := old.wires.filter fun (u,v) =>
    !boundary.through.contains (u,v) && !boundary.through.contains (v,u)}
  some ⟨context,overCrossing x,overCrossing y,boundary⟩

private def BigonData.project (c : BigonData) (v : Vertex) : Vertex :=
  let x := c.first.reverseUnder
  let y := c.second.reverseUnder
  if v == x.topLeft then c.boundary.topLeft
  else if v == x.topRight then c.boundary.topRight
  else if v == y.topLeft then x.bottomLeft
  else if v == y.topRight then x.bottomRight
  else if v == y.bottomLeft then c.boundary.bottomLeft
  else if v == y.bottomRight then c.boundary.bottomRight
  else v

private def BigonData.inversePair (c : BigonData) : Diagram :=
  addInversePair c.context c.boundary c.first.reverseUnder.bottomLeft c.first.reverseUnder.bottomRight

private def BigonData.reordered (c : BigonData) (d : Diagram) : Diagram :=
  {d with crossings := c.first :: c.second :: c.context.crossings}

private def BigonData.turned (c : BigonData) (d : Diagram) : Diagram :=
  {d with crossings := c.first.reverseUnder :: c.second.reverseUnder :: c.context.crossings}

theorem reverseUnderPair_bracket (d : Diagram) (first second : PortBracket.Crossing)
    (tail : List PortBracket.Crossing) (nodup : d.vertices.Nodup) :
    ({d with crossings := first :: second :: tail} : Diagram).bracket =
      ({d with crossings := first.reverseUnder :: second.reverseUnder :: tail} : Diagram).bracket := by
  have swap (a b : PortBracket.Crossing) : ({d with crossings := a :: b :: tail} : Diagram).bracket =
      ({d with crossings := b :: a :: tail} : Diagram).bracket :=
    Diagram.bracket_congr nodup (.refl _) (fun _ => Iff.rfl) (.swap _ _ _)
  calc
    _ = ({d with crossings := first.reverseUnder :: second :: tail} : Diagram).bracket :=
      (({d with crossings := second :: tail} : Diagram).reverseUnder_bracket first nodup).symm
    _ = ({d with crossings := second :: first.reverseUnder :: tail} : Diagram).bracket := swap _ _
    _ = ({d with crossings := second.reverseUnder :: first.reverseUnder :: tail} : Diagram).bracket :=
      (({d with crossings := first.reverseUnder :: tail} : Diagram).reverseUnder_bracket second nodup).symm
    _ = _ := swap _ _

private def BigonData.check (c : BigonData) (expanded reduced : Diagram) : Bool :=
  c.context.checkValid && decide reduced.vertices.Nodup &&
  c.boundary.ports.all c.context.vertices.contains &&
  !c.context.vertices.contains c.first.reverseUnder.bottomLeft &&
  !c.context.vertices.contains c.first.reverseUnder.bottomRight &&
  c.first.reverseUnder.bottomLeft != c.first.reverseUnder.bottomRight &&
  (c.turned expanded).checkValid && expanded.checkSameGraph (c.reordered expanded) &&
  (c.turned expanded).checkWireContraction c.inversePair.vertices c.project &&
  ((c.turned expanded).retractWires c.inversePair.vertices c.project).checkSameGraph c.inversePair &&
  reduced.checkSameGraph (addThroughWires c.context c.boundary)

private theorem BigonData.sound (c : BigonData) (expanded reduced : Diagram)
    (verified : c.check expanded reduced = true) : expanded.bracket = reduced.bracket := by
  simp only [BigonData.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, bne_iff_ne] at verified
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨context, nd⟩, ports⟩, left⟩, right⟩, apart⟩, valid⟩, perm⟩, contract⟩, retracted⟩, done⟩ :=
    verified
  have good := (c.turned expanded).valid_of_check valid
  have h := c.context.valid_of_check context
  have localNodup : c.inversePair.vertices.Nodup := by
    have left' : c.first.reverseUnder.bottomLeft ∉ c.context.vertices := by simpa using left
    have right' : c.first.reverseUnder.bottomRight ∉ c.context.vertices := by simpa using right
    simp [BigonData.inversePair, addInversePair, h.nodup, left', right', apart]
  calc
    _ = (c.reordered expanded).bracket := Diagram.checkSameGraph_sound (a := expanded) good.nodup perm
    _ = (c.turned expanded).bracket := reverseUnderPair_bracket expanded c.first c.second c.context.crossings good.nodup
    _ = ((c.turned expanded).retractWires c.inversePair.vertices c.project).bracket :=
      Diagram.checkWireContraction_sound _ _ _ good contract
    _ = c.inversePair.bracket := Diagram.checkSameGraph_sound localNodup retracted
    _ = (addThroughWires c.context c.boundary).bracket := addInversePair_bracket _ _ _ _ h ports
      (by simpa using left) (by simpa using right) apart
    _ = _ := (Diagram.checkSameGraph_sound nd done).symm

/-- Verify a bracket-preserving deletion of the two indicated crossings.
The comparison uses just port and wire checks and the local bigon identity. -/
def checkPortBigon (before after : Code) (first second : Nat) : Bool :=
  (bigonData before after first second).any fun c => c.check (portDiagram before) (portDiagram after)

theorem checkPortBigon_sound (before after : Code) (first second : Nat)
    (h : checkPortBigon before after first second = true) :
    (portDiagram before).bracket = (portDiagram after).bracket := by
  cases found : bigonData before after first second with
  | none => simp [checkPortBigon,found] at h
  | some c => exact c.sound _ _ (by simpa [checkPortBigon,found] using h)

/-- Compare the two ends of a sequence of consecutively numbered inverse
pairs. Each comparison uses two restrictions of the same code. -/
theorem nestedPortBigons_sound (g : Code) (first count : Nat)
    (checked : ∀ i < count, checkPortBigon (below g (first+2*i+2)) (below g (first+2*i))
      (first+2*i) (first+2*i+1) = true) :
    (portDiagram (below g (first+2*count))).bracket = (portDiagram (below g first)).bracket := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have last := checkPortBigon_sound _ _ _ _ (checked count (Nat.lt_succ_self _))
    rw [show first+2*count+2 = first+2*(count+1) by omega] at last
    exact last.trans (ih fun i hi => checked i (Nat.lt_succ_of_lt hi))

end Jones.GaussReidemeister
