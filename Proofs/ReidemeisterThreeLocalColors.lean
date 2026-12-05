import Proofs.ReidemeisterThreeSmoothing
import Proofs.CutLabels

/-! A local saddle preserves colors exactly when its boundary colors
agree and the extra circle, when present, has the incident color. -/

namespace Jones.ReidemeisterThreeSmoothing

open SmoothingBlockReduction ComponentGraph ResolutionComponents
open CutPermutation (Coloring)

/-- The twelve edges of a three-crossing resolution cube. -/
inductive Arrow where
  | noneFirst | noneMiddle | noneLast
  | firstFirstMiddle | middleFirstMiddle | middleMiddleLast | lastMiddleLast
  | firstOuter | lastOuter | firstMiddleAll | outerAll | middleLastAll
  deriving DecidableEq

abbrev Arrow.source : Arrow → Sector
  | .noneFirst | .noneMiddle | .noneLast => .none
  | .firstFirstMiddle | .firstOuter => .first
  | .middleFirstMiddle | .middleMiddleLast => .middle
  | .lastMiddleLast | .lastOuter => .last
  | .firstMiddleAll => .firstMiddle
  | .outerAll => .outer
  | .middleLastAll => .middleLast

abbrev Arrow.target : Arrow → Sector
  | .noneFirst => .first
  | .noneMiddle => .middle
  | .noneLast => .last
  | .firstFirstMiddle | .middleFirstMiddle => .firstMiddle
  | .middleMiddleLast | .lastMiddleLast => .middleLast
  | .firstOuter | .lastOuter => .outer
  | .firstMiddleAll | .outerAll | .middleLastAll => .all

abbrev marker : Vertex := (0,3)

/-- Locate a vertex of the independent circle in the outer sector. -/
def circleVertex (side : Side) : Vertex := (1,(firstGap side).val)

/-- Boundary position in the component incident to the circle saddle. -/
def Arrow.tie (side : Side) : Arrow → Option Vertex
  | .firstOuter => some (1,(firstGap side).val)
  | .lastOuter => some (0,(firstGap side).val)
  | .outerAll => some (0,if side = .aba then 2 else 0)
  | _ => none

private def Arrow.ordinary (a : Arrow) : Sector := if a.target = .outer then a.source else a.target

private def carrier : List Vertex := closedVertices 2 1 ++ [marker]

/-- Read a boundary vertex at the corresponding top or bottom row. -/
def liftBoundary (p : Vertex) : Vertex := (if p.1 = 0 then 0 else 3,p.2)

private def liftPoint (side : Side) (p : Vertex) : Vertex := if p = marker then circleVertex side else liftBoundary p

private def joint (side : Side) (a : Arrow) : List Edge :=
  diagram (shape side a.source) ++ diagram (shape side a.target) ++ ((a.tie side).toList.map fun p => (marker,p))

private def checkJoint (side : Side) (a : Arrow) : Bool :=
  (closedVertices 2 3).all fun p => connectedCheck carrier (joint side a)
    ((localReduction side a.source).project p) ((localReduction side a.target).project p)

private theorem checked_joint (side : Side) (a : Arrow) : checkJoint side a = true := by
  cases side <;> cases a <;> decide +kernel

private theorem checked_tie (side : Side) (a : Arrow) :
    ((a.tie side).toList.all fun p => connectedCheck carrier (diagram (shape side a.ordinary))
      ((localReduction side a.ordinary).project (circleVertex side)) p) = true := by
  cases side <;> cases a <;> decide +kernel

theorem circle_projects (side : Side) : (localReduction side .outer).project (circleVertex side) = marker := by
  cases side <;> decide +kernel

private theorem marker_outside : marker ∉ closedVertices 2 1 := by decide

private theorem carrier_nodup : carrier.Nodup := by decide

private theorem liftBoundary_mem {p : Vertex} (hp : p ∈ closedVertices 2 1) : liftBoundary p ∈ closedVertices 2 3 := by
  obtain ⟨_,col⟩ := mem_closedVertices.mp hp
  refine mem_closedVertices.mpr ⟨?_,col⟩
  change (if p.1 = 0 then 0 else 3) ≤ 3
  split <;> decide

theorem circleVertex_mem (side : Side) : circleVertex side ∈ closedVertices 2 3 := by
  cases side <;> decide

private theorem liftPoint_boundary (side : Side) {p : Vertex} (hp : p ∈ closedVertices 2 1) :
    liftPoint side p = liftBoundary p := by
  simp [liftPoint, show p ≠ marker from fun h => marker_outside (h ▸ hp)]

private theorem project_in_carrier (side : Side) (s : Sector) {p : Vertex} (hp : p ∈ closedVertices 2 3) :
    (localReduction side s).project p ∈ carrier := by
  have h := (localReduction side s).vertices p hp
  have subset : circleVertices 2 (circles s) ⊆ [marker] := by cases s <;> simp [circles, circleVertices]
  exact (List.mem_append.mp h).elim (List.mem_append_left _) (fun hm => List.mem_append_right _ (subset hm))

private theorem project_marker_sector (side : Side) (s : Sector) {p : Vertex} (hp : p ∈ closedVertices 2 3)
    (projects : (localReduction side s).project p = marker) : s = .outer := by
  have h := (localReduction side s).vertices p hp
  rw [projects] at h
  cases s <;> simp [circles, circleVertices, marker_outside] at h ⊢

private theorem project_lift_point (side : Side) (s : Sector) {p : Vertex}
    (hp : p ∈ closedVertices 2 1 ++ circleVertices 2 (circles s)) :
    (localReduction side s).project (liftPoint side p) = p := by
  rcases List.mem_append.mp hp with ordinary | markerMember
  · rw [liftPoint_boundary side ordinary]
    rcases p with ⟨r,c⟩
    obtain ⟨row,col⟩ := mem_closedVertices.mp ordinary
    have rows : r = 0 ∨ r = 1 := by change r ≤ 1 at row; omega
    rcases rows with rfl | rfl
    · exact (localReduction side s).top c col
    · exact (localReduction side s).bottom c col
  · cases s <;> simp [circles,circleVertices] at markerMember
    subst p
    simpa [liftPoint] using circle_projects side

private theorem liftPoint_mem (side : Side) (s : Sector) {p : Vertex}
    (hp : p ∈ closedVertices 2 1 ++ circleVertices 2 (circles s)) : liftPoint side p ∈ closedVertices 2 3 := by
  rcases List.mem_append.mp hp with ordinary | markerMember
  · rw [liftPoint_boundary side ordinary]
    exact liftBoundary_mem ordinary
  · cases s <;> simp [circles,circleVertices] at markerMember
    subst p
    simpa [liftPoint] using circleVertex_mem side

private theorem color_at_project (side : Side) (s : Sector) {u : Vertex → Bool}
    (color : Coloring (openEdges 0 (smallRows side s)) u) {p : Vertex} (hp : p ∈ closedVertices 2 3) :
    u p = u (liftPoint side ((localReduction side s).project p)) := by
  have selected := (localReduction side s).vertices p hp
  exact color ((localReduction side s).fiber p hp _ (liftPoint_mem side s selected)
    (project_lift_point side s selected).symm)

private theorem color_projected (side : Side) (s : Sector) {u : Vertex → Bool}
    (color : Coloring (openEdges 0 (smallRows side s)) u) :
    Coloring (diagram (shape side s)) (u ∘ liftPoint side) := by
  intro x y path
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | @edge x y he =>
    obtain ⟨v,hv,w,hw,eqv,eqw,conn⟩ := (localReduction side s).lifts _ he
    have colorv := color_at_project side s color hv
    have colorw := color_at_project side s color hw
    change (localReduction side s).project v = x at eqv
    change (localReduction side s).project w = y at eqw
    rw [eqv] at colorv
    rw [eqw] at colorw
    exact colorv.symm.trans ((color conn).trans colorw)

private theorem tie_in_boundary (side : Side) (a : Arrow) {p : Vertex} (hp : p ∈ (a.tie side).toList) :
    p ∈ closedVertices 2 1 := by
  cases side <;> cases a <;> simp [Arrow.tie] at hp <;> (subst p; decide)

private theorem diagram_edge_grid (side : Side) (s : Sector) (e : Edge) (he : e ∈ diagram (shape side s)) :
    e.1 ∈ closedVertices 2 1 ∧ e.2 ∈ closedVertices 2 1 := (localReduction side s).diagram_valid e he

private theorem joint_valid (side : Side) (a : Arrow) (e : Edge) (he : e ∈ joint side a) :
    e.1 ∈ carrier ∧ e.2 ∈ carrier := by
  rcases List.mem_append.mp he with basic | bridge
  · have grid := (List.mem_append.mp basic).elim (diagram_edge_grid side a.source e) (diagram_edge_grid side a.target e)
    exact ⟨List.mem_append_left _ grid.1,List.mem_append_left _ grid.2⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp bridge
    exact ⟨List.mem_append_right _ List.mem_cons_self,List.mem_append_left _ (tie_in_boundary side a hq)⟩

private theorem joint_path (side : Side) (a : Arrow) {p : Vertex} (hp : p ∈ closedVertices 2 3) :
    Connected (joint side a) ((localReduction side a.source).project p) ((localReduction side a.target).project p) :=
  (connectedCheck_spec _ _ carrier_nodup (joint_valid side a) (project_in_carrier side a.source hp)).mp
    (List.all_eq_true.mp (checked_joint side a) p hp)

private theorem tie_path (side : Side) (a : Arrow) {p : Vertex} (hp : p ∈ (a.tie side).toList) :
    Connected (diagram (shape side a.ordinary)) ((localReduction side a.ordinary).project (circleVertex side)) p := by
  have valid (e : Edge) (he : e ∈ diagram (shape side a.ordinary)) : e.1 ∈ carrier ∧ e.2 ∈ carrier :=
    let h := diagram_edge_grid side a.ordinary e he
    ⟨List.mem_append_left _ h.1,List.mem_append_left _ h.2⟩
  exact (connectedCheck_spec _ _ carrier_nodup valid (project_in_carrier side a.ordinary (circleVertex_mem side))).mp
    (List.all_eq_true.mp (checked_tie side a) p hp)

/-- Read the circle color on whichever side of the saddle has the circle. -/
def circleSideColor (side : Side) (a : Arrow) (u v : Vertex → Bool) : Bool :=
  if a.target = .outer then v (circleVertex side) else u (circleVertex side)

private def jointColor (side : Side) (a : Arrow) (u v : Vertex → Bool) (x : Vertex) : Bool :=
  if x = marker then circleSideColor side a u v else u (liftBoundary x)

private theorem jointColor_top (side : Side) (a : Arrow) (u v : Vertex → Bool) {x : Vertex}
    (hx : x ∈ closedVertices 2 1) : jointColor side a u v x = u (liftBoundary x) := by
  simp [jointColor, show x ≠ marker from fun h => marker_outside (h ▸ hx)]

private theorem source_not_target_outer (a : Arrow) (left : a.source = .outer) : a.target ≠ .outer := by
  cases a <;> simp [Arrow.source, Arrow.target] at left ⊢

private theorem jointColor_source (side : Side) (a : Arrow) {u v : Vertex → Bool} {x : Vertex}
    (hx : x ∈ closedVertices 2 3) : jointColor side a u v ((localReduction side a.source).project x) =
      u (liftPoint side ((localReduction side a.source).project x)) := by
  rcases List.mem_append.mp (project_in_carrier side a.source hx) with grid | h
  · rw [jointColor_top _ _ _ _ grid, liftPoint_boundary _ grid]
  · have m := List.mem_singleton.mp h
    have source := project_marker_sector side a.source hx m
    simp [m,jointColor,liftPoint,circleSideColor,source_not_target_outer a source]

private theorem jointColor_target (side : Side) (a : Arrow) {u v : Vertex → Bool} {x : Vertex}
    (agree : ∀ p ∈ closedVertices 2 1, u (liftBoundary p) = v (liftBoundary p))
    (hx : x ∈ closedVertices 2 3) : jointColor side a u v ((localReduction side a.target).project x) =
      v (liftPoint side ((localReduction side a.target).project x)) := by
  rcases List.mem_append.mp (project_in_carrier side a.target hx) with grid | h
  · rw [jointColor_top _ _ _ _ grid, liftPoint_boundary _ grid, agree _ grid]
  · have m := List.mem_singleton.mp h
    have target := project_marker_sector side a.target hx m
    simp [m,jointColor,liftPoint,circleSideColor,target]

/-- Exact idempotent saddle test on all vertices of the three-strand block. -/
theorem localColor_agreement (side : Side) (a : Arrow) {u v : Vertex → Bool}
    (cu : Coloring (openEdges 0 (smallRows side a.source)) u)
    (cv : Coloring (openEdges 0 (smallRows side a.target)) v) :
    (∀ x ∈ closedVertices 2 3, u x = v x) ↔
      (∀ p ∈ closedVertices 2 1, u (liftBoundary p) = v (liftBoundary p)) ∧
        (∀ p ∈ (a.tie side).toList, circleSideColor side a u v = u (liftBoundary p)) := by
  constructor
  · intro equality
    have bd (p : Vertex) (hp : p ∈ closedVertices 2 1) := equality _ (liftBoundary_mem hp)
    refine ⟨bd,fun p hp => ?_⟩
    have tie := tie_path side a hp
    have px := circleVertex_mem side
    have po := liftPoint_boundary side (tie_in_boundary side a hp)
    have same := equality _ px
    by_cases tgt : a.target = .outer
    · have h : Connected (diagram (shape side a.source)) ((localReduction side a.source).project (circleVertex side)) p := by
        have ordinary : a.ordinary = a.source := by simp [Arrow.ordinary,tgt]
        exact (congrArg (fun s => Connected (diagram (shape side s)) ((localReduction side s).project (circleVertex side)) p)
          ordinary).mp tie
      have out : u (liftPoint side ((localReduction side a.source).project (circleVertex side))) = u (liftPoint side p) :=
        color_projected side a.source cu h
      rw [po] at out
      simp only [circleSideColor, tgt, ↓reduceIte]
      exact same.symm.trans ((color_at_project side a.source cu px).trans out)
    · have h : Connected (diagram (shape side a.target)) ((localReduction side a.target).project (circleVertex side)) p := by
        have ordinary : a.ordinary = a.target := by simp [Arrow.ordinary,tgt]
        exact (congrArg (fun s => Connected (diagram (shape side s)) ((localReduction side s).project (circleVertex side)) p)
          ordinary).mp tie
      have out : v (liftPoint side ((localReduction side a.target).project (circleVertex side))) = v (liftPoint side p) :=
        color_projected side a.target cv h
      rw [po] at out
      simp only [circleSideColor, tgt, ↓reduceIte]
      exact same.trans ((color_at_project side a.target cv px).trans (out.trans (bd p (tie_in_boundary side a hp)).symm))
  · rintro ⟨agree,extra⟩ x hx
    have valid : Coloring (joint side a) (jointColor side a u v) := by
      intro p q conn
      induction conn with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ left right => exact left.trans right
      | @edge p q he =>
        rcases List.mem_append.mp he with inside | bridge
        · rcases List.mem_append.mp inside with left | right
          · obtain ⟨gp,gq⟩ := diagram_edge_grid side a.source _ left
            rw [jointColor_top _ _ _ _ gp, jointColor_top _ _ _ _ gq, ← liftPoint_boundary side gp, ← liftPoint_boundary side gq]
            exact color_projected side a.source cu (.edge left)
          · obtain ⟨gp,gq⟩ := diagram_edge_grid side a.target _ right
            rw [jointColor_top _ _ _ _ gp, jointColor_top _ _ _ _ gq, agree _ gp, agree _ gq,
              ← liftPoint_boundary side gp, ← liftPoint_boundary side gq]
            exact color_projected side a.target cv (.edge right)
        · obtain ⟨b,hb,eq⟩ := List.mem_map.mp bridge
          have pMarker := congrArg Prod.fst eq
          have qTie := congrArg Prod.snd eq
          change marker = p at pMarker
          change b = q at qTie
          subst p q
          rw [jointColor_top _ _ _ _ (tie_in_boundary side a hb)]
          simpa [jointColor] using extra b hb
    have equality := valid (joint_path side a hx)
    rw [jointColor_source side a hx, jointColor_target side a agree hx] at equality
    exact (color_at_project side a.source cu hx).trans (equality.trans (color_at_project side a.target cv hx).symm)

end Jones.ReidemeisterThreeSmoothing
