import Proofs.GaussWirePaths

/-! Symbolic bracket preservation for inserting an antiparallel bigon
between two distinct arcs of a cyclic Gauss code. -/

namespace Jones.GaussReidemeister

open PortBracket ComponentGraph

/-- In cyclic order, the overpass pair is followed by the first nonempty
interval, the underpass pair, and the second nonempty interval. -/
structure BigonExpansion where
  first : Nat
  second : Nat
  positive : Bool
  headA : Event
  tailA : Code
  headB : Event
  tailB : Code

namespace BigonExpansion

private def o₁ (x : BigonExpansion) : Event := ⟨x.first,true,x.positive⟩
private def o₂ (x : BigonExpansion) : Event := ⟨x.second,true,!x.positive⟩
private def u₁ (x : BigonExpansion) : Event := ⟨x.first,false,x.positive⟩
private def u₂ (x : BigonExpansion) : Event := ⟨x.second,false,!x.positive⟩
private def endA (x : BigonExpansion) : Event := x.tailA.getLastD x.headA
private def endB (x : BigonExpansion) : Event := x.tailB.getLastD x.headB
private def pathA (x : BigonExpansion) : List Edge := visitPath x.headA x.tailA
private def pathB (x : BigonExpansion) : List Edge := visitPath x.headB x.tailB

def reduced (x : BigonExpansion) : Code := (x.headA :: x.tailA) ++ (x.headB :: x.tailB)

def expanded (x : BigonExpansion) : Code :=
  x.o₁ :: x.o₂ :: ((x.headA :: x.tailA) ++ x.u₂ :: x.u₁ :: x.headB :: x.tailB)

private def context (x : BigonExpansion) : Diagram :=
  {portDiagram x.reduced with wires := x.pathA ++ x.pathB}

private def boundary (x : BigonExpansion) : PortBracket.Crossing :=
  if x.positive then ⟨x.endB.leave,x.headB.enter,x.headA.enter,x.endA.leave,.negative⟩
  else ⟨x.headB.enter,x.endB.leave,x.endA.leave,x.headA.enter,.positive⟩

private def leftMiddle (x : BigonExpansion) : Vertex := if x.positive then x.u₁.enter else x.o₁.leave
private def rightMiddle (x : BigonExpansion) : Vertex := if x.positive then x.o₁.leave else x.u₁.enter

private def turned (x : BigonExpansion) : Diagram := {portDiagram x.expanded with
  crossings := (overCrossing x.o₁).reverseUnder :: (overCrossing x.o₂).reverseUnder :: x.context.crossings}

private def target (x : BigonExpansion) : Diagram :=
  addInversePair x.context x.boundary x.leftMiddle x.rightMiddle

private def project (x : BigonExpansion) (v : Vertex) : Vertex :=
  if v.1 == x.first then
    match v.2 with
    | 0 => x.endB.leave
    | 3 => x.headB.enter
    | _ => v
  else if v.1 == x.second then
    match v.2 with
    | 0 => x.o₁.leave
    | 1 => x.headA.enter
    | 2 => x.endA.leave
    | 3 => x.u₁.enter
    | _ => v
  else v

private theorem old_wires (x : BigonExpansion) : (portDiagram x.reduced).wires =
    (x.pathA ++ [visitWire x.endA x.headB]) ++ (x.pathB ++ [visitWire x.endB x.headA]) :=
  portDiagram_wires_two ..

private theorem new_wires (x : BigonExpansion) : (portDiagram x.expanded).wires =
    [visitWire x.o₁ x.o₂, visitWire x.o₂ x.headA] ++ x.pathA ++
      [visitWire x.endA x.u₂, visitWire x.u₂ x.u₁, visitWire x.u₁ x.headB] ++
      x.pathB ++ [visitWire x.endB x.o₁] := by
  simp only [expanded, portDiagram_wires_cons, List.cons_append, List.append_assoc, visitPath]
  rw [visitPath_append]
  simp only [visitPath]
  rw [visitPath_append]
  simp [visitPath, pathA, pathB, endA, endB]

private theorem new_crossings (x : BigonExpansion) : (portDiagram x.expanded).crossings =
    overCrossing x.o₁ :: overCrossing x.o₂ :: x.context.crossings := by
  simp [portDiagram, expanded, context, reduced, o₁, o₂, u₁, u₂, List.filter_cons]

private theorem new_vertices (x : BigonExpansion) (v : Vertex) :
    v ∈ (portDiagram x.expanded).vertices ↔ v ∈ x.context.vertices ∨
      v ∈ [x.o₁.enter,x.o₁.leave,x.o₂.enter,x.o₂.leave,x.u₂.enter,x.u₂.leave,x.u₁.enter,x.u₁.leave] := by
  simp [portDiagram, expanded, context, reduced, or_assoc, or_left_comm, or_comm]

private theorem context_valid (x : BigonExpansion) (old : (portDiagram x.reduced).Valid) : x.context.Valid := by
  refine ⟨old.nodup,?_,old.ports⟩
  rw [validEdges_iff]
  intro e he
  exact (validEdges_iff ..).mp old.wires e (by
    rw [old_wires, List.mem_append, List.mem_append, List.mem_append]
    rcases List.mem_append.mp he with h | h
    · exact .inl (.inl h)
    · exact .inr (.inl h))

private theorem old_port_labels (x : BigonExpansion)
    (fresh : ∀ e ∈ x.reduced, e.crossing ≠ x.first ∧ e.crossing ≠ x.second)
    (v : Vertex) (hv : v ∈ x.context.vertices) : v.1 ≠ x.first ∧ v.1 ≠ x.second := by
  obtain ⟨e,he,hv⟩ := List.mem_flatMap.mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact fresh _ he

private theorem fixed_old (x : BigonExpansion)
    (fresh : ∀ e ∈ x.reduced, e.crossing ≠ x.first ∧ e.crossing ≠ x.second)
    (v : Vertex) (hv : v ∈ x.context.vertices) : x.project v = v := by
  have h := x.old_port_labels fresh v hv
  simp [project,h.1,h.2]

private theorem outside_ports (x : BigonExpansion) :
    x.endA.leave ∈ x.context.vertices ∧ x.endB.leave ∈ x.context.vertices ∧
      x.headA.enter ∈ x.context.vertices ∧ x.headB.enter ∈ x.context.vertices := by
  have headA : x.headA ∈ x.reduced := by simp [reduced]
  have headB : x.headB ∈ x.reduced := by simp [reduced]
  have endA : x.endA ∈ x.reduced := List.mem_append_left _ List.getLastD_mem_cons
  have endB : x.endB ∈ x.reduced := List.mem_append_right _ List.getLastD_mem_cons
  exact ⟨List.mem_flatMap.mpr ⟨_,endA,by simp⟩,List.mem_flatMap.mpr ⟨_,endB,by simp⟩,
    List.mem_flatMap.mpr ⟨_,headA,by simp⟩,List.mem_flatMap.mpr ⟨_,headB,by simp⟩⟩

private theorem boundaries (x : BigonExpansion) : x.boundary.ports ⊆ x.context.vertices := by
  obtain ⟨al,bl,ae,be⟩ := x.outside_ports
  intro v hv
  cases h : x.positive <;> simp [boundary,h,Crossing.ports] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl <;> assumption

private theorem middle_perm (x : BigonExpansion) : x.target.vertices.Perm
    (x.o₁.leave :: x.u₁.enter :: x.context.vertices) := by
  cases h : x.positive
  · simp [target, addInversePair, leftMiddle, rightMiddle, h]
  · simpa [target, addInversePair, leftMiddle, rightMiddle, h] using
      (List.Perm.swap x.o₁.leave x.u₁.enter x.context.vertices)

private theorem collapsed_ports (x : BigonExpansion) (different : x.first ≠ x.second) :
    x.project x.o₁.enter = x.endB.leave ∧ x.project x.o₁.leave = x.o₁.leave ∧
      x.project x.o₂.enter = x.o₁.leave ∧ x.project x.o₂.leave = x.headA.enter ∧
      x.project x.u₂.enter = x.endA.leave ∧ x.project x.u₂.leave = x.u₁.enter ∧
      x.project x.u₁.enter = x.u₁.enter ∧ x.project x.u₁.leave = x.headB.enter := by
  simp [project,o₁,o₂,u₁,u₂,Event.enter,Event.leave,Ne.symm different]

private theorem turned_valid (x : BigonExpansion) (new : (portDiagram x.expanded).Valid) : x.turned.Valid := by
  refine ⟨new.nodup,new.wires,?_⟩
  intro c hc
  simp only [turned, List.mem_cons] at hc
  have oldPorts (d : PortBracket.Crossing) (hd : d ∈ x.context.crossings) := new.ports d (by simp [new_crossings,hd])
  rcases hc with rfl | rfl | hc
  · intro v hv
    exact new.ports (overCrossing x.o₁) (by simp [new_crossings]) ((overCrossing x.o₁).reverseUnder_ports hv)
  · intro v hv
    exact new.ports (overCrossing x.o₂) (by simp [new_crossings]) ((overCrossing x.o₂).reverseUnder_ports hv)
  · exact oldPorts c hc

private theorem old_path_loop_free (a : Event) (u : Code) (e : Edge) (h : e ∈ visitPath a u) : e.1 ≠ e.2 := by
  induction u generalizing a with
  | nil => simp [visitPath] at h
  | cons b tail ih =>
    rcases List.mem_cons.mp h with rfl | h
    · intro same
      have bad := congrArg Prod.snd same
      cases x : a.over <;> cases y : b.over <;> simp [visitWire, Event.enter, Event.leave, x, y] at bad
    · exact ih b h

private theorem retraction_bracket (x : BigonExpansion) (different : x.first ≠ x.second)
    (fresh : ∀ e ∈ x.reduced, e.crossing ≠ x.first ∧ e.crossing ≠ x.second)
    (old : (portDiagram x.reduced).Valid) (new : (portDiagram x.expanded).Valid) :
    x.turned.bracket = x.target.bracket := by
  have vc := x.context_valid old
  have vn := x.turned_valid new
  have leftNot : x.o₁.leave ∉ x.context.vertices := fun h => (x.old_port_labels fresh _ h).1 rfl
  have rightNot : x.u₁.enter ∉ x.context.vertices := fun h => (x.old_port_labels fresh _ h).1 rfl
  have nd : x.target.vertices.Nodup := x.middle_perm.nodup_iff.mpr (by
    have ne : x.o₁.leave ≠ x.u₁.enter := by simp [o₁,u₁,Event.enter,Event.leave]
    simp [leftNot,rightNot,vc.nodup,ne])
  have covers (v : Vertex) : v ∈ x.target.vertices ↔
      v = x.o₁.leave ∨ v = x.u₁.enter ∨ v ∈ x.context.vertices := by
    simpa only [List.mem_cons] using x.middle_perm.mem_iff (a := v)
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := x.collapsed_ports different
  obtain ⟨al,bl,ae,be⟩ := x.outside_ports
  have sub : x.target.vertices ⊆ x.turned.vertices := by
    intro v hv
    rw [covers] at hv
    change v ∈ (portDiagram x.expanded).vertices
    rw [new_vertices]
    rcases hv with rfl | rfl | hv <;> simp [*]
  have fix : ∀ v ∈ x.target.vertices, x.project v = v := by
    intro v hv
    rw [covers] at hv
    rcases hv with rfl | rfl | hv
    · exact p2
    · exact p7
    · exact x.fixed_old fresh v hv
  have maps : ∀ v ∈ x.turned.vertices, x.project v ∈ x.target.vertices := by
    intro v hv
    change v ∈ (portDiagram x.expanded).vertices at hv
    rw [new_vertices] at hv
    rw [covers]
    rcases hv with oldV | inner
    · exact .inr (.inr (by simpa only [x.fixed_old fresh v oldV] using oldV))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inner
      rcases inner with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [p1,p2,p3,p4,p5,p6,p7,p8,al,bl,ae,be]
  have paths : ∀ v ∈ x.turned.vertices, Connected x.turned.wires v (x.project v) := by
    intro v hv
    change v ∈ (portDiagram x.expanded).vertices at hv
    rw [new_vertices] at hv
    rcases hv with oldV | inner
    · rw [x.fixed_old fresh v oldV]; exact .refl _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inner
      rcases inner with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [p1]; exact (Connected.edge (by simp [turned,new_wires,visitWire])).symm
      · rw [p2]; exact .refl _
      · rw [p3]; exact (Connected.edge (by simp [turned,new_wires,visitWire])).symm
      · rw [p4]; exact .edge (by simp [turned,new_wires,visitWire])
      · rw [p5]; exact (Connected.edge (by simp [turned,new_wires,visitWire])).symm
      · rw [p6]; exact .edge (by simp [turned,new_wires,visitWire])
      · rw [p7]; exact .refl _
      · rw [p8]; exact .edge (by simp [turned,new_wires,visitWire])
  have outsideMap (path : List Edge) (sub : path ⊆ x.context.wires) : path.map (mapEdge x.project) = path := by
    have same : path.map (mapEdge x.project) = path.map id := List.map_congr_left fun e he => by
      have ends := (validEdges_iff ..).mp vc.wires e (sub he)
      simp [mapEdge,x.fixed_old fresh _ ends.1,x.fixed_old fresh _ ends.2]
    simpa using same
  have pathA := outsideMap x.pathA (fun e h => List.mem_append_left _ h)
  have pathB := outsideMap x.pathB (fun e h => List.mem_append_right _ h)
  have loopFreeA : x.pathA.filter (fun e => e.1 != e.2) = x.pathA :=
    List.filter_eq_self.mpr (fun e he => bne_iff_ne.mpr (old_path_loop_free _ _ _ he))
  have loopFreeB : x.pathB.filter (fun e => e.1 != e.2) = x.pathB :=
    List.filter_eq_self.mpr (fun e he => bne_iff_ne.mpr (old_path_loop_free _ _ _ he))
  have sameWires : (x.turned.retractWires x.target.vertices x.project).wires = x.target.wires := by
    change (((portDiagram x.expanded).wires.map (mapEdge x.project)).filter (fun e => e.1 != e.2)) =
      x.context.wires
    rw [new_wires]
    simp [context, List.map_append, List.filter_append, visitWire, mapEdge,
      pathA,pathB,loopFreeA,loopFreeB,p1,p2,p3,p4,p5,p6,p7,p8,
      x.fixed_old fresh _ al,x.fixed_old fresh _ bl,x.fixed_old fresh _ ae,x.fixed_old fresh _ be]
  have oldCrossings : x.context.crossings.map (Crossing.map x.project) = x.context.crossings := by
    have same : x.context.crossings.map (Crossing.map x.project) = x.context.crossings.map id :=
      List.map_congr_left fun c hc => by
        have h := vc.ports c hc
        simp [Crossing.map,x.fixed_old fresh _ (h (by simp [Crossing.ports] : c.topLeft ∈ c.ports)),
          x.fixed_old fresh _ (h (by simp [Crossing.ports] : c.topRight ∈ c.ports)),
          x.fixed_old fresh _ (h (by simp [Crossing.ports] : c.bottomLeft ∈ c.ports)),
          x.fixed_old fresh _ (h (by simp [Crossing.ports] : c.bottomRight ∈ c.ports))]
    simpa using same
  have sameCrossings : (x.turned.retractWires x.target.vertices x.project).crossings = x.target.crossings := by
    change (Crossing.map x.project (overCrossing x.o₁).reverseUnder ::
      Crossing.map x.project (overCrossing x.o₂).reverseUnder ::
        x.context.crossings.map (Crossing.map x.project)) = x.target.crossings
    rw [oldCrossings]
    cases h : x.positive <;>
      simp only [Crossing.map, overCrossing, o₁, o₂, u₁, u₂, h, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at p1 p2 p3 p4 p5 p6 p7 p8 ⊢ <;>
      simp [Crossing.reverseUnder, Crossing.quarterTurn, Crossing.inverseQuarterTurn, Sign.flip,
        target, addInversePair, boundary,leftMiddle,rightMiddle,h,o₁,u₁,
        p1,p2,p3,p4,p5,p6,p7,p8] <;> exact ⟨rfl,rfl⟩
  have same : x.turned.retractWires x.target.vertices x.project = x.target := by
    have sameVertices : (x.turned.retractWires x.target.vertices x.project).vertices = x.target.vertices := rfl
    cases h : x.turned.retractWires x.target.vertices x.project
    cases k : x.target
    rw [h,k] at sameVertices sameWires sameCrossings
    cases sameVertices; cases sameWires; cases sameCrossings; rfl
  rw [← same]
  exact x.turned.retractWires_bracket _ _ vn nd sub fix maps paths

private theorem through_bracket (x : BigonExpansion) (old : (portDiagram x.reduced).Valid) :
    (addThroughWires x.context x.boundary).bracket = (portDiagram x.reduced).bracket := by
  apply Diagram.bracket_congr (a := addThroughWires x.context x.boundary)
    (b := portDiagram x.reduced) old.nodup (.refl _) _ (.refl _)
  rintro ⟨v,w⟩
  change undirected (x.boundary.through ++ x.context.wires) (v,w) ↔
    undirected (portDiagram x.reduced).wires (v,w)
  rw [old_wires]
  cases h : x.positive <;>
    simp [boundary,h,Crossing.through,context,undirected,visitWire,Prod.mk.injEq,
      and_comm, or_assoc, or_left_comm, or_comm]

/-- In both traversal directions the two intervening portions of the old
diagram are arbitrary. Only the two fresh crossing labels are removed. -/
theorem bracket_eq (x : BigonExpansion) (different : x.first ≠ x.second)
    (fresh : ∀ e ∈ x.reduced, e.crossing ≠ x.first ∧ e.crossing ≠ x.second)
    (old : (portDiagram x.reduced).Valid) (new : (portDiagram x.expanded).Valid) :
    (portDiagram x.expanded).bracket = (portDiagram x.reduced).bracket := by
  have left : x.leftMiddle ∉ x.context.vertices := by
    have id : x.leftMiddle.1 = x.first := by cases h : x.positive <;> simp [leftMiddle,h,o₁,u₁,Event.enter,Event.leave]
    exact fun mem => (x.old_port_labels fresh _ mem).1 id
  have right : x.rightMiddle ∉ x.context.vertices := by
    have id : x.rightMiddle.1 = x.first := by cases h : x.positive <;> simp [rightMiddle,h,o₁,u₁,Event.enter,Event.leave]
    exact fun mem => (x.old_port_labels fresh _ mem).1 id
  have apart : x.leftMiddle ≠ x.rightMiddle := by
    cases h : x.positive <;> simp [leftMiddle,rightMiddle,h,o₁,u₁,Event.enter,Event.leave]
  calc
    _ = x.turned.bracket := by
      have h := reverseUnderPair_bracket (portDiagram x.expanded) (overCrossing x.o₁) (overCrossing x.o₂)
        x.context.crossings new.nodup
      rw [← x.new_crossings] at h
      have unchanged : ({portDiagram x.expanded with crossings := (portDiagram x.expanded).crossings} : Diagram) =
          portDiagram x.expanded := by cases portDiagram x.expanded; rfl
      rw [unchanged] at h
      exact h
    _ = x.target.bracket := x.retraction_bracket different fresh old new
    _ = (addThroughWires x.context x.boundary).bracket :=
      addInversePair_bracket _ _ _ _ (x.context_valid old) x.boundaries left right apart
    _ = _ := x.through_bracket old

end BigonExpansion

end Jones.GaussReidemeister
