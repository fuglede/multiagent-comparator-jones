import Proofs.BracketWireProjection

/-! Cancellation of two opposite crossings in a port diagram, with no
restriction on the crossings and connections outside the bigon. -/

namespace Jones.PortBracket

open ComponentGraph DirectedCutComponents SmoothingBlockReduction

private def firstCrossing (boundary : Crossing) (left right : Vertex) : Crossing :=
  ⟨boundary.topLeft,boundary.topRight,left,right,boundary.sign⟩

private def secondCrossing (boundary : Crossing) (left right : Vertex) : Crossing :=
  ⟨left,right,boundary.bottomLeft,boundary.bottomRight,boundary.sign.flip⟩

private def smoothing (c : Crossing) (cap : Bool) : List Edge :=
  if cap then c.capCup else c.through

private theorem smoothing_valid (vs : List Vertex) (c : Crossing) (inside : c.ports ⊆ vs) (cap : Bool) :
    validEdges vs (smoothing c cap) = true := by
  cases cap
  · exact (c.smoothings_valid vs inside).1
  · exact (c.smoothings_valid vs inside).2

private theorem pair_count (vs : List Vertex) (rest : List Edge) (boundary : Crossing)
    (left right : Vertex) (nodup : vs.Nodup) (ports : boundary.ports ⊆ vs)
    (leftFresh : left ∉ vs) (rightFresh : right ∉ vs) (apart : left ≠ right)
    (validRest : validEdges vs rest = true) (a b : Bool) :
    circleCount (left :: right :: vs)
        (smoothing (firstCrossing boundary left right) a ++
          smoothing (secondCrossing boundary left right) b ++ rest) =
      circleCount vs (smoothing boundary (a || b) ++ rest) + (if a && b then 1 else 0) := by
  have tl := ports (by simp [Crossing.ports] : boundary.topLeft ∈ boundary.ports)
  have tr := ports (by simp [Crossing.ports] : boundary.topRight ∈ boundary.ports)
  have bl := ports (by simp [Crossing.ports] : boundary.bottomLeft ∈ boundary.ports)
  have br := ports (by simp [Crossing.ports] : boundary.bottomRight ∈ boundary.ports)
  let source := left :: right :: vs
  let target := if a && b then vs ++ [right] else vs
  let top := smoothing (firstCrossing boundary left right) a
  let bottom := smoothing (secondCrossing boundary left right) b
  let edges := top ++ bottom ++ rest
  let survivors := smoothing boundary (a || b) ++ rest
  let l := if a && b then right else if a then boundary.bottomLeft else boundary.topLeft
  let r := if a && b then right else if a then boundary.bottomRight else boundary.topRight
  let project (v : Vertex) : Vertex := if v = left then l else if v = right then r else v
  have sourceNodup : source.Nodup := by simp [source, nodup, leftFresh, rightFresh, apart]
  have targetNodup : target.Nodup := by
    by_cases both : a && b
    · simp only [target, both, ↓reduceIte]
      refine List.nodup_append.mpr ⟨nodup,by simp,?_⟩
      intro x hx y hy same
      exact rightFresh ((same.trans (List.mem_singleton.mp hy)) ▸ hx)
    · simpa [target, both] using nodup
  have inSource : vs ⊆ source := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have inTarget : vs ⊆ target := by
    intro v h
    by_cases both : a && b <;> simp [target, both, h]
  have targetSub : target ⊆ source := by
    intro v h
    by_cases both : a && b
    · simp only [target, both, ↓reduceIte, List.mem_append, List.mem_singleton] at h
      rcases h with hv | rfl
      · exact inSource hv
      · simp [source]
    · simp only [target, both] at h
      exact inSource h
  have hTop : validEdges source top = true := by
    apply smoothing_valid
    simp [firstCrossing, Crossing.ports, source, tl, tr]
  have hBottom : validEdges source bottom = true := by
    apply smoothing_valid
    simp [secondCrossing, Crossing.ports, source, bl, br]
  have sourceValid : validEdges source edges = true := by
    have vRest : validEdges source rest = true := (validEdges_iff ..).mpr fun e he =>
      let h := (validEdges_iff ..).mp validRest e he
      ⟨inSource h.1,inSource h.2⟩
    simp only [edges, validEdges_append, hTop, hBottom, vRest, Bool.and_self]
  have survivorsValid : validEdges vs survivors = true := by
    simp only [survivors, validEdges_append, validRest, smoothing_valid vs boundary ports, Bool.and_self]
  have targetValid : validEdges target survivors = true := (validEdges_iff ..).mpr fun e he =>
    let h := (validEdges_iff ..).mp survivorsValid e he
    ⟨inTarget h.1,inTarget h.2⟩
  have fixed (v : Vertex) (h : v ∈ vs) : project v = v := by
    simp [project, show v ≠ left from fun eq => leftFresh (eq ▸ h),
      show v ≠ right from fun eq => rightFresh (eq ▸ h)]
  have pLeft : project left = l := by simp [project]
  have pRight : project right = r := by simp [project, Ne.symm apart]
  have fixTarget (v : Vertex) (h : v ∈ target) : project v = v := by
    by_cases both : a && b
    · simp only [target, both, ↓reduceIte, List.mem_append, List.mem_singleton] at h
      rcases h with hv | rfl
      · exact fixed _ hv
      · simp [pRight, r, both]
    · simp only [target, both] at h
      exact fixed _ h
  have inTargetLeft : l ∈ target := by cases a <;> cases b <;> simp [l, target, tl, bl]
  have inTargetRight : r ∈ target := by cases a <;> cases b <;> simp [r, target, tr, br]
  have maps (v : Vertex) (h : v ∈ source) : project v ∈ target := by
    simp only [source, List.mem_cons] at h
    rcases h with rfl | rfl | hv
    · simpa only [pLeft] using inTargetLeft
    · simpa only [pRight] using inTargetRight
    · rw [fixed v hv]
      exact inTarget hv
  have pathLeft : Connected edges left l := by
    cases a
    · apply Connected.symm
      exact .edge (by simp [edges, top, smoothing, firstCrossing, Crossing.through, l])
    · cases b
      · exact .edge (by simp [edges, bottom, smoothing, secondCrossing, Crossing.through, l])
      · exact .edge (by simp [edges, top, smoothing, firstCrossing, Crossing.capCup, l])
  have pathRight : Connected edges right r := by
    cases a
    · apply Connected.symm
      exact .edge (by simp [edges, top, smoothing, firstCrossing, Crossing.through, r])
    · cases b
      · exact .edge (by simp [edges, bottom, smoothing, secondCrossing, Crossing.through, r])
      · simpa [r] using Connected.refl (edges := edges) right
  have paths (v : Vertex) (h : v ∈ source) : Connected edges v (project v) := by
    simp only [source, List.mem_cons] at h
    rcases h with rfl | rfl | hv
    · rw [pLeft]
      exact pathLeft
    · rw [pRight]
      exact pathRight
    · rw [fixed v hv]
      exact .refl _
  have mapRest : rest.map (mapEdge project) = rest := by
    calc
      _ = rest.map id := by
        apply List.map_congr_left
        intro e he
        have endpoints := (validEdges_iff ..).mp validRest e he
        simp [mapEdge, fixed _ endpoints.1, fixed _ endpoints.2]
      _ = rest := List.map_id _
  have discard : (edges.map (mapEdge project)).filter (fun e => e.1 != e.2) =
      survivors.filter (fun e => e.1 != e.2) := by
    cases a <;> cases b <;>
      simp [edges, top, bottom, firstCrossing, secondCrossing, smoothing, l, r, survivors,
        Crossing.through, Crossing.capCup, List.filter_cons, mapRest,
        mapEdge, pLeft, pRight, fixed _ tl, fixed _ tr, fixed _ bl, fixed _ br]
  have mappedValid : ∀ e ∈ edges.map (mapEdge project), e.1 ∈ target ∧ e.2 ∈ target := by
    intro e he
    obtain ⟨old,hm,rfl⟩ := List.mem_map.mp he
    have endpoints := (validEdges_iff ..).mp sourceValid old hm
    exact ⟨maps _ endpoints.1,maps _ endpoints.2⟩
  have retracted := graphComponentCount_retract source target edges sourceNodup targetNodup
    ((validEdges_iff ..).mp sourceValid) project targetSub fixTarget maps paths
  rw [← graphComponentCount_filter_loops target _ targetNodup mappedValid, discard,
    graphComponentCount_filter_loops target _ targetNodup ((validEdges_iff ..).mp targetValid)] at retracted
  change circleCount source edges = circleCount vs survivors + (if a && b then 1 else 0)
  simp only [circleCount, sourceValid, survivorsValid, ↓reduceIte]
  rw [retracted]
  cases a <;> cases b <;> simp [target]
  unfold graphComponentCount
  rw [show singletons (vs ++ [right]) = singletons vs ++ singletons [right] by simp [singletons]]
  rw [fold_append_isolated]
  · simp [singletons]
  · intro e he
    have endpoints := (validEdges_iff ..).mp survivorsValid e he
    exact ⟨fun h => rightFresh ((List.mem_singleton.mp h) ▸ endpoints.1),
      fun h => rightFresh ((List.mem_singleton.mp h) ▸ endpoints.2)⟩

private theorem pair_weight (vs : List Vertex) (rest : List Edge) (boundary : Crossing)
    (left right : Vertex) (nodup : vs.Nodup) (ports : boundary.ports ⊆ vs)
    (leftFresh : left ∉ vs) (rightFresh : right ∉ vs) (apart : left ≠ right)
    (validRest : validEdges vs rest = true) (e : Int) :
    stateSum [firstCrossing boundary left right,secondCrossing boundary left right] (fun edges p =>
      loopPowerCoefficient (circleCount (left :: right :: vs) (edges ++ rest)-1) (e-p)) =
      loopPowerCoefficient (circleCount vs (boundary.through ++ rest)-1) e := by
  have count := pair_count vs rest boundary left right nodup ports leftFresh rightFresh apart validRest
  have tt := count false false
  have tc := count false true
  have ct := count true false
  have cc := count true true
  simp only [smoothing, Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, List.append_assoc] at tt tc ct cc
  let caps := circleCount vs (boundary.capCup ++ rest)
  have positive : 0 < caps := by
    have valid := smoothing_valid vs boundary ports true
    have allValid : validEdges vs (boundary.capCup ++ rest) = true := by
      simpa only [smoothing, ↓reduceIte, validEdges_append, validRest, Bool.and_true] using valid
    simp only [caps, circleCount, allValid, ↓reduceIte, graphComponentCount]
    have h := ports (by simp [Crossing.ports] : boundary.topLeft ∈ boundary.ports)
    have present := (fold_flatten_vertices vs (boundary.capCup ++ rest)).mem_iff.mpr h
    obtain ⟨c,hc,_⟩ := List.mem_flatten.mp present
    exact List.length_pos_of_mem hc
  have shift : caps+1-1 = (caps-1)+1 := by omega
  simp only [stateSum, List.append_nil, List.append_assoc, tt, tc, ct, cc]
  change _ + (loopPowerCoefficient (caps-1) _ + loopPowerCoefficient (caps+1-1) _) = _
  rw [shift, loopPowerCoefficient]
  cases h : boundary.sign <;>
    simp only [firstCrossing, secondCrossing, h, Sign.flip, Sign.exponent, Int.zero_add,
      Int.sub_zero, Int.reduceAdd, Int.reduceSub, Int.sub_neg, caps] <;> omega

/-- Put two inverse crossings on the four boundary ports with fresh
vertices in the middle. -/
def addInversePair (d : Diagram) (boundary : Crossing) (left right : Vertex) : Diagram :=
  ⟨left :: right :: d.vertices,d.wires,
    [firstCrossing boundary left right,secondCrossing boundary left right] ++ d.crossings⟩

/-- Join the boundary ports by two straight wires. -/
def addThroughWires (d : Diagram) (boundary : Crossing) : Diagram :=
  {d with wires := boundary.through ++ d.wires}

/-- Reidemeister II cancellation holds inside an arbitrary port diagram. -/
theorem addInversePair_bracket (d : Diagram) (boundary : Crossing) (left right : Vertex)
    (valid : d.Valid) (ports : boundary.ports ⊆ d.vertices)
    (leftFresh : left ∉ d.vertices) (rightFresh : right ∉ d.vertices) (apart : left ≠ right) :
    (addInversePair d boundary left right).bracket = (addThroughWires d boundary).bracket := by
  funext e
  unfold Diagram.bracket addInversePair addThroughWires
  dsimp only
  rw [stateSum_append, stateSum_interchange]
  apply stateSum_congr d.crossings d.vertices valid.ports
  intro edges exp validEdgesState
  have rest : validEdges d.vertices (edges ++ d.wires) = true := by
    rw [validEdges_append, validEdgesState, valid.wires, Bool.and_self]
  have reorder := circleCount_perm d.vertices valid.nodup
    ((List.perm_append_comm (l₁ := boundary.through) (l₂ := edges)).append_right d.wires)
  simp only [← List.append_assoc] at reorder ⊢
  rw [← reorder]
  have shift (p : Int) : e-(p+exp) = e-exp-p := by omega
  simp only [shift, List.append_assoc]
  exact pair_weight d.vertices (edges ++ d.wires) boundary left right valid.nodup ports
    leftFresh rightFresh apart rest (e-exp)

end Jones.PortBracket
