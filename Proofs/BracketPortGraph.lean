import Proofs.BracketStateSum
import Proofs.SmoothingBlockReduction

/-! The bracket state sum on crossing ports and fixed wires. The braid
specialization uses the component count in the challenge statement. -/

namespace Jones.PortBracket

open DirectedCutComponents ResolutionComponents SmoothingBlockReduction

/-- The two columns of a crossing have ports at its top and bottom boundaries.
The sign specifies the weight of the top-to-bottom smoothing. -/
structure Crossing where
  topLeft : Vertex
  topRight : Vertex
  bottomLeft : Vertex
  bottomRight : Vertex
  sign : Sign
  deriving DecidableEq

def Crossing.through (c : Crossing) : List Edge :=
  [(c.topLeft,c.bottomLeft),(c.topRight,c.bottomRight)]

def Crossing.capCup (c : Crossing) : List Edge :=
  [(c.topLeft,c.topRight),(c.bottomLeft,c.bottomRight)]

def Crossing.ports (c : Crossing) : List Vertex :=
  [c.topLeft,c.topRight,c.bottomLeft,c.bottomRight]

structure Diagram where
  vertices : List Vertex
  wires : List Edge
  crossings : List Crossing

/-- Sum a weight over the resolutions and their monomial exponents. -/
def stateSum : List Crossing → (List Edge → Int → Int) → Int
  | [], f => f [] 0
  | c :: tail, f =>
    stateSum tail (fun edges e => f (c.through ++ edges) (e+c.sign.exponent)) +
      stateSum tail (fun edges e => f (c.capCup ++ edges) (e-c.sign.exponent))

theorem stateSum_append (u v : List Crossing) (f : List Edge → Int → Int) :
    stateSum (u ++ v) f = stateSum u (fun a p => stateSum v (fun b q => f (a ++ b) (p+q))) := by
  induction u generalizing f with
  | nil => simp [stateSum]
  | cons c tail ih =>
    simp only [List.cons_append, stateSum, ih, List.append_assoc, Int.sub_eq_add_neg,
      Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem stateSum_add (cs : List Crossing) (f g : List Edge → Int → Int) :
    stateSum cs (fun edges e => f edges e + g edges e) = stateSum cs f + stateSum cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c tail ih => simp only [stateSum, ih]; omega

theorem stateSum_interchange (u v : List Crossing)
    (f : List Edge → Int → List Edge → Int → Int) :
    stateSum u (fun a p => stateSum v (f a p)) =
      stateSum v (fun b q => stateSum u (fun a p => f a p b q)) := by
  induction u generalizing f with
  | nil => rfl
  | cons c tail ih => simp only [stateSum, ih, stateSum_add]

def validEdges (vs : List Vertex) (edges : List Edge) : Bool :=
  edges.all fun (u,v) => vs.contains u && vs.contains v

theorem validEdges_iff (vs : List Vertex) (edges : List Edge) :
    validEdges vs edges = true ↔ ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs := by
  simp [validEdges, List.all_eq_true]

structure Diagram.Valid (d : Diagram) : Prop where
  nodup : d.vertices.Nodup
  wires : validEdges d.vertices d.wires = true
  ports : ∀ c ∈ d.crossings, c.ports ⊆ d.vertices

def Diagram.checkValid (d : Diagram) : Bool :=
  decide d.vertices.Nodup && validEdges d.vertices d.wires &&
    d.crossings.all (fun c => c.ports.all d.vertices.contains)

theorem Diagram.valid_of_check (d : Diagram) (h : d.checkValid = true) : d.Valid := by
  simp only [Diagram.checkValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem validEdges_append (vs : List Vertex) (a b : List Edge) :
    validEdges vs (a ++ b) = (validEdges vs a && validEdges vs b) := by
  simp [validEdges]

theorem Crossing.smoothings_valid (c : Crossing) (vs : List Vertex) (inside : c.ports ⊆ vs) :
    validEdges vs c.through = true ∧ validEdges vs c.capCup = true := by
  have hl := inside (by simp [Crossing.ports] : c.topLeft ∈ c.ports)
  have hr := inside (by simp [Crossing.ports] : c.topRight ∈ c.ports)
  have bl := inside (by simp [Crossing.ports] : c.bottomLeft ∈ c.ports)
  have br := inside (by simp [Crossing.ports] : c.bottomRight ∈ c.ports)
  simp [validEdges, Crossing.through, Crossing.capCup, hl, hr, bl, br]

theorem stateSum_congr (cs : List Crossing) (vs : List Vertex)
    (ports : ∀ c ∈ cs, c.ports ⊆ vs) {f g : List Edge → Int → Int}
    (eq : ∀ edges e, validEdges vs edges = true → f edges e = g edges e) :
    stateSum cs f = stateSum cs g := by
  induction cs generalizing f g with
  | nil => exact eq [] 0 rfl
  | cons c tail ih =>
    obtain ⟨through,capCup⟩ := c.smoothings_valid vs (ports c (List.mem_cons_self ..))
    simp only [stateSum]
    congr 1 <;> apply ih (fun d hd => ports d (List.mem_cons_of_mem _ hd)) <;>
      intro edges e h <;> apply eq <;> simp [validEdges_append, through, capCup, h]

/-- The check keeps the weight defined for every list, including lists that
are outside the chosen vertex set. -/
def circleCount (vs : List Vertex) (edges : List Edge) : Nat :=
  if validEdges vs edges then graphComponentCount vs edges else 0

theorem circleCount_perm (vs : List Vertex) (nodup : vs.Nodup) {a b : List Edge}
    (perm : a.Perm b) : circleCount vs a = circleCount vs b := by
  have same : validEdges vs a = validEdges vs b := by
    apply Bool.eq_iff_iff.mpr
    rw [validEdges_iff, validEdges_iff]
    exact ⟨fun h e he => h e (perm.mem_iff.mpr he), fun h e he => h e (perm.mem_iff.mp he)⟩
  by_cases valid : validEdges vs a = true
  · simp only [circleCount, valid, ← same, ↓reduceIte]
    exact graphComponentCount_perm vs nodup ((validEdges_iff ..).mp valid) perm
  · simp [circleCount, ← same, valid]

def Diagram.bracket (d : Diagram) (e : Int) : Int :=
  stateSum d.crossings fun edges power =>
    loopPowerCoefficient (circleCount d.vertices (edges ++ d.wires)-1) (e-power)

/-- The exponent used for the writhe normalization can come from an
orientation of the diagram. -/
def Diagram.normalized (d : Diagram) (writhe : Int) (e : Int) : Int :=
  (if writhe % 2 = 0 then 1 else -1) * d.bracket (e+3*writhe)

def braidCrossing (r : Nat) (c : Jones.Crossing n) : Crossing :=
  let j := c.index.val
  ⟨(r,j),(r,j+1),(r+1,j),(r+1,j+1),c.sign⟩

def parallelWires (r : Nat) (i : Fin n) : List Edge :=
  ((List.range (n+1)).filter fun j => j != i.val && j != i.val+1).map fun j => ((r,j),(r+1,j))

private def braidCrossings (r : Nat) : BraidWord n → List Crossing
  | [] => []
  | c :: tail => braidCrossing r c :: braidCrossings (r+1) tail

private def braidWires (r : Nat) : BraidWord n → List Edge
  | [] => []
  | c :: tail => parallelWires r c.index ++ braidWires (r+1) tail

def braidDiagram (b : Braid) : Diagram :=
  ⟨closedVertices b.gaps b.word.length, braidWires 0 b.word ++ closeEdges b.gaps b.word.length,
    braidCrossings 0 b.word⟩

private theorem braidCrossings_bound (w : BraidWord n) (r : Nat) (c : Crossing)
    (hc : c ∈ braidCrossings r w) (v : Vertex) (hv : v ∈ c.ports) : v.1 ≤ r+w.length ∧ v.2 ≤ n := by
  induction w generalizing r with
  | nil => simp [braidCrossings] at hc
  | cons a tail ih =>
    simp only [braidCrossings, List.mem_cons] at hc
    rcases hc with rfl | rest
    · have h := a.index.isLt
      simp only [braidCrossing, Crossing.ports, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp <;> omega
    · have bound := ih (r+1) rest
      simp only [List.length_cons]
      omega

private theorem braidWires_bound (w : BraidWord n) (r : Nat) (e : Edge)
    (he : e ∈ braidWires r w) :
    (e.1.1 ≤ r+w.length ∧ e.1.2 ≤ n) ∧ (e.2.1 ≤ r+w.length ∧ e.2.2 ≤ n) := by
  induction w generalizing r with
  | nil => simp [braidWires] at he
  | cons a tail ih =>
    simp only [braidWires, List.mem_append] at he
    rcases he with here | rest
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp here
      have bound := List.mem_range.mp (List.mem_filter.mp hj).1
      simp only [List.length_cons]
      omega
    · have bound := ih (r+1) rest
      simp only [List.length_cons]
      omega

theorem braidDiagram_valid (b : Braid) : (braidDiagram b).Valid := by
  refine ⟨closedVertices_nodup _ _,?_,?_⟩
  · rw [validEdges_iff]
    intro edge he
    rcases List.mem_append.mp he with inside | closed
    · have h := braidWires_bound _ _ _ inside
      simp only [Nat.zero_add] at h
      exact ⟨mem_closedVertices.mpr h.1,mem_closedVertices.mpr h.2⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp closed
      have hi' := List.mem_range.mp hi
      exact ⟨mem_closedVertices.mpr ⟨Nat.le_refl _,Nat.le_of_lt_succ hi'⟩,
        mem_closedVertices.mpr ⟨Nat.zero_le _,Nat.le_of_lt_succ hi'⟩⟩
  · intro c hc v hv
    have h := braidCrossings_bound _ _ _ hc v hv
    simpa only [braidDiagram, mem_closedVertices, Nat.zero_add] using h

private theorem braidWires_vertical (w : BraidWord n) (r : Nat) (e : Edge)
    (he : e ∈ braidWires r w) : e.1.2 = e.2.2 := by
  induction w generalizing r with
  | nil => simp [braidWires] at he
  | cons a tail ih =>
    rcases List.mem_append.mp he with here | rest
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp here
      rfl
    · exact ih (r+1) rest

theorem braidDiagram_vertical (b : Braid) (e : Edge) (he : e ∈ (braidDiagram b).wires) :
    e.1.2 = e.2.2 := by
  rcases List.mem_append.mp he with here | closing
  · exact braidWires_vertical _ _ _ here
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp closing
    rfl

private theorem braidWires_zip (r : Nat) (w : BraidWord n) :
    braidWires r w = (w.zipIdx r).flatMap (fun (c,i) => parallelWires i c.index) := by
  induction w generalizing r with
  | nil => rfl
  | cons c tail ih => simp [braidWires, List.zipIdx_cons, ih]

theorem mem_braidDiagram_wires (b : Braid) (e : Edge) :
    e ∈ (braidDiagram b).wires ↔
      (∃ i j c, b.word[i]? = some c ∧ j ≤ b.gaps ∧ j ≠ c.index.val ∧ j ≠ c.index.val+1 ∧
        e = ((i,j),(i+1,j))) ∨ (∃ j ≤ b.gaps, e = ((b.word.length,j),(0,j))) := by
  simp only [braidDiagram, braidWires_zip, List.mem_append, List.mem_flatMap, closeEdges,
    List.mem_map, List.mem_range]
  apply or_congr
  · constructor
    · rintro ⟨⟨c,i⟩,atRow,mem⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
      have h := List.mem_filter.mp hj
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨i,j,c,List.mk_mem_zipIdx_iff_getElem?.mp atRow,by have := List.mem_range.mp h.1; omega,
        h.2.1,h.2.2,rfl⟩
    · rintro ⟨i,j,c,atRow,bound,neq,neq',rfl⟩
      refine ⟨(c,i),List.mk_mem_zipIdx_iff_getElem?.mpr atRow,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
      simp [List.mem_range, show j < b.gaps+1 by omega, neq, neq']
  · constructor
    · rintro ⟨j,lt,rfl⟩
      exact ⟨j,by omega,rfl⟩
    · rintro ⟨j,le,rfl⟩
      exact ⟨j,by omega,rfl⟩

private theorem openEdges_cons (r : Nat) (row : Fin n × Routing) (rows : Rows n) :
    openEdges r (row :: rows) = rowEdges r row.1 row.2 ++ openEdges (r+1) rows := by
  simp [openEdges, List.zipIdx_cons]

private theorem stateSum_braid (w : BraidWord n) (r : Nat) (f : List Edge → Int → Int)
    (respects : ∀ {xs ys}, xs.Perm ys → ∀ e, f xs e = f ys e) :
    stateSum (braidCrossings r w) (fun edges e => f (edges ++ braidWires r w) e) =
      BracketStateSum.stateSum w (fun rows e => f (openEdges r rows) e) := by
  induction w generalizing r f with
  | nil => simp [stateSum, braidCrossings, braidWires, BracketStateSum.stateSum, bracketStates, openEdges]
  | cons c tail ih =>
    have branch (localEdges : List Edge) (route : Routing) (shift : Int → Int)
        (row : rowEdges r c.index route = localEdges ++ parallelWires r c.index) :
        stateSum (braidCrossings (r+1) tail) (fun edges e =>
          f ((localEdges ++ edges) ++ (parallelWires r c.index ++ braidWires (r+1) tail)) (shift e)) =
        BracketStateSum.stateSum tail (fun rows e =>
          f (rowEdges r c.index route ++ openEdges (r+1) rows) (shift e)) := by
      calc
        _ = stateSum (braidCrossings (r+1) tail) (fun edges e =>
              f (rowEdges r c.index route ++ (edges ++ braidWires (r+1) tail)) (shift e)) := by
            congr 1
            funext edges e
            apply respects
            rw [row]
            simpa only [List.append_assoc] using
              (List.perm_append_comm (l₁ := edges) (l₂ := parallelWires r c.index)).append_right
                (braidWires (r+1) tail) |>.append_left localEdges
        _ = _ := ih (r+1) (fun edges e => f (rowEdges r c.index route ++ edges) (shift e))
          (fun p e => respects (p.append_left _) _)
    simp only [braidCrossings, braidWires, stateSum, BracketStateSum.stateSum_cons, openEdges_cons]
    congr 1
    · exact branch (braidCrossing r c).through .vertical (·+c.sign.exponent) rfl
    · exact branch (braidCrossing r c).capCup .capCup (·-c.sign.exponent) rfl

theorem stateSum_braidRows (w : BraidWord n) (r : Nat) (f : List Edge → Int → Int)
    (respects : ∀ {xs ys}, xs.Perm ys → ∀ e, f xs e = f ys e) :
    stateSum (w.zipIdx r |>.map (fun (c,i) => braidCrossing i c))
        (fun edges e => f (edges ++ (w.zipIdx r).flatMap (fun (c,i) => parallelWires i c.index)) e) =
      BracketStateSum.stateSum w (fun rows e => f (openEdges r rows) e) := by
  have crossings : ∀ r, braidCrossings r w = (w.zipIdx r).map (fun (c,i) => braidCrossing i c) := by
    induction w with
    | nil => intro r; rfl
    | cons c tail ih => intro r; simp [braidCrossings, List.zipIdx_cons, ih]
  simpa only [crossings, braidWires_zip] using stateSum_braid w r f respects

theorem bracketStates_rows_length (w : BraidWord n) (s : Rows n × Int) (h : s ∈ bracketStates w) :
    s.1.length = w.length := by
  induction w generalizing s with
  | nil => simp [bracketStates] at h; simp [h]
  | cons c tail ih =>
    obtain ⟨⟨rows,e⟩,hm,hs⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [ih _ hm]

theorem braidDiagram_bracket (b : Braid) (e : Int) :
    (braidDiagram b).bracket e = BracketStateSum.stateSum b.word (fun rows p =>
      loopPowerCoefficient (componentCount rows-1) (e-p)) := by
  let vs := closedVertices b.gaps b.word.length
  let closure := closeEdges b.gaps b.word.length
  let weight (es : List Edge) (p : Int) : Int :=
    loopPowerCoefficient (circleCount vs (es ++ closure)-1) (e-p)
  have respects {a b : List Edge} (perm : a.Perm b) (p : Int) : weight a p = weight b p := by
    simp only [weight, circleCount_perm vs (closedVertices_nodup _ _) (perm.append_right _)]
  unfold Diagram.bracket braidDiagram
  simp only [← List.append_assoc]
  change stateSum (braidCrossings 0 b.word) (fun edges p => weight (edges ++ braidWires 0 b.word) p) = _
  rw [stateSum_braid _ _ _ respects]
  unfold BracketStateSum.stateSum
  congr 1
  apply List.map_congr_left
  intro state hs
  have length := bracketStates_rows_length b.word state hs
  have edges : openEdges 0 state.1 ++ closure = closedEdges state.1 := by
    simp [closedEdges, openEdges, closure, closeEdges, length]
  have valid : validEdges vs (closedEdges state.1) = true := by
    rw [validEdges_iff]
    intro edge he
    simpa only [vs, length] using closedEdges_endpoints he
  simp only [weight, circleCount, valid, ↓reduceIte, edges]
  change loopPowerCoefficient (_-1) _ = loopPowerCoefficient _ _
  rw [← closedComponents_length, closedComponents, length]
  rfl

/-- The normalized port-graph bracket of a braid is the challenge coefficient. -/
theorem braidDiagram_normalized (b : Braid) :
    (braidDiagram b).normalized (b.word.map fun c => c.sign.exponent).sum = jonesCoefficient b := by
  funext e
  rw [Diagram.normalized, braidDiagram_bracket]
  rfl

end Jones.PortBracket
