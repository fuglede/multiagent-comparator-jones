import Proofs.BracketPortGraph
import Proofs.GraphComponentProjection

/-! A connected change of the fixed wiring preserves all resolution counts
when it carries the crossing ports to the corresponding ports. -/

namespace Jones.PortBracket

open ComponentGraph DirectedCutComponents

def mapEdge (f : Vertex → Vertex) (e : Edge) : Edge := (f e.1,f e.2)

def Crossing.map (f : Vertex → Vertex) (c : Crossing) : Crossing :=
  ⟨f c.topLeft,f c.topRight,f c.bottomLeft,f c.bottomRight,c.sign⟩

private theorem stateSum_map (cs : List Crossing) (project : Vertex → Vertex)
    (weight : List Edge → Int → Int) :
    stateSum (cs.map (Crossing.map project)) weight =
      stateSum cs (fun edges e => weight (edges.map (mapEdge project)) e) := by
  induction cs generalizing weight with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.map_cons, stateSum, ih, List.map_append]
    rfl

/-- A surjective map of the fixed wiring with connected fibers. The
crossing tensors, including their smoothing weights, are carried along. -/
structure WireProjection (source target : Diagram) (project : Vertex → Vertex) : Prop where
  maps : ∀ v ∈ source.vertices, project v ∈ target.vertices
  onto : ∀ w ∈ target.vertices, ∃ v ∈ source.vertices, project v = w
  fiber : ∀ v ∈ source.vertices, ∀ w ∈ source.vertices,
    project v = project w → Connected source.wires v w
  wires : ∀ e ∈ source.wires, Connected target.wires (project e.1) (project e.2)
  lifts : ∀ e ∈ target.wires, ∃ v ∈ source.vertices, ∃ w ∈ source.vertices,
    project v = e.1 ∧ project w = e.2 ∧ Connected source.wires v w
  crossings : source.crossings.map (Crossing.map project) = target.crossings

private theorem connected_append_right {es : List Edge} {x y : Vertex}
    (h : Connected es x y) (front : List Edge) : Connected (front ++ es) x y :=
  h.map id _ _ (fun _ he => .edge (List.mem_append_right _ he))

theorem WireProjection.circleCount_eq {a b : Diagram} {project : Vertex → Vertex}
    (p : WireProjection a b project) (va : a.Valid) (vb : b.Valid)
    (resolved : List Edge) (valid : validEdges a.vertices resolved = true) :
    circleCount a.vertices (resolved ++ a.wires) =
      circleCount b.vertices (resolved.map (mapEdge project) ++ b.wires) := by
  have validSrc : validEdges a.vertices (resolved ++ a.wires) = true := by
    rw [validEdges_append, valid, va.wires, Bool.and_self]
  have validMapped : validEdges b.vertices (resolved.map (mapEdge project)) = true := by
    rw [validEdges_iff]
    intro edge he
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp he
    have h := (validEdges_iff ..).mp valid e hm
    exact ⟨p.maps _ h.1,p.maps _ h.2⟩
  have validDst : validEdges b.vertices (resolved.map (mapEdge project) ++ b.wires) = true := by
    rw [validEdges_append, validMapped, vb.wires, Bool.and_self]
  simp only [circleCount, validSrc, validDst, ↓reduceIte]
  refine graphComponentCount_eq_of_projection _ _ _ _ va.nodup vb.nodup
    ((validEdges_iff ..).mp validSrc) ((validEdges_iff ..).mp validDst)
    project p.maps p.onto (fun v hv w hw h => connected_append_right (p.fiber v hv w hw h) _) ?_ ?_
  · intro e he
    rcases List.mem_append.mp he with hm | hm
    · exact .edge (List.mem_append_left _ (List.mem_map_of_mem (f := mapEdge project) hm))
    · exact connected_append_right (p.wires e hm) _
  · intro edge he
    rcases List.mem_append.mp he with hm | hm
    · obtain ⟨e,hs,rfl⟩ := List.mem_map.mp hm
      have ends := (validEdges_iff ..).mp valid e hs
      exact ⟨e.1,ends.1,e.2,ends.2,rfl,rfl,.edge (List.mem_append_left _ hs)⟩
    · obtain ⟨v,hv,w,hw,s,t,conn⟩ := p.lifts edge hm
      exact ⟨v,hv,w,hw,s,t,connected_append_right conn _⟩

theorem WireProjection.bracket_eq {a b : Diagram} {project : Vertex → Vertex}
    (p : WireProjection a b project) (va : a.Valid) (vb : b.Valid) : a.bracket = b.bracket := by
  funext e
  unfold Diagram.bracket
  rw [← p.crossings, stateSum_map]
  apply stateSum_congr a.crossings a.vertices va.ports
  intro edges power valid
  rw [p.circleCount_eq va vb edges valid]

/-- Retract onto a subset of the vertices, leaving each surviving vertex
fixed and moving every other vertex within its component. -/
theorem graphComponentCount_retract (xs ys : List Vertex) (edges : List Edge)
    (nx : xs.Nodup) (ny : ys.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ xs ∧ e.2 ∈ xs)
    (project : Vertex → Vertex) (sub : ys ⊆ xs) (fix : ∀ y ∈ ys, project y = y)
    (maps : ∀ x ∈ xs, project x ∈ ys) (path : ∀ x ∈ xs, Connected edges x (project x)) :
    graphComponentCount xs edges = graphComponentCount ys (edges.map (mapEdge project)) := by
  have validMapped : ∀ e ∈ edges.map (mapEdge project), e.1 ∈ ys ∧ e.2 ∈ ys := by
    intro edge he
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp he
    exact ⟨maps _ (valid e hm).1,maps _ (valid e hm).2⟩
  refine graphComponentCount_eq_of_projection _ _ _ _ nx ny valid validMapped project maps
    (fun y hy => ⟨y,sub hy,fix y hy⟩) ?_ ?_ ?_
  · intro x hx y hy same
    exact (path x hx).trans (same.symm ▸ (path y hy).symm)
  · intro edge he
    exact .edge (List.mem_map_of_mem (f := mapEdge project) he)
  · intro edge he
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp he
    exact ⟨e.1,(valid e hm).1,e.2,(valid e hm).2,rfl,rfl,.edge hm⟩

theorem graphComponentCount_filter_loops (vs : List Vertex) (edges : List Edge)
    (nodup : vs.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs) :
    graphComponentCount vs (edges.filter fun e => e.1 != e.2) = graphComponentCount vs edges := by
  refine graphComponentCount_congr vs _ _ nodup (fun e h => valid e (List.mem_filter.mp h).1) valid ?_
  intro u v
  constructor
  · intro h
    exact h.map id _ _ (fun e he => .edge (List.mem_filter.mp he).1)
  · intro h
    apply h.map id edges _
    intro e he
    by_cases same : e.1 = e.2
    · rw [same]
      exact .refl _
    · exact .edge (List.mem_filter.mpr ⟨he,by simp [same]⟩)

/-- Move the ports and wires to the surviving vertices, discarding wires
whose endpoints have been identified. -/
def Diagram.retractWires (d : Diagram) (vertices : List Vertex) (project : Vertex → Vertex) : Diagram :=
  ⟨vertices,(d.wires.map (mapEdge project)).filter (fun e => e.1 != e.2),
    d.crossings.map (Crossing.map project)⟩

theorem Diagram.retractWires_bracket (d : Diagram) (vertices : List Vertex) (project : Vertex → Vertex)
    (valid : d.Valid) (nodup : vertices.Nodup) (sub : vertices ⊆ d.vertices)
    (fix : ∀ v ∈ vertices, project v = v) (maps : ∀ v ∈ d.vertices, project v ∈ vertices)
    (paths : ∀ v ∈ d.vertices, Connected d.wires v (project v)) :
    d.bracket = (d.retractWires vertices project).bracket := by
  let target := d.retractWires vertices project
  have sourceEnds := (validEdges_iff ..).mp valid.wires
  have ends : validEdges target.vertices target.wires = true := by
    rw [validEdges_iff]
    intro edge he
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    have h := sourceEnds e hm
    exact ⟨maps _ h.1,maps _ h.2⟩
  have validTarget : target.Valid := by
    refine ⟨nodup,ends,?_⟩
    intro c hc v hv
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hc
    change v ∈ old.ports.map project at hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact maps _ (valid.ports old ho hx)
  have p : WireProjection d target project := by
    refine ⟨maps,(fun v hv => ⟨v,sub hv,fix v hv⟩),?_,?_,?_,rfl⟩
    · intro v hv w hw same
      exact (paths v hv).trans (same.symm ▸ (paths w hw).symm)
    · intro e he
      by_cases same : project e.1 = project e.2
      · rw [same]
        exact .refl _
      · exact .edge (List.mem_filter.mpr ⟨List.mem_map_of_mem (f := mapEdge project) he,by simp [same]⟩)
    · intro edge he
      obtain ⟨e,hm,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
      have h := sourceEnds e hm
      exact ⟨e.1,h.1,e.2,h.2,rfl,rfl,.edge hm⟩
  exact p.bracket_eq valid validTarget

/-- Check a retraction in which every vertex either stays in place or
contracts directly along one fixed wire. -/
def Diagram.checkWireContraction (d : Diagram) (vertices : List Vertex) (project : Vertex → Vertex) : Bool :=
  decide vertices.Nodup &&
    vertices.all (fun v => d.vertices.contains v && project v == v) &&
    d.vertices.all fun v => vertices.contains (project v) &&
      (v == project v || d.wires.contains (v,project v) || d.wires.contains (project v,v))

theorem Diagram.checkWireContraction_sound (d : Diagram) (vertices : List Vertex) (project : Vertex → Vertex)
    (valid : d.Valid) (checked : d.checkWireContraction vertices project = true) :
    d.bracket = (d.retractWires vertices project).bracket := by
  simp only [Diagram.checkWireContraction, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq, Bool.or_eq_true] at checked
  obtain ⟨⟨nodup,fix⟩,moves⟩ := checked
  refine d.retractWires_bracket vertices project valid nodup (fun v hv => (fix v hv).1)
    (fun v hv => (fix v hv).2) (fun v hv => (moves v hv).1) ?_
  intro v hv
  rcases (moves v hv).2 with (same | wire) | wire
  · rw [← same]
    exact .refl _
  · exact .edge wire
  · exact (Connected.edge wire).symm

def Diagram.relabelVertices (d : Diagram) (rename : Vertex → Vertex) : Diagram :=
  ⟨d.vertices.map rename,d.wires.map (mapEdge rename),d.crossings.map (Crossing.map rename)⟩

private theorem rename_injective_on (rename : Vertex → Vertex) (vs : List Vertex)
    (nd : (vs.map rename).Nodup) {x y : Vertex} (hx : x ∈ vs) (hy : y ∈ vs) (same : rename x = rename y) :
    x = y := by
  induction vs with
  | nil => simp at hx
  | cons a tail ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl | inX <;> rcases List.mem_cons.mp hy with rfl | inY
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨y,inY,same.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨x,inX,same⟩)).elim
    · exact ih nd.2 inX inY

theorem Diagram.relabelVertices_bracket (d : Diagram) (rename : Vertex → Vertex) (valid : d.Valid)
    (distinct : (d.vertices.map rename).Nodup) : d.bracket = (d.relabelVertices rename).bracket := by
  let t := d.relabelVertices rename
  have ends := (validEdges_iff ..).mp valid.wires
  have onto (v : Vertex) (h : v ∈ t.vertices) := List.mem_map.mp h
  have maps (v : Vertex) (h : v ∈ d.vertices) : rename v ∈ t.vertices := List.mem_map_of_mem h
  have proj : WireProjection d t rename := by
    refine ⟨maps,onto,?_,?_,?_,rfl⟩
    · intro x hx y hy same
      have eq := rename_injective_on rename d.vertices distinct hx hy same
      rw [eq]
      exact .refl _
    · intro e he
      exact .edge (List.mem_map_of_mem (f := mapEdge rename) he)
    · intro e he
      obtain ⟨edge,h,rfl⟩ := List.mem_map.mp he
      exact ⟨edge.1,(ends edge h).1,edge.2,(ends edge h).2,rfl,rfl,.edge h⟩
  apply proj.bracket_eq valid
  refine ⟨distinct,?_,?_⟩
  · rw [validEdges_iff]
    intro edge he
    obtain ⟨e,h,rfl⟩ := List.mem_map.mp he
    exact ⟨maps _ (ends e h).1,maps _ (ends e h).2⟩
  · intro c hc v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    change v ∈ e.ports.map rename at hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact maps _ (valid.ports e he hw)

end Jones.PortBracket
