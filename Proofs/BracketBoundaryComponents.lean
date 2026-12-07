import Proofs.BracketWireCompression

/-! A resolved region can be summarized by its connections on the boundary
and its number of components disjoint from the boundary. -/

namespace Jones.PortBracket

open ComponentGraph DirectedCutComponents SmoothingBlockReduction

def Diagram.internalComponents (d : Diagram) (boundary : List Vertex) : List (List Vertex) :=
  d.wireComponents.filter fun block => (block.find? boundary.contains).isNone

def Diagram.boundaryWires (d : Diagram) (boundary : List Vertex) : List Edge :=
  let label := wireLabelFrom d.wireComponents List.head!
  boundary.flatMap fun x =>
    (boundary.filter fun y => label x == label y).map fun y => (x,y)

private theorem wireLabel_eq_iff (d : Diagram) (valid : d.Valid) {x y : Vertex}
    (hx : x ∈ d.vertices) (hy : y ∈ d.vertices) :
    d.wireLabel List.head! x = d.wireLabel List.head! y ↔ Connected d.wires x y := by
  refine ⟨(d.compressionProjection _ valid (d.headLabels_nodup valid)).fiber x hx y hy,?_⟩
  intro connected
  obtain ⟨b,hb,xin,yin⟩ :=
    (together_fold_iff_connected d.wires d.vertices valid.nodup ((validEdges_iff ..).mp valid.wires) hx).mpr connected
  rw [d.wireLabel_of_mem _ valid.nodup hb xin, d.wireLabel_of_mem _ valid.nodup hb yin]

theorem Diagram.mem_boundaryWires (d : Diagram) (valid : d.Valid) (boundary : List Vertex)
    (sub : boundary ⊆ d.vertices) (x y : Vertex) :
    (x,y) ∈ d.boundaryWires boundary ↔ x ∈ boundary ∧ y ∈ boundary ∧ Connected d.wires x y := by
  simp only [Diagram.boundaryWires, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    beq_iff_eq]
  constructor
  · rintro ⟨a,ha,b,⟨hb,same⟩,rfl,rfl⟩
    exact ⟨ha,hb,(wireLabel_eq_iff d valid (sub ha) (sub hb)).mp same⟩
  · rintro ⟨hx,hy,connected⟩
    exact ⟨x,hx,y,⟨hy,(wireLabel_eq_iff d valid (sub hx) (sub hy)).mpr connected⟩,rfl,rfl⟩

private def boundaryRepresentative (boundary : List Vertex) (block : List Vertex) : Vertex :=
  (block.find? boundary.contains).getD block.head!

private theorem representative_mem (boundary block : List Vertex) (nonempty : block ≠ []) :
    boundaryRepresentative boundary block ∈ block := by
  unfold boundaryRepresentative
  cases h : block.find? boundary.contains with
  | some v => exact List.mem_of_find?_eq_some h
  | none =>
    cases block with
    | nil => exact (nonempty rfl).elim
    | cons hd tl => exact List.mem_cons_self

private theorem connected_in_block (d : Diagram) (valid : d.Valid) {b : List Vertex}
    (hb : b ∈ d.wireComponents) {x y : Vertex} (hx : x ∈ b) (hy : y ∈ b) : Connected d.wires x y := by
  have inD := (fold_flatten_vertices d.vertices d.wires).mem_iff.mp (List.mem_flatten.mpr ⟨b,hb,hx⟩)
  exact (together_fold_iff_connected d.wires d.vertices valid.nodup
    ((validEdges_iff ..).mp valid.wires) inD).mp ⟨b,hb,hx,hy⟩

/-- Replace the resolved region by its boundary connectivity and count the
interior circles separately, for any exterior graph attached at the boundary. -/
theorem Diagram.graphComponentCount_boundary (d : Diagram) (valid : d.Valid)
    (boundary outside : List Vertex) (sub : boundary ⊆ d.vertices) (boundaryND : boundary.Nodup)
    (disjoint : (outside ++ d.vertices).Nodup) (exterior : List Edge)
    (exteriorValid : validEdges (outside ++ boundary) exterior = true) :
    graphComponentCount (outside ++ d.vertices) (exterior ++ d.wires) =
      graphComponentCount (outside ++ boundary) (exterior ++ d.boundaryWires boundary) +
        (d.internalComponents boundary).length := by
  let live := outside ++ boundary
  let closed := (d.internalComponents boundary).map List.head!
  let projected := exterior ++ d.boundaryWires boundary
  let project : Vertex → Vertex := fun v =>
    if v ∈ live then v else d.wireLabel (boundaryRepresentative boundary) v
  have outsideND := List.nodup_append.mp disjoint
  have liveND : live.Nodup := List.nodup_append.mpr ⟨outsideND.1,boundaryND,
    fun x hx y hy => outsideND.2.2 x hx y (sub hy)⟩
  have headInside : ∀ v ∈ closed, v ∈ d.vertices := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact d.headLabel_mem valid (List.mem_filter.mp hb).1
  have closedND : closed.Nodup :=
    ((List.filter_sublist ..).map List.head!).nodup (d.headLabels_nodup valid)
  have headOutside : ∀ v ∈ closed, v ∉ live := by
    intro v hv hl
    rcases List.mem_append.mp hl with ho | hb
    · exact outsideND.2.2 _ ho _ (headInside _ hv) rfl
    · obtain ⟨block,hm,rfl⟩ := List.mem_map.mp hv
      have none : block.find? boundary.contains = none := by
        have h := (List.mem_filter.mp hm).2
        cases q : block.find? boundary.contains <;> simp_all
      have nonempty := flat_fold_nonempty d.vertices d.wires ((validEdges_iff ..).mp valid.wires)
        block (List.mem_filter.mp hm).1
      have inBlock : block.head! ∈ block := by
        cases block with
        | nil => exact (nonempty rfl).elim
        | cons hd tl => exact List.mem_cons_self
      exact (List.find?_eq_none.mp none _ inBlock) (List.contains_iff_mem.mpr hb)
  have liveSub : live ⊆ outside ++ d.vertices := by
    intro v hv
    rcases List.mem_append.mp hv with ho | hb
    · exact List.mem_append_left _ ho
    · exact List.mem_append_right _ (sub hb)
  have allSub : live ++ closed ⊆ outside ++ d.vertices := by
    intro v hv
    rcases List.mem_append.mp hv with ih | hc
    · exact liveSub ih
    · exact List.mem_append_right _ (headInside _ hc)
  have representative (b : List Vertex) (hb : b ∈ d.wireComponents) :
      boundaryRepresentative boundary b ∈ live ++ closed ∧ boundaryRepresentative boundary b ∈ b := by
    refine ⟨?_,representative_mem _ _ (flat_fold_nonempty d.vertices d.wires
      ((validEdges_iff ..).mp valid.wires) b hb)⟩
    unfold boundaryRepresentative
    cases h : b.find? boundary.contains with
    | none =>
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hb,by simp [h]⟩))
    | some v =>
      exact List.mem_append_left _ (List.mem_append_right _ (List.contains_iff_mem.mp (List.find?_some h)))
  have projectsInBlock (b : List Vertex) (hb : b ∈ d.wireComponents) (v : Vertex) (hv : v ∈ b) :
      project v ∈ b := by
    by_cases keep : v ∈ live
    · simpa only [project, ite_eq_left keep] using hv
    · simpa only [project, ite_eq_right keep, d.wireLabel_of_mem _ valid.nodup hb hv] using (representative b hb).2
  have maps (v : Vertex) (hv : v ∈ outside ++ d.vertices) : project v ∈ live ++ closed := by
    by_cases keep : v ∈ live
    · simp [project, keep]
    · rcases List.mem_append.mp hv with ho | hi
      · exact (keep (List.mem_append_left _ ho)).elim
      · obtain ⟨b,hb,inB⟩ := d.componentAt hi
        simpa only [project, ite_eq_right keep, d.wireLabel_of_mem _ valid.nodup hb inB] using (representative b hb).1
  have paths (v : Vertex) (hv : v ∈ outside ++ d.vertices) : Connected (exterior ++ d.wires) v (project v) := by
    by_cases keep : v ∈ live
    · simp only [project, ite_eq_left keep]
      exact .refl _
    · rcases List.mem_append.mp hv with ho | hi
      · exact (keep (List.mem_append_left _ ho)).elim
      · obtain ⟨b,hb,inB⟩ := d.componentAt hi
        exact (connected_in_block d valid hb inB (projectsInBlock b hb v inB)).map id _ _
          (fun e he => .edge (List.mem_append_right _ he))
  have bothEnds (e : Edge) (he : e ∈ projected) : e.1 ∈ live ∧ e.2 ∈ live := by
    rcases List.mem_append.mp he with ext | inner
    · exact (validEdges_iff ..).mp exteriorValid e ext
    · have h := (d.mem_boundaryWires valid boundary sub e.1 e.2).mp inner
      exact ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2.1⟩
  have fixed (v : Vertex) (hv : v ∈ live ++ closed) : project v = v := by
    rcases List.mem_append.mp hv with kept | internal
    · simp [project, kept]
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp internal
      have mem : b ∈ d.wireComponents := (List.mem_filter.mp hb).1
      have inB : b.head! ∈ b := by
        have ne := flat_fold_nonempty d.vertices d.wires ((validEdges_iff ..).mp valid.wires) b mem
        cases b with
        | nil => exact (ne rfl).elim
        | cons hd tl => exact List.mem_cons_self
      have none : b.find? boundary.contains = none := by
        have h := (List.mem_filter.mp hb).2
        cases q : b.find? boundary.contains <;> simp_all
      have miss := headOutside b.head! (List.mem_map_of_mem hb)
      simp [project, miss, d.wireLabel_of_mem _ valid.nodup mem inB, boundaryRepresentative, none]
  have projectedCount : graphComponentCount (outside ++ d.vertices) (exterior ++ d.wires) =
      graphComponentCount (live ++ closed) projected := by
    refine graphComponentCount_eq_of_projection _ _ _ _ disjoint
      (List.nodup_append.mpr ⟨liveND,closedND,fun x hx y hy eq => headOutside y hy (eq ▸ hx)⟩)
      ?_ ?_ project maps (fun y hy => ⟨y,allSub hy,fixed y hy⟩) ?_ ?_ ?_
    · rw [← validEdges_iff, validEdges_append, Bool.and_eq_true]
      constructor
      · rw [validEdges_iff]
        exact fun e he => let h := (validEdges_iff ..).mp exteriorValid e he; ⟨liveSub h.1,liveSub h.2⟩
      · rw [validEdges_iff]
        exact fun e he => let h := (validEdges_iff ..).mp valid.wires e he
          ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2⟩
    · exact fun e he => let h := bothEnds e he; ⟨List.mem_append_left _ h.1,List.mem_append_left _ h.2⟩
    · intro x hx y hy eq
      exact (paths x hx).trans (eq.symm ▸ (paths y hy).symm)
    · intro e he
      rcases List.mem_append.mp he with outer | inner
      · have hv := (validEdges_iff ..).mp exteriorValid e outer
        rw [fixed _ (List.mem_append_left _ hv.1), fixed _ (List.mem_append_left _ hv.2)]
        exact .edge (List.mem_append_left _ outer)
      · have hv := (validEdges_iff ..).mp valid.wires e inner
        obtain ⟨b,hb,one,two⟩ := (together_fold_iff_connected d.wires d.vertices valid.nodup
          ((validEdges_iff ..).mp valid.wires) hv.1).mpr (.edge inner)
        have side (v : Vertex) (mem : v ∈ b) :
            project v ∈ boundary ∨ project v = boundaryRepresentative boundary b := by
          by_cases keep : v ∈ live
          · simp only [project, ite_eq_left keep]
            have inD := (fold_flatten_vertices d.vertices d.wires).mem_iff.mp (List.mem_flatten.mpr ⟨b,hb,mem⟩)
            rcases List.mem_append.mp keep with ho | on
            · exact (outsideND.2.2 _ ho _ inD rfl).elim
            · exact .inl on
          · exact .inr (by simp [project, keep, d.wireLabel_of_mem _ valid.nodup hb mem])
        cases q : b.find? boundary.contains with
        | none =>
          have noLive (v : Vertex) (mem : v ∈ b) : project v = boundaryRepresentative boundary b := by
            rcases side v mem with on | eq
            · exact ((List.find?_eq_none.mp q _ (projectsInBlock b hb v mem)) (List.contains_iff_mem.mpr on)).elim
            · exact eq
          rw [noLive _ one, noLive _ two]
          exact .refl _
        | some z =>
          have on (v : Vertex) (mem : v ∈ b) : project v ∈ boundary := by
            rcases side v mem with on | eq
            · exact on
            · rw [eq, boundaryRepresentative, q]
              exact List.contains_iff_mem.mp (List.find?_some q)
          exact .edge (List.mem_append_right _ ((d.mem_boundaryWires valid boundary sub ..).mpr
            ⟨on _ one,on _ two,connected_in_block d valid hb (projectsInBlock b hb _ one) (projectsInBlock b hb _ two)⟩))
    · intro e he
      have hv := bothEnds e he
      refine ⟨e.1,liveSub hv.1,e.2,liveSub hv.2,fixed _ (List.mem_append_left _ hv.1),
        fixed _ (List.mem_append_left _ hv.2),?_⟩
      rcases List.mem_append.mp he with ext | inner
      · exact .edge (List.mem_append_left _ ext)
      · exact ((d.mem_boundaryWires valid boundary sub ..).mp inner).2.2.map id _ _
          (fun edge h => .edge (List.mem_append_right _ h))
  rw [projectedCount]
  have split : singletons (live ++ closed) = singletons live ++ singletons closed := List.map_append
  unfold graphComponentCount
  rw [split, fold_append_isolated _ _ _ (fun e he =>
    ⟨fun h => headOutside _ h (bothEnds e he).1,fun h => headOutside _ h (bothEnds e he).2⟩)]
  rw [List.length_append]
  change _ + (singletons closed).length = _
  rw [show (singletons closed).length = (d.internalComponents boundary).length by simp [singletons, closed]]

/-- Any boundary graph with the same connectivity can be used to attach the
resolved region. A matching suffices when every open component has two ends. -/
theorem Diagram.graphComponentCount_boundaryPresentation (d : Diagram) (valid : d.Valid)
    (boundary outside : List Vertex) (sub : boundary ⊆ d.vertices) (boundaryND : boundary.Nodup)
    (disjoint : (outside ++ d.vertices).Nodup) (exterior pairs : List Edge)
    (exteriorValid : validEdges (outside ++ boundary) exterior = true)
    (pairsValid : validEdges boundary pairs = true)
    (same : ∀ x ∈ boundary, ∀ y ∈ boundary, Connected d.wires x y ↔ Connected pairs x y) :
    graphComponentCount (outside ++ d.vertices) (exterior ++ d.wires) =
      graphComponentCount (outside ++ boundary) (exterior ++ pairs) +
        (d.internalComponents boundary).length := by
  rw [d.graphComponentCount_boundary valid boundary outside sub boundaryND disjoint exterior exteriorValid]
  congr 1
  have nd := List.nodup_append.mp disjoint
  have reducedND : (outside ++ boundary).Nodup :=
    List.nodup_append.mpr ⟨nd.1,boundaryND,fun x hx y hy => nd.2.2 x hx y (sub hy)⟩
  have lift {wires : List Edge} (ok : validEdges boundary wires = true) :
      ∀ e ∈ exterior ++ wires, e.1 ∈ outside ++ boundary ∧ e.2 ∈ outside ++ boundary := by
    intro edge h
    rcases List.mem_append.mp h with out | on
    · exact (validEdges_iff ..).mp exteriorValid edge out
    · have h := (validEdges_iff ..).mp ok edge on
      exact ⟨List.mem_append_right _ h.1,List.mem_append_right _ h.2⟩
  have boundaryValid : validEdges boundary (d.boundaryWires boundary) = true := by
    rw [validEdges_iff]
    exact fun e h => let r := (d.mem_boundaryWires valid boundary sub ..).mp h; ⟨r.1,r.2.1⟩
  have forward (e : Edge) (h : e ∈ exterior ++ d.boundaryWires boundary) :
      Connected (exterior ++ pairs) e.1 e.2 := by
    rcases List.mem_append.mp h with out | on
    · exact .edge (List.mem_append_left _ out)
    · obtain ⟨first,second,conn⟩ := (d.mem_boundaryWires valid boundary sub ..).mp on
      exact ((same _ first _ second).mp conn).map id _ _ (fun edge h => .edge (List.mem_append_right _ h))
  have backward (e : Edge) (h : e ∈ exterior ++ pairs) :
      Connected (exterior ++ d.boundaryWires boundary) e.1 e.2 := by
    rcases List.mem_append.mp h with out | on
    · exact .edge (List.mem_append_left _ out)
    · have hv := (validEdges_iff ..).mp pairsValid e on
      have conn := (same _ hv.1 _ hv.2).mpr (.edge on)
      exact .edge (List.mem_append_right _ ((d.mem_boundaryWires valid boundary sub ..).mpr ⟨hv.1,hv.2,conn⟩))
  exact graphComponentCount_congr _ _ _ reducedND (lift boundaryValid) (lift pairsValid)
    (fun _ _ => ⟨fun h => h.map id _ _ forward,fun h => h.map id _ _ backward⟩)

end Jones.PortBracket
