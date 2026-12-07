import Proofs.BracketWireProjection

/-! Collapse the fixed wires to a list of components before evaluating
any crossing states. Each component can receive a new vertex label. -/

namespace Jones.PortBracket

open ComponentGraph DirectedCutComponents

def Diagram.wireComponents (d : Diagram) : List (List Vertex) :=
  d.wires.foldl joinComponents (singletons d.vertices)

def wireLabelFrom (blocks : List (List Vertex)) (name : List Vertex → Vertex) (v : Vertex) : Vertex :=
  match blocks.find? (·.contains v) with
  | some block => name block
  | none => v

def Diagram.wireLabel (d : Diagram) (name : List Vertex → Vertex) (v : Vertex) : Vertex :=
  wireLabelFrom d.wireComponents name v

def Diagram.compress (d : Diagram) (name : List Vertex → Vertex) : Diagram :=
  let blocks := d.wireComponents
  ⟨blocks.map name,[],d.crossings.map (Crossing.map (wireLabelFrom blocks name))⟩

theorem Diagram.componentAt (d : Diagram) {v : Vertex} (hv : v ∈ d.vertices) :
    ∃ b ∈ d.wireComponents, v ∈ b :=
  List.mem_flatten.mp ((fold_flatten_vertices d.vertices d.wires).mem_iff.mpr hv)

theorem Diagram.wireLabel_of_mem (d : Diagram) (name : List Vertex → Vertex) (nodup : d.vertices.Nodup)
    {b : List Vertex} (hb : b ∈ d.wireComponents) {v : Vertex} (hv : v ∈ b) : d.wireLabel name v = name b := by
  unfold Diagram.wireLabel wireLabelFrom
  cases found : d.wireComponents.find? (·.contains v) with
  | none => exact ((List.find?_eq_none.mp found b hb) (List.contains_iff_mem.mpr hv)).elim
  | some c =>
    have hc := List.mem_of_find?_eq_some found
    have hv' := List.contains_iff_mem.mp (List.find?_some (p := fun (c : List Vertex) => c.contains v) found)
    have flat := (fold_flatten_vertices d.vertices d.wires).nodup_iff.mpr nodup
    rw [component_eq_of_mem _ flat hc hb hv' hv]

private theorem same_label_of_mem {xs : List (List Vertex)} (name : List Vertex → Vertex)
    (nodup : (xs.map name).Nodup) {b c : List Vertex} (hb : b ∈ xs) (hc : c ∈ xs)
    (same : name b = name c) : b = c := by
  induction xs with
  | nil => simp at hb
  | cons a xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp hb with rfl | inB <;> rcases List.mem_cons.mp hc with rfl | inC
    · rfl
    · exact (nodup.1 (List.mem_map.mpr ⟨c,inC,same.symm⟩)).elim
    · exact (nodup.1 (List.mem_map.mpr ⟨b,inB,same⟩)).elim
    · exact ih nodup.2 inB inC

theorem Diagram.compressionProjection (d : Diagram) (name : List Vertex → Vertex) (ok : d.Valid)
    (distinct : (d.wireComponents.map name).Nodup) :
    WireProjection d (d.compress name) (d.wireLabel name) := by
  have wireEnds := (validEdges_iff ..).mp ok.wires
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · intro v hv
    obtain ⟨b,hb,inBlock⟩ := d.componentAt hv
    rw [d.wireLabel_of_mem name ok.nodup hb inBlock]
    exact List.mem_map_of_mem hb
  · intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    have nonempty := flat_fold_nonempty d.vertices d.wires wireEnds b hb
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨w,(fold_flatten_vertices d.vertices d.wires).mem_iff.mp (List.mem_flatten.mpr ⟨b,hb,hw⟩),
      d.wireLabel_of_mem name ok.nodup hb hw⟩
  · intro v hv w hw same
    obtain ⟨b,hb,vin⟩ := d.componentAt hv
    obtain ⟨c,hc,win⟩ := d.componentAt hw
    rw [d.wireLabel_of_mem name ok.nodup hb vin, d.wireLabel_of_mem name ok.nodup hc win] at same
    have blocks := same_label_of_mem name distinct hb hc same
    exact (together_fold_iff_connected d.wires d.vertices ok.nodup wireEnds hv).mp
      ⟨b,hb,vin,blocks ▸ win⟩
  · intro e he
    have ends := wireEnds e he
    obtain ⟨b,hb,hu,hv⟩ := (together_fold_iff_connected d.wires d.vertices ok.nodup wireEnds ends.1).mpr
      (.edge he)
    rw [d.wireLabel_of_mem name ok.nodup hb hu, d.wireLabel_of_mem name ok.nodup hb hv]
    exact .refl _
  · intro _ h
    simp [Diagram.compress] at h

/-- Compressing wire components with distinct names preserves the bracket. -/
theorem Diagram.compress_bracket (d : Diagram) (name : List Vertex → Vertex) (ok : d.Valid)
    (distinct : (d.wireComponents.map name).Nodup) : d.bracket = (d.compress name).bracket := by
  have p := d.compressionProjection name ok distinct
  apply p.bracket_eq ok
  refine ⟨distinct,rfl,?_⟩
  intro c hc
  obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hc
  intro v hv
  change v ∈ orig.ports.map (d.wireLabel name) at hv
  obtain ⟨old,hm,rfl⟩ := List.mem_map.mp hv
  exact p.maps _ (ok.ports orig ho hm)

private theorem head_in (vs : List Vertex) (nonempty : vs ≠ []) : vs.head! ∈ vs := by
  cases vs with
  | nil => exact (nonempty rfl).elim
  | cons a tail => exact List.mem_cons_self

private theorem heads_nodup (cs : List (List Vertex)) (nodup : cs.flatten.Nodup)
    (nonempty : ∀ c ∈ cs, c ≠ []) : (cs.map List.head!).Nodup := by
  induction cs with
  | nil => simp
  | cons c tail ih =>
    have hc : c.head! ∈ c := head_in c (nonempty c List.mem_cons_self)
    rw [List.flatten_cons, List.nodup_append] at nodup
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih nodup.2.1 (fun b hb => nonempty b (List.mem_cons_of_mem _ hb))⟩
    intro same
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp same
    have hd : b.head! ∈ b := head_in b (nonempty b (List.mem_cons_of_mem _ hb))
    exact nodup.2.2 _ hc _ (List.mem_flatten.mpr ⟨b,hb,hd⟩) eq.symm

theorem Diagram.headLabels_nodup (d : Diagram) (ok : d.Valid) : (d.wireComponents.map List.head!).Nodup :=
  heads_nodup d.wireComponents ((fold_flatten_vertices d.vertices d.wires).nodup_iff.mpr ok.nodup)
    (flat_fold_nonempty d.vertices d.wires ((validEdges_iff ..).mp ok.wires))

theorem Diagram.headLabel_mem (d : Diagram) (ok : d.Valid) {b : List Vertex}
    (hb : b ∈ d.wireComponents) : b.head! ∈ d.vertices := by
  have nonempty := flat_fold_nonempty d.vertices d.wires ((validEdges_iff ..).mp ok.wires) b hb
  exact (fold_flatten_vertices d.vertices d.wires).mem_iff.mp
    (List.mem_flatten.mpr ⟨b,hb,head_in b nonempty⟩)

end Jones.PortBracket
