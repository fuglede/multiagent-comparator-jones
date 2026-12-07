import Proofs.BracketWireCompression

/-! For a braid grid the fixed wires preserve the column. Compress their
components one column at a time instead of joining all grid vertices. -/

namespace Jones.PortBracket

open ComponentGraph ResolutionComponents

private def Diagram.wiringColumn (d : Diagram) (j : Nat) : Diagram :=
  ⟨d.vertices.filter (fun v => v.2 == j),d.wires.filter (fun e => e.1.2 == j),[]⟩

private theorem wiringColumn_valid (d : Diagram) (ok : d.Valid)
    (vertical : ∀ e ∈ d.wires, e.1.2 = e.2.2) (j : Nat) : (d.wiringColumn j).Valid := by
  refine ⟨ok.nodup.filter _,?_,by simp [Diagram.wiringColumn]⟩
  rw [validEdges_iff]
  intro e he
  have h := List.mem_filter.mp he
  have ends := (validEdges_iff ..).mp ok.wires e h.1
  exact ⟨List.mem_filter.mpr ⟨ends.1,h.2⟩,List.mem_filter.mpr ⟨ends.2,vertical e h.1 ▸ h.2⟩⟩

private def Diagram.columnVertices (d : Diagram) (j : Nat) : List Vertex :=
  (d.wiringColumn j).wireComponents.map List.head!

private theorem columnVertices_column (d : Diagram) (ok : d.Valid)
    (vertical : ∀ e ∈ d.wires, e.1.2 = e.2.2) {j : Nat} {v : Vertex} (h : v ∈ d.columnVertices j) :
    v.2 = j := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  have present := (d.wiringColumn j).headLabel_mem (wiringColumn_valid d ok vertical j) hb
  exact beq_iff_eq.mp (List.mem_filter.mp present).2

private theorem columnVertices_nodup (d : Diagram) (ok : d.Valid)
    (vertical : ∀ e ∈ d.wires, e.1.2 = e.2.2) (columns : List Nat) (distinct : columns.Nodup) :
    (columns.flatMap d.columnVertices).Nodup := by
  induction columns with
  | nil => simp
  | cons j tail ih =>
    rw [List.nodup_cons] at distinct
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨(d.wiringColumn j).headLabels_nodup (wiringColumn_valid d ok vertical j),ih distinct.2,?_⟩
    intro a ha b hb same
    obtain ⟨k,hk,hb⟩ := List.mem_flatMap.mp hb
    have ca := columnVertices_column d ok vertical ha
    have cb := columnVertices_column d ok vertical hb
    exact distinct.1 ((ca.symm.trans ((congrArg Prod.snd same).trans cb)) ▸ hk)

/-- A vertex uses the representative of its fixed-wire component in its
own column. -/
def Diagram.columnLabel (d : Diagram) (v : Vertex) : Vertex :=
  (d.wiringColumn v.2).wireLabel List.head! v

def Diagram.compressColumns (d : Diagram) (columns : List Nat) : Diagram :=
  ⟨columns.flatMap d.columnVertices,[],d.crossings.map (Crossing.map d.columnLabel)⟩

private theorem columnLabel_mem (d : Diagram) (ok : d.Valid)
    (vertical : ∀ e ∈ d.wires, e.1.2 = e.2.2) (v : Vertex) (hv : v ∈ d.vertices) :
    d.columnLabel v ∈ d.columnVertices v.2 := by
  let col := d.wiringColumn v.2
  have vc := wiringColumn_valid d ok vertical v.2
  have projection := col.compressionProjection List.head! vc (col.headLabels_nodup vc)
  exact projection.maps v (List.mem_filter.mpr ⟨hv,by simp⟩)

private theorem compressionColumns_projection (d : Diagram) (ok : d.Valid)
    (vertical : ∀ e ∈ d.wires, e.1.2 = e.2.2) (columns : List Nat) (covers : ∀ v ∈ d.vertices, v.2 ∈ columns) :
    WireProjection d (d.compressColumns columns) d.columnLabel := by
  have getCol (j : Nat) := (d.wiringColumn j).compressionProjection List.head!
    (wiringColumn_valid d ok vertical j) ((d.wiringColumn j).headLabels_nodup (wiringColumn_valid d ok vertical j))
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · intro v hv
    exact List.mem_flatMap.mpr ⟨v.2,covers v hv,columnLabel_mem d ok vertical v hv⟩
  · intro w hw
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv,eq⟩ := (getCol j).onto w mem
    have raw := List.mem_filter.mp hv
    exact ⟨v,raw.1,by simpa only [Diagram.columnLabel,beq_iff_eq.mp raw.2] using eq⟩
  · intro v hv w hw same
    have a := columnVertices_column d ok vertical (columnLabel_mem d ok vertical v hv)
    have b := columnVertices_column d ok vertical (columnLabel_mem d ok vertical w hw)
    have j : v.2 = w.2 := a.symm.trans ((congrArg Prod.snd same).trans b)
    have hv' : v ∈ (d.wiringColumn v.2).vertices := List.mem_filter.mpr ⟨hv,by simp⟩
    have hw' : w ∈ (d.wiringColumn v.2).vertices := List.mem_filter.mpr ⟨hw,by simp [j]⟩
    have conn := (getCol v.2).fiber v hv' w hw' (by
      simpa only [Diagram.columnLabel,← j] using same)
    exact conn.map id _ _ (fun _ he => .edge (List.mem_filter.mp he).1)
  · intro e he
    have here : e ∈ (d.wiringColumn e.1.2).wires := List.mem_filter.mpr ⟨he,by simp⟩
    simpa only [Diagram.columnLabel, Diagram.compressColumns, Diagram.compress, ← vertical e he] using
      (getCol e.1.2).wires e here
  · intro _ h
    simp [Diagram.compressColumns] at h

/-- Columnwise wire compression preserves the bracket for diagrams whose
fixed wires stay in a column and whose columns are covered by the list. -/
theorem Diagram.compressColumns_bracket (d : Diagram) (ok : d.Valid)
    (vertical : ∀ e ∈ d.wires, e.1.2 = e.2.2) (columns : List Nat)
    (distinct : columns.Nodup) (covers : ∀ v ∈ d.vertices, v.2 ∈ columns) :
    d.bracket = (d.compressColumns columns).bracket := by
  have p := compressionColumns_projection d ok vertical columns covers
  refine p.bracket_eq ok ⟨columnVertices_nodup d ok vertical columns distinct,rfl,?_⟩
  intro c hc v hv
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hc
  change v ∈ old.ports.map d.columnLabel at hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact p.maps _ (ok.ports old ho hx)

private def columnTable (d : Diagram) (columns : List Nat) : List (Nat × List (List Vertex)) :=
  columns.map fun j => (j,(d.wiringColumn j).wireComponents)

private theorem find_columnTable (d : Diagram) (columns : List Nat) (j : Nat) (h : j ∈ columns) :
    (columnTable d columns).find? (fun entry => entry.1 == j) = some (j,(d.wiringColumn j).wireComponents) := by
  induction columns with
  | nil => simp at h
  | cons k ks ih =>
    by_cases same : k = j
    · subst k
      simp [columnTable]
    · have hfalse : (k == j) = false := by simp [same]
      simp only [columnTable, List.map_cons, List.find?_cons, hfalse]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm same))

/-- Compute the wire components once per column and reuse them for all
crossing ports in that column. -/
def Diagram.compressColumnsCached (d : Diagram) (columns : List Nat) : Diagram :=
  let table := columnTable d columns
  let locate (v : Vertex) : Vertex :=
    match table.find? (fun entry => entry.1 == v.2) with
    | none => v
    | some (_,blocks) => wireLabelFrom blocks List.head! v
  ⟨table.flatMap (fun entry => entry.2.map List.head!),[],d.crossings.map (Crossing.map locate)⟩

theorem Diagram.compressColumnsCached_eq (d : Diagram) (valid : d.Valid) (columns : List Nat)
    (covers : ∀ v ∈ d.vertices, v.2 ∈ columns) : d.compressColumnsCached columns = d.compressColumns columns := by
  let locate (v : Vertex) : Vertex :=
    match (columnTable d columns).find? (fun entry => entry.1 == v.2) with
    | none => v
    | some (_,blocks) => wireLabelFrom blocks List.head! v
  have onPort (v : Vertex) (hv : v ∈ d.vertices) : locate v = d.columnLabel v := by
    simp [locate, find_columnTable d columns v.2 (covers v hv), Diagram.columnLabel, Diagram.wireLabel]
  change Diagram.mk ((columnTable d columns).flatMap (fun entry => entry.2.map List.head!)) []
      (d.crossings.map (Crossing.map locate)) = _
  unfold Diagram.compressColumns
  congr 1
  · simp only [columnTable, List.flatMap_map]
    rfl
  · apply List.map_congr_left
    intro c hc
    have all := valid.ports c hc
    simp [Crossing.map, onPort c.topLeft (all (by simp [Crossing.ports])),
      onPort c.topRight (all (by simp [Crossing.ports])),
      onPort c.bottomLeft (all (by simp [Crossing.ports])),
      onPort c.bottomRight (all (by simp [Crossing.ports]))]

def compressedBraid (b : Braid) : Diagram := (braidDiagram b).compressColumnsCached (List.range (b.gaps+1))

/-- The column-compressed braid gives the exact normalized coefficient. -/
theorem compressedBraid_normalized (b : Braid) :
    (compressedBraid b).normalized (b.word.map fun c => c.sign.exponent).sum = jonesCoefficient b := by
  have covers (v : Vertex) (hv : v ∈ (braidDiagram b).vertices) : v.2 ∈ List.range (b.gaps+1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (mem_closedVertices.mp hv).2)
  have compare := (braidDiagram b).compressColumns_bracket (braidDiagram_valid b) (braidDiagram_vertical b)
    (List.range (b.gaps+1)) List.nodup_range covers
  have cached := (braidDiagram b).compressColumnsCached_eq (braidDiagram_valid b) _ covers
  rw [← braidDiagram_normalized]
  funext e
  simp only [Diagram.normalized, compressedBraid, cached, ← compare]

end Jones.PortBracket
