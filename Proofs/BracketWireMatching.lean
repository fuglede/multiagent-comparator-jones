import Proofs.BracketWireProjection

/-! When fixed wires pair up all ports, each wire can be compressed into
its initial port. -/

namespace Jones.PortBracket

open ComponentGraph

def wireEndpoints (wires : List Edge) : List Vertex := wires.flatMap fun e => [e.1,e.2]

theorem wireEndpoints_zip_perm (a b : List Vertex) (len : a.length = b.length) :
    (wireEndpoints (a.zip b)).Perm (a ++ b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [wireEndpoints]
  | cons u a ih =>
    cases b with
    | nil => simp at len
    | cons v b =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      simp only [List.zip_cons_cons, wireEndpoints, List.flatMap_cons, List.cons_append, List.nil_append]
      have h : (a ++ v :: b).Perm (v :: (a ++ b)) := List.perm_middle
      exact ((ih b len).cons v |>.cons u).trans
        (h.symm.cons u)

private theorem first_sublist (es : List Edge) : (es.map Prod.fst).Sublist (wireEndpoints es) := by
  induction es with
  | nil => exact .slnil
  | cons e es ih => exact .cons_cons _ (.cons _ ih)

private theorem second_sublist (es : List Edge) : (es.map Prod.snd).Sublist (wireEndpoints es) := by
  induction es with
  | nil => exact .slnil
  | cons e es ih => exact .cons _ (.cons_cons _ ih)

private theorem ends_disjoint (es : List Edge) (nodup : (wireEndpoints es).Nodup) (v : Vertex) :
    v ∈ es.map Prod.fst → v ∉ es.map Prod.snd := by
  induction es with
  | nil => simp
  | cons e tail ih =>
    change (e.1 :: e.2 :: wireEndpoints tail).Nodup at nodup
    rw [List.nodup_cons, List.nodup_cons] at nodup
    intro hf hs
    rcases List.mem_cons.mp hf with eq | hf
    · subst v
      rcases List.mem_cons.mp hs with eq | hs
      · exact nodup.1 (List.mem_cons.mpr (.inl eq))
      · exact nodup.1 (List.mem_cons_of_mem _ ((second_sublist tail).subset hs))
    · rcases List.mem_cons.mp hs with eq | hs
      · subst v
        exact nodup.2.1 ((first_sublist tail).subset hf)
      · exact ih nodup.2.2 hf hs

private theorem eq_of_same_end (es : List Edge) (nodup : (es.map Prod.snd).Nodup)
    {a b : Edge} (ha : a ∈ es) (hb : b ∈ es) (same : a.2 = b.2) : a = b := by
  induction es with
  | nil => simp at ha
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · rfl
    · exact (nodup.1 (List.mem_map.mpr ⟨b,inB,same.symm⟩)).elim
    · exact (nodup.1 (List.mem_map.mpr ⟨a,inA,same⟩)).elim
    · exact ih nodup.2 inA inB

def initialPort (es : List Edge) (v : Vertex) : Vertex :=
  match es.find? (fun e => e.2 == v) with
  | none => v
  | some e => e.1

private theorem initialPort_start (es : List Edge) (nodup : (wireEndpoints es).Nodup)
    {e : Edge} (he : e ∈ es) : initialPort es e.1 = e.1 := by
  unfold initialPort
  cases h : es.find? (fun edge => edge.2 == e.1) with
  | none => rfl
  | some edge =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun edge : Edge => edge.2 == e.1) h)
    exact (ends_disjoint es nodup e.1 (List.mem_map_of_mem he)
      (List.mem_map.mpr ⟨edge,List.mem_of_find?_eq_some h,same⟩)).elim

private theorem initialPort_end (es : List Edge) (nodup : (wireEndpoints es).Nodup)
    {e : Edge} (he : e ∈ es) : initialPort es e.2 = e.1 := by
  unfold initialPort
  cases h : es.find? (fun edge => edge.2 == e.2) with
  | none => exact ((List.find?_eq_none.mp h e he) (by simp)).elim
  | some edge =>
    have same := beq_iff_eq.mp (List.find?_some (p := fun edge : Edge => edge.2 == e.2) h)
    rw [eq_of_same_end es ((second_sublist es).nodup nodup) (List.mem_of_find?_eq_some h) he same]

def Diagram.compressMatching (d : Diagram) : Diagram :=
  ⟨d.wires.map Prod.fst,[],d.crossings.map (Crossing.map (initialPort d.wires))⟩

theorem Diagram.compressMatching_nodup (d : Diagram) (nodup : d.vertices.Nodup)
    (cover : (wireEndpoints d.wires).Perm d.vertices) : d.compressMatching.vertices.Nodup :=
  (first_sublist d.wires).nodup (cover.nodup_iff.mpr nodup)

theorem Diagram.compressMatching_bracket (d : Diagram) (valid : d.Valid)
    (cover : (wireEndpoints d.wires).Perm d.vertices) : d.bracket = d.compressMatching.bracket := by
  have nd := cover.nodup_iff.mpr valid.nodup
  have ndFirst := (first_sublist d.wires).nodup nd
  have sub : d.wires.map Prod.fst ⊆ d.vertices := fun _ h => cover.mem_iff.mp ((first_sublist d.wires).subset h)
  have fix : ∀ v ∈ d.wires.map Prod.fst, initialPort d.wires v = v := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hv
    exact initialPort_start d.wires nd he
  have side (v : Vertex) (hv : v ∈ d.vertices) : ∃ e ∈ d.wires, v = e.1 ∨ v = e.2 := by
    obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp (cover.mem_iff.mpr hv)
    exact ⟨e,he,by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hm⟩
  have maps : ∀ v ∈ d.vertices, initialPort d.wires v ∈ d.wires.map Prod.fst := by
    intro v hv
    obtain ⟨e,he,rfl | rfl⟩ := side v hv
    · rw [initialPort_start d.wires nd he]
      exact List.mem_map_of_mem he
    · rw [initialPort_end d.wires nd he]
      exact List.mem_map_of_mem he
  have paths : ∀ v ∈ d.vertices, Connected d.wires v (initialPort d.wires v) := by
    intro v hv
    obtain ⟨e,he,rfl | rfl⟩ := side v hv
    · rw [initialPort_start d.wires nd he]
      exact .refl _
    · rw [initialPort_end d.wires nd he]
      exact (Connected.edge he).symm
  have reduced := d.retractWires_bracket _ _ valid ndFirst sub fix maps paths
  have noWires : ((d.retractWires (d.wires.map Prod.fst) (initialPort d.wires)).wires) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    simp [mapEdge, initialPort_start d.wires nd he, initialPort_end d.wires nd he]
  have same : d.retractWires (d.wires.map Prod.fst) (initialPort d.wires) = d.compressMatching := by
    change Diagram.mk _ _ _ = Diagram.mk _ [] _
    congr 1
  rwa [same] at reduced

end Jones.PortBracket
