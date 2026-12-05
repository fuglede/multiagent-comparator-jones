import Proofs.GraphComponentProjection

namespace Jones.DirectedCutComponents

open ComponentGraph

/-- Reordering the listed vertices has no effect on a component count. -/
theorem graphComponentCount_vertex_perm {vs ws : List Vertex} {edges : List Edge}
    (nd : vs.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs) (perm : vs.Perm ws) :
    graphComponentCount vs edges = graphComponentCount ws edges := by
  apply graphComponentCount_eq_of_projection vs ws edges edges nd (perm.nodup_iff.mp nd) valid
    (fun e he => ⟨perm.mem_iff.mp (valid e he).1,perm.mem_iff.mp (valid e he).2⟩) id
  · exact fun _ => perm.mem_iff.mp
  · exact fun y hy => ⟨y,perm.mem_iff.mpr hy,rfl⟩
  · intro x _ y _ same
    have eq : x = y := same
    subst y
    exact .refl _
  · exact fun _ he => .edge he
  · intro e he
    exact ⟨e.1,(valid e he).1,e.2,(valid e he).2,rfl,rfl,.edge he⟩

/-- An encoding with a left inverse preserves the component count. -/
theorem graphComponentCount_encode (vs : List Vertex) (edges : List Edge) (enc dec : Vertex → Vertex)
    (inverse : ∀ a, dec (enc a) = a) (nd : vs.Nodup)
    (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs) :
    graphComponentCount (vs.map enc) (edges.map fun e => (enc e.1,enc e.2)) = graphComponentCount vs edges := by
  have encodedND : (vs.map enc).Nodup := List.pairwise_map.mpr (nd.imp (fun ne eq => ne (by
    have same := congrArg dec eq
    simpa only [inverse] using same)))
  apply graphComponentCount_eq_of_projection _ _ _ _ encodedND nd
    (fun e he => by
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      exact ⟨List.mem_map_of_mem (valid f hf).1,List.mem_map_of_mem (valid f hf).2⟩) valid dec
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rwa [inverse]
  · intro a ha
    exact ⟨enc a,List.mem_map_of_mem ha,inverse a⟩
  · intro x hx y hy same
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    rw [inverse,inverse] at same
    subst b
    exact .refl _
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    rw [inverse,inverse]
    exact .edge hf
  · intro e he
    exact ⟨enc e.1,List.mem_map_of_mem (valid e he).1,enc e.2,List.mem_map_of_mem (valid e he).2,
      inverse _,inverse _,.edge (List.mem_map_of_mem he)⟩

private theorem path_on_side {vs ws : List Vertex} {left right : List Edge}
    (lv : ∀ e ∈ left, e.1 ∈ vs ∧ e.2 ∈ vs) (rv : ∀ e ∈ right, e.1 ∈ ws ∧ e.2 ∈ ws)
    (off : ∀ x ∈ vs, x ∉ ws) {a b : Vertex} (h : Connected (left ++ right) a b) :
    (a ∈ vs ↔ b ∈ vs) ∧ (a ∈ vs → Connected left a b) := by
  induction h with
  | refl => exact ⟨Iff.rfl,fun _ => .refl _⟩
  | edge he =>
    rcases List.mem_append.mp he with le | ri
    · obtain ⟨ha,hb⟩ := lv _ le
      exact ⟨⟨fun _ => hb,fun _ => ha⟩,fun _ => .edge le⟩
    · obtain ⟨ha,hb⟩ := rv _ ri
      exact ⟨⟨fun h => (off _ h ha).elim,fun h => (off _ h hb).elim⟩,fun h => (off _ h ha).elim⟩
  | symm _ ih => exact ⟨ih.1.symm,fun h => (ih.2 (ih.1.mpr h)).symm⟩
  | trans _ _ left' right' =>
    exact ⟨left'.1.trans right'.1,fun h => (left'.2 h).trans (right'.2 (left'.1.mp h))⟩

/-- The component counts of two disjoint graphs add. -/
theorem graphComponentCount_disjoint (vs ws : List Vertex) (left right : List Edge)
    (nv : vs.Nodup) (nw : ws.Nodup)
    (lv : ∀ e ∈ left, e.1 ∈ vs ∧ e.2 ∈ vs) (rv : ∀ e ∈ right, e.1 ∈ ws ∧ e.2 ∈ ws)
    (off : ∀ x ∈ vs, x ∉ ws) :
    graphComponentCount (vs ++ ws) (left ++ right) =
      graphComponentCount vs left + graphComponentCount ws right := by
  let full := (left ++ right).foldl joinComponents (singletons (vs ++ ws))
  let a := left.foldl joinComponents (singletons vs)
  let b := right.foldl joinComponents (singletons ws)
  have joined : (vs ++ ws).Nodup := List.nodup_append.mpr
    ⟨nv,nw,fun x hx y hy eq => off x hx (eq.symm ▸ hy)⟩
  have allValid (e : Edge) (he : e ∈ left ++ right) : e.1 ∈ vs ++ ws ∧ e.2 ∈ vs ++ ws := by
    rcases List.mem_append.mp he with l | r
    · obtain ⟨x,y⟩ := lv e l
      exact ⟨List.mem_append_left _ x,List.mem_append_left _ y⟩
    · obtain ⟨x,y⟩ := rv e r
      exact ⟨List.mem_append_right _ x,List.mem_append_right _ y⟩
  have flatFull : full.flatten.Perm (vs ++ ws) := fold_flatten_vertices _ _
  have flatParts : (a ++ b).flatten.Perm (vs ++ ws) := by
    rw [List.flatten_append]
    exact (fold_flatten_vertices vs left).append (fold_flatten_vertices ws right)
  have partsNonempty (c : List Vertex) (hc : c ∈ a ++ b) : c ≠ [] :=
    (List.mem_append.mp hc).elim (flat_fold_nonempty _ _ lv c) (flat_fold_nonempty _ _ rv c)
  change full.length = a.length + b.length
  rw [← List.length_append]
  apply partition_length_congr _ _ (flatFull.nodup_iff.mpr joined) (flatParts.nodup_iff.mpr joined)
    (flat_fold_nonempty _ _ allValid) partsNonempty
  intro x y
  constructor
  · intro together
    obtain ⟨c,hc,hx,hy⟩ := together
    have valid := flatFull.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hx⟩)
    have path := (together_fold_iff_connected _ _ joined allValid valid).mp ⟨c,hc,hx,hy⟩
    rcases List.mem_append.mp valid with l | r
    · have step := (path_on_side lv rv off path).2 l
      obtain ⟨p,hp,hx,hy⟩ := (together_fold_iff_connected _ _ nv lv l).mpr step
      exact ⟨p,List.mem_append_left _ hp,hx,hy⟩
    · have flip : Connected (right ++ left) x y := path.map id _ _ (fun _ hm =>
        .edge (List.perm_append_comm.mem_iff.mp hm))
      have step := (path_on_side rv lv (fun x hx hy => off x hy hx) flip).2 r
      obtain ⟨p,hp,hx,hy⟩ := (together_fold_iff_connected _ _ nw rv r).mpr step
      exact ⟨p,List.mem_append_right _ hp,hx,hy⟩
  · rintro ⟨c,hc,hx,hy⟩
    rcases List.mem_append.mp hc with l | r
    · have valid := (fold_flatten_vertices vs left).mem_iff.mp (List.mem_flatten.mpr ⟨c,l,hx⟩)
      have path := (together_fold_iff_connected _ _ nv lv valid).mp ⟨c,l,hx,hy⟩
      exact (together_fold_iff_connected _ _ joined allValid (List.mem_append_left _ valid)).mpr
        (path.map id _ _ (fun _ hm => .edge (List.mem_append_left _ hm)))
    · have valid := (fold_flatten_vertices ws right).mem_iff.mp (List.mem_flatten.mpr ⟨c,r,hx⟩)
      have path := (together_fold_iff_connected _ _ nw rv valid).mp ⟨c,r,hx,hy⟩
      exact (together_fold_iff_connected _ _ joined allValid (List.mem_append_right _ valid)).mpr
        (path.map id _ _ (fun _ hm => .edge (List.mem_append_right _ hm)))

end Jones.DirectedCutComponents
