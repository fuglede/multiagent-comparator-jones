import Proofs.ComponentGraph
import Proofs.SparseLaurent

/-! A label merge implements the component fold on its covered vertices. -/

namespace Jones.ComponentGraph

/-- The nonempty components partition the vertex list by equality of labels. -/
structure LabelPartition (vs : List Vertex) (labels : Vertex → Nat) (cs : Components) : Prop where
  vertices : cs.flatten.Perm vs
  nonempty : ∀ c ∈ cs, c ≠ []
  together : ∀ x ∈ vs, ∀ y ∈ vs, Together cs x y ↔ labels x = labels y

/-- Replace the label of the edge's second endpoint by that of its first. -/
def mergeLabel (labels : Vertex → Nat) (e : Edge) (v : Vertex) : Nat :=
  if labels v = labels e.2 then labels e.1 else labels v

private theorem mergeLabel_eq_iff (labels : Vertex → Nat) (e : Edge) (x y : Vertex) :
    mergeLabel labels e x = mergeLabel labels e y ↔
      labels x = labels y ∨
        (labels x = labels e.1 ∨ labels x = labels e.2) ∧
          (labels y = labels e.1 ∨ labels y = labels e.2) := by
  unfold mergeLabel
  split <;> split <;> grind

private def meets (e : Edge) (c : List Vertex) : Bool :=
  c.contains e.1 || c.contains e.2

private theorem join_eq_filter (e : Edge) (cs : Components) :
    joinComponents cs e = (cs.filter (meets e)).flatten :: cs.filter (not ∘ meets e) := by
  rw [joinComponents,List.partition_eq_filter_filter]
  rfl

private theorem mem_merged_iff (h : LabelPartition vs labels cs) (e : Edge)
    (ha : e.1 ∈ vs) (hb : e.2 ∈ vs) (v : Vertex) (hv : v ∈ vs) :
    v ∈ (cs.filter (meets e)).flatten ↔ labels v = labels e.1 ∨ labels v = labels e.2 := by
  simp only [List.mem_flatten,List.mem_filter,meets,Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨c,⟨hc,hit⟩,hm⟩
    rcases hit with hit | hit
    · exact .inl ((h.together v hv e.1 ha).mp ⟨c,hc,hm,hit⟩)
    · exact .inr ((h.together v hv e.2 hb).mp ⟨c,hc,hm,hit⟩)
  · intro hm
    rcases hm with he | he
    · obtain ⟨c,hc,hv,he⟩ := (h.together v hv e.1 ha).mpr he
      exact ⟨c,⟨hc,.inl he⟩,hv⟩
    · obtain ⟨c,hc,hv,he⟩ := (h.together v hv e.2 hb).mpr he
      exact ⟨c,⟨hc,.inr he⟩,hv⟩

theorem LabelPartition.join (h : LabelPartition vs labels cs) (e : Edge)
    (ha : e.1 ∈ vs) (hb : e.2 ∈ vs) :
    LabelPartition vs (mergeLabel labels e) (joinComponents cs e) := by
  refine ⟨(join_flatten_perm cs e).trans h.vertices, ?_, ?_⟩
  · simpa only [List.foldl_cons,List.foldl_nil] using
      fold_nonempty [e] cs h.nonempty (fun _ hm => by
        rw [List.mem_singleton.mp hm]
        exact h.vertices.mem_iff.mpr ha)
  · intro x hx y hy
    rw [mergeLabel_eq_iff]
    have mx := mem_merged_iff h e ha hb x hx
    have my := mem_merged_iff h e ha hb y hy
    constructor
    · rintro ⟨c,hc,hmx,hmy⟩
      rw [join_eq_filter] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact .inr ⟨mx.mp hmx,my.mp hmy⟩
      · exact .inl ((h.together x hx y hy).mp ⟨c,(List.mem_filter.mp hc).1,hmx,hmy⟩)
    · intro he
      rw [join_eq_filter]
      rcases he with he | ⟨he,hf⟩
      · obtain ⟨c,hc,hmx,hmy⟩ := (h.together x hx y hy).mpr he
        cases eq : meets e c
        · exact ⟨c,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc,by simp [eq]⟩),hmx,hmy⟩
        · exact ⟨_,List.mem_cons_self,
            List.mem_flatten.mpr ⟨c,List.mem_filter.mpr ⟨hc,eq⟩,hmx⟩,
            List.mem_flatten.mpr ⟨c,List.mem_filter.mpr ⟨hc,eq⟩,hmy⟩⟩
      · exact ⟨_,List.mem_cons_self,mx.mpr he,my.mpr hf⟩

private theorem headBang_mem (c : List Vertex) (h : c ≠ []) : c.head! ∈ c := by
  cases c with
  | nil => exact (h rfl).elim
  | cons v c => exact List.mem_cons_self

private theorem nodup_components {cs : Components} (hn : cs.flatten.Nodup)
    (he : ∀ c ∈ cs, c ≠ []) : cs.Nodup := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatten_cons,List.nodup_append] at hn
    rw [List.nodup_cons]
    refine ⟨?_,ih hn.2.1 (fun d hd => he d (List.mem_cons_of_mem _ hd))⟩
    intro hc
    have hh := headBang_mem c (he c List.mem_cons_self)
    exact hn.2.2 _ hh _ (List.mem_flatten.mpr ⟨c,hc,hh⟩) rfl

/-- Each component contributes exactly one label to the deduplicated label list. -/
theorem LabelPartition.length_eq (h : LabelPartition vs labels cs) (hn : vs.Nodup) :
    cs.length = (vs.map labels).eraseDups.length := by
  let root (c : List Vertex) := labels c.head!
  have csNodup := h.vertices.nodup_iff.mpr hn
  have headVertex (c : List Vertex) (hc : c ∈ cs) : c.head! ∈ vs :=
    h.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,headBang_mem c (h.nonempty c hc)⟩)
  have rootsNodup : (cs.map root).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply (nodup_components csNodup h.nonempty).imp_of_mem
    intro c d hc hd distinct same
    apply distinct
    have hx := headBang_mem c (h.nonempty c hc)
    have hy := headBang_mem d (h.nonempty d hd)
    obtain ⟨part,hp,hpc,hpd⟩ := (h.together c.head! (headVertex c hc) d.head! (headVertex d hd)).mpr same
    exact (component_eq_of_mem cs csNodup hc hp hx hpc).trans
      (component_eq_of_mem cs csNodup hp hd hpd hy)
  have sameLabels : (cs.map root).Perm (vs.map labels).eraseDups := by
    apply (List.perm_ext_iff_of_nodup rootsNodup (SparseLaurent.nodup_eraseDups _)).mpr
    intro k
    simp only [List.mem_map,List.mem_eraseDups]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨c.head!,headVertex c hc,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp (h.vertices.mem_iff.mpr hv)
      exact ⟨c,hc,(h.together c.head! (headVertex c hc) v hv).mp
        ⟨c,hc,headBang_mem c (h.nonempty c hc),hm⟩⟩
  simpa only [List.length_map] using sameLabels.length_eq

end Jones.ComponentGraph
