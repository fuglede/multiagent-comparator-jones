import Proofs.ResolutionLabelDegree

/-!
# Changes of circle label degree under a single bridge

A cut saddle is restored either by leaving its two cut components
separate or by joining them. The components away from the bridge
contribute equally to both label degrees.
-/

namespace Jones.Khovanov.ResolutionLabelDegree

open ComponentGraph DirectedCutComponents CutPermutation

structure Bridge where
  vertices : List Vertex
  edges : List Edge
  a : Vertex
  b : Vertex
  nodup : vertices.Nodup
  valid : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices
  a_mem : a ∈ vertices
  b_mem : b ∈ vertices
  separate : ¬ Connected edges a b

namespace Bridge

variable (bridge : Bridge)

def joined : List Edge := bridge.edges ++ [(bridge.a, bridge.b)]

def incident (bridge : Bridge) (c : List Vertex) : Bool :=
  c.contains bridge.a || c.contains bridge.b

theorem mem_incident (c : List Vertex) :
    bridge.incident c = true ↔ bridge.a ∈ c ∨ bridge.b ∈ c := by
  simp [incident]

theorem joined_valid {e : Edge} (he : e ∈ bridge.joined) :
    e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices := by
  rcases List.mem_append.mp he with he | he
  · exact bridge.valid e he
  · cases List.mem_singleton.mp he
    exact ⟨bridge.a_mem,bridge.b_mem⟩

theorem connected_join : Connected bridge.joined bridge.a bridge.b :=
  .edge (List.mem_append_right _ (.head _))

theorem lift {x y : Vertex} (h : Connected bridge.edges x y) :
    Connected bridge.joined x y := by
  induction h with
  | refl _ => exact .refl _
  | edge he => exact .edge (List.mem_append_left _ he)
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

def Affected (x : Vertex) : Prop :=
  Connected bridge.edges bridge.a x ∨ Connected bridge.edges bridge.b x

theorem affected_join {x y : Vertex} (path : Connected bridge.joined x y) :
    bridge.Affected x ↔ bridge.Affected y := by
  induction path with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | edge hm =>
    rcases List.mem_append.mp hm with hm | hm
    · have h := Connected.edge hm
      exact ⟨fun p => p.elim (fun q => .inl (q.trans h)) (fun q => .inr (q.trans h)),
        fun p => p.elim (fun q => .inl (q.trans h.symm)) (fun q => .inr (q.trans h.symm))⟩
    · cases List.mem_singleton.mp hm
      exact ⟨fun _ => .inr (.refl _), fun _ => .inl (.refl _)⟩

private theorem join_eq (cs : Components) :
    joinComponents cs (bridge.a,bridge.b) =
      (cs.filter bridge.incident).flatten :: cs.filter (fun c => !bridge.incident c) := by
  unfold joinComponents
  rw [List.partition_eq_filter_filter]
  rfl

private theorem sum_eq_of_perm {left right : List Int} (p : left.Perm right) :
    left.sum = right.sum := by
  simp only [List.sum_eq_foldr]
  exact p.foldr_eq' (fun x _ y _ z => by omega) 0

/-- Only the two incident components contribute a change of weight. -/
theorem totalWeight_join {fine coarse : Vertex → Bool}
    (fineColor : Coloring bridge.edges fine) (coarseColor : Coloring bridge.joined coarse)
    (same : ∀ x, ¬bridge.Affected x → fine x = coarse x) :
    totalWeight (componentsOf bridge.vertices bridge.edges) fine + labelWeight (coarse bridge.a) =
      totalWeight (componentsOf bridge.vertices bridge.joined) coarse +
        labelWeight (fine bridge.a) + labelWeight (fine bridge.b) := by
  let cs := componentsOf bridge.vertices bridge.edges
  let near := cs.filter bridge.incident
  let rest := cs.filter (fun c => !bridge.incident c)
  have flat := componentsOf_flatten bridge.vertices bridge.edges
  have nd := flat.nodup_iff.mpr bridge.nodup
  have nonempty := componentsOf_nonempty bridge.valid
  obtain ⟨ca,hca,hA⟩ := List.mem_flatten.mp (flat.mem_iff.mpr bridge.a_mem)
  obtain ⟨cb,hcb,hB⟩ := List.mem_flatten.mp (flat.mem_iff.mpr bridge.b_mem)
  have sep : ca ≠ cb := fun eq => bridge.separate
    ((together_fold_iff_connected _ _ bridge.nodup bridge.valid bridge.a_mem).mp
      ⟨ca,hca,hA,eq.symm ▸ hB⟩)
  have near_perm : near.Perm [ca,cb] := by
    apply (List.perm_ext_iff_of_nodup ((blocks_nodup_of_flatten _ nd nonempty).filter _) (by simp [sep])).mpr
    intro c
    simp only [List.mem_filter, bridge.mem_incident, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hc,hm | hm⟩
      · exact .inl (component_eq_of_mem _ nd hc hca hm hA)
      · exact .inr (component_eq_of_mem _ nd hc hcb hm hB)
    · rintro (rfl | rfl)
      · exact ⟨hca, .inl hA⟩
      · exact ⟨hcb, .inr hB⟩
  have away : totalWeight rest fine = totalWeight rest coarse := by
    unfold totalWeight
    congr 1
    apply List.map_congr_left
    intro c hc
    obtain ⟨hC,hcut⟩ := List.mem_filter.mp hc
    obtain ⟨hcA,hcB⟩ : bridge.a ∉ c ∧ bridge.b ∉ c := by
      simpa [incident] using hcut
    have head := block_head_mem (nonempty c hC)
    have noPath (x : Vertex) (hx : x ∈ bridge.vertices) (hn : x ∉ c)
        (he : Connected bridge.edges x (c.headD (0,0))) : False := by
      obtain ⟨d,hd,hxd,hcd⟩ := (together_fold_iff_connected _ _ bridge.nodup bridge.valid hx).mpr he
      have eq := component_eq_of_mem _ nd hd hC hcd head
      exact hn (eq ▸ hxd)
    exact congrArg labelWeight (same _ (fun h => h.elim
      (noPath bridge.a bridge.a_mem hcA) (noPath bridge.b bridge.b_mem hcB)))
  have fine_eq : totalWeight cs fine =
      labelWeight (fine bridge.a) + labelWeight (fine bridge.b) + totalWeight rest fine := by
    unfold totalWeight
    have fineParts := sum_eq_of_perm ((List.filter_append_perm bridge.incident cs).map (blockWeight fine))
    change ((near ++ rest).map (blockWeight fine)).sum = _ at fineParts
    rw [← fineParts, List.map_append, List.sum_append, sum_eq_of_perm (near_perm.map (blockWeight fine))]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, blockWeight,
      block_head_color bridge.nodup bridge.valid fineColor hca hA,
      block_head_color bridge.nodup bridge.valid fineColor hcb hB]
  have coarse_eq : totalWeight (componentsOf bridge.vertices bridge.joined) coarse =
      labelWeight (coarse bridge.a) + totalWeight rest coarse := by
    have hj : componentsOf bridge.vertices bridge.joined = near.flatten :: rest := by
      simp only [componentsOf, joined, List.foldl_append, List.foldl_cons, List.foldl_nil, bridge.join_eq]
      rfl
    have ha : bridge.a ∈ near.flatten := List.mem_flatten.mpr
      ⟨ca,List.mem_filter.mpr ⟨hca,(bridge.mem_incident _).mpr (.inl hA)⟩,hA⟩
    have hm : near.flatten ∈ componentsOf bridge.vertices bridge.joined := by rw [hj]; exact .head _
    have head := block_head_color bridge.nodup (fun _ => bridge.joined_valid) coarseColor hm ha
    rw [hj, totalWeight, List.map_cons, List.sum_cons]
    change labelWeight (coarse (near.flatten.headD (0, 0))) + totalWeight rest coarse = _
    rw [head]
  rw [fine_eq, coarse_eq, away]
  omega

end Bridge

end Jones.Khovanov.ResolutionLabelDegree
