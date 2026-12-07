import Proofs.BraidSaddleConnectivity

/-! A bridge joins two blocks and leaves the other blocks equal as vertex sets. -/

namespace Jones.Khovanov.ResolutionLabelDegree

open ComponentGraph DirectedCutComponents ResolutionComponents SmoothingOrientation
open BraidSaddleConnectivity

namespace Bridge

variable (bridge : Bridge)

private theorem drop_bridge {x y : Vertex} (h : Connected bridge.joined x y) :
    ¬bridge.Affected x → Connected bridge.edges x y := by
  induction h with
  | refl _ => exact fun _ => .refl _
  | edge he =>
    intro hx
    rcases List.mem_append.mp he with he | he
    · exact .edge he
    · cases List.mem_singleton.mp he
      exact (hx (.inl (.refl _))).elim
  | symm path ih =>
    intro hx
    exact (ih (fun hy => hx ((bridge.affected_join path).mp hy))).symm
  | trans left _ ih₁ ih₂ =>
    intro hx
    exact (ih₁ hx).trans (ih₂ (fun hm => hx ((bridge.affected_join left).mpr hm)))

theorem joined_iff {x y : Vertex} :
    Connected bridge.joined x y ↔ Connected bridge.edges x y ∨
      bridge.Affected x ∧ bridge.Affected y := by
  constructor
  · intro h
    by_cases hx : bridge.Affected x
    · exact .inr ⟨hx, (bridge.affected_join h).mp hx⟩
    · exact .inl (bridge.drop_bridge h hx)
  · rintro (h | ⟨hx,hy⟩)
    · exact bridge.lift h
    · have connect (p : Vertex) (hp : bridge.Affected p) : Connected bridge.joined bridge.a p :=
        hp.elim bridge.lift (fun h => bridge.connected_join.trans (bridge.lift h))
      exact (connect x hx).symm.trans (connect y hy)

/-- The order-independent component data used by the diagnostic
circle matcher. -/
def HasSingleJoin (fs cs : Components) (a b : Vertex) : Prop :=
  ∃ aBlock ∈ fs, ∃ bBlock ∈ fs, ∃ joinedBlock ∈ cs,
    a ∈ aBlock ∧ b ∈ bBlock ∧ aBlock ≠ bBlock ∧
    (∀ x, x ∈ joinedBlock ↔ x ∈ aBlock ∨ x ∈ bBlock) ∧
    (∀ f ∈ fs, f ⊆ joinedBlock ↔ f = aBlock ∨ f = bBlock) ∧
    (∀ f ∈ fs, ∃ c ∈ cs, f ⊆ c ∧ ∀ d ∈ cs, f ⊆ d → d = c) ∧
    (∀ c ∈ cs, c ≠ joinedBlock →
      ∃ f ∈ fs, (∀ x, x ∈ c ↔ x ∈ f) ∧ ∀ g ∈ fs, g ⊆ c → g = f)

/-- An indexed matcher can use containment of vertex sets. There is one
coarse block obtained by joining two distinct fine blocks; other coarse
blocks have the same vertices as a unique fine block. -/
theorem coarsening_of_connectivity {fine coarse : List Edge}
    (fineValid : ∀ e ∈ fine, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices)
    (coarseValid : ∀ e ∈ coarse, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices)
    (fineConnect : ∀ x y, Connected fine x y ↔ Connected bridge.edges x y)
    (coarseConnect : ∀ x y, Connected coarse x y ↔ Connected bridge.joined x y) :
    HasSingleJoin (componentsOf bridge.vertices fine) (componentsOf bridge.vertices coarse)
      bridge.a bridge.b := by
  let fs := componentsOf bridge.vertices fine
  let cs := componentsOf bridge.vertices coarse
  have fFlat := componentsOf_flatten bridge.vertices fine
  have cFlat := componentsOf_flatten bridge.vertices coarse
  have fNodup := fFlat.nodup_iff.mpr bridge.nodup
  have cNodup := cFlat.nodup_iff.mpr bridge.nodup
  have hf (x y : Vertex) (hx : x ∈ bridge.vertices) :
      Together fs x y ↔ Connected bridge.edges x y :=
    (together_fold_iff_connected fine bridge.vertices bridge.nodup fineValid hx).trans (fineConnect x y)
  have hc (x y : Vertex) (hx : x ∈ bridge.vertices) :
      Together cs x y ↔ Connected bridge.joined x y :=
    (together_fold_iff_connected coarse bridge.vertices bridge.nodup coarseValid hx).trans (coarseConnect x y)
  have fGrid {f : List Vertex} {x : Vertex} (hm : f ∈ fs) (hx : x ∈ f) :
      x ∈ bridge.vertices := fFlat.mem_iff.mp (List.mem_flatten.mpr ⟨f,hm,hx⟩)
  have cGrid {c : List Vertex} {x : Vertex} (hm : c ∈ cs) (hx : x ∈ c) :
      x ∈ bridge.vertices := cFlat.mem_iff.mp (List.mem_flatten.mpr ⟨c,hm,hx⟩)
  have inFine {f : List Vertex} {x : Vertex} (hm : f ∈ fs) (hx : x ∈ f) (y : Vertex) :
      y ∈ f ↔ Connected bridge.edges x y := by
    refine ⟨fun hy => (hf x y (fGrid hm hx)).mp ⟨f,hm,hx,hy⟩, ?_⟩
    intro hy
    obtain ⟨g,hg,hx',hy'⟩ := (hf x y (fGrid hm hx)).mpr hy
    exact component_eq_of_mem _ fNodup hg hm hx' hx ▸ hy'
  have inCoarse {c : List Vertex} {x : Vertex} (hm : c ∈ cs) (hx : x ∈ c) (y : Vertex) :
      y ∈ c ↔ Connected bridge.joined x y := by
    refine ⟨fun hy => (hc x y (cGrid hm hx)).mp ⟨c,hm,hx,hy⟩, ?_⟩
    intro hy
    obtain ⟨d,hd,hx',hy'⟩ := (hc x y (cGrid hm hx)).mpr hy
    exact component_eq_of_mem _ cNodup hd hm hx' hx ▸ hy'
  obtain ⟨fa,hfa,ha⟩ := List.mem_flatten.mp (fFlat.mem_iff.mpr bridge.a_mem)
  obtain ⟨fb,hfb,hb⟩ := List.mem_flatten.mp (fFlat.mem_iff.mpr bridge.b_mem)
  obtain ⟨cj,hcj,haj⟩ := List.mem_flatten.mp (cFlat.mem_iff.mpr bridge.a_mem)
  have sep : fa ≠ fb := fun eq => bridge.separate ((inFine hfa ha _).mp (eq.symm ▸ hb))
  have joinedMembers (x : Vertex) : x ∈ cj ↔ x ∈ fa ∨ x ∈ fb := by
    rw [inCoarse hcj haj, inFine hfa ha, inFine hfb hb, bridge.joined_iff]
    exact ⟨fun h => h.elim Or.inl And.right, fun h => .inr ⟨.inl (.refl _),h⟩⟩
  refine ⟨fa,hfa,fb,hfb,cj,hcj,ha,hb,sep,joinedMembers,?_,?_,?_⟩
  · intro f hf
    constructor
    · intro sub
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (componentsOf_nonempty fineValid f hf)
      rcases (joinedMembers x).mp (sub hx) with ha' | hb'
      · exact .inl (component_eq_of_mem _ fNodup hf hfa hx ha')
      · exact .inr (component_eq_of_mem _ fNodup hf hfb hx hb')
    · rintro (rfl | rfl) x hx
      · exact (joinedMembers x).mpr (.inl hx)
      · exact (joinedMembers x).mpr (.inr hx)
  · intro f hm
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (componentsOf_nonempty fineValid f hm)
    obtain ⟨c,hc,hxc⟩ := List.mem_flatten.mp (cFlat.mem_iff.mpr (fGrid hm hx))
    refine ⟨c,hc,?_,fun d hd sub => component_eq_of_mem _ cNodup hd hc (sub hx) hxc⟩
    intro y hy
    exact (inCoarse hc hxc y).mpr (bridge.lift ((inFine hm hx y).mp hy))
  · intro c hm hc
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (componentsOf_nonempty coarseValid c hm)
    have notAffected : ¬bridge.Affected x := by
      intro hx'
      have xj := (joinedMembers x).mpr (hx'.imp (inFine hfa ha x).mpr (inFine hfb hb x).mpr)
      exact hc (component_eq_of_mem _ cNodup hm hcj hx xj)
    obtain ⟨f,hf,hxf⟩ := List.mem_flatten.mp (fFlat.mem_iff.mpr (cGrid hm hx))
    have same y : y ∈ c ↔ y ∈ f := by
      rw [inCoarse hm hx, inFine hf hxf, bridge.joined_iff]
      exact ⟨fun h => h.elim id (fun hn => (notAffected hn.1).elim), Or.inl⟩
    refine ⟨f,hf,same,?_⟩
    intro g hg sub
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (componentsOf_nonempty fineValid g hg)
    exact component_eq_of_mem _ fNodup hg hf hy ((same y).mp (sub hy))

theorem coarsening_count {fine coarse : List Edge}
    (fineValid : ∀ e ∈ fine, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices)
    (coarseValid : ∀ e ∈ coarse, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices)
    (fineConnect : ∀ x y, Connected fine x y ↔ Connected bridge.edges x y)
    (coarseConnect : ∀ x y, Connected coarse x y ↔ Connected bridge.joined x y) :
    (componentsOf bridge.vertices coarse).length + 1 =
      (componentsOf bridge.vertices fine).length := by
  change graphComponentCount _ coarse + 1 = graphComponentCount _ fine
  rw [graphComponentCount_congr _ _ _ bridge.nodup coarseValid (fun _ => bridge.joined_valid) coarseConnect,
    graphComponentCount_congr _ _ _ bridge.nodup fineValid bridge.valid fineConnect]
  exact graphComponentCount_append_bridge _ _ bridge.nodup bridge.valid
    bridge.a_mem bridge.b_mem bridge.separate

end Bridge

/-- Every single braid smoothing change creates precisely the containment
pattern expected by the diagnostic circle matcher, in the merge or
split direction. The exact counts select the same direction. -/
theorem braid_saddle_coarsening (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) :
    let a := source r i.val
    let b := source r (i.val + 1)
    let before := closedComponents (rows.map toRouting)
    let after := closedComponents ((rows.set r (i,!p)).map toRouting)
    (after.length + 1 = before.length ∧ Bridge.HasSingleJoin before after a b) ∨
      (before.length + 1 = after.length ∧ Bridge.HasSingleJoin after before a b) := by
  let bridge := switchBridge rows spec
  let changed := rows.set r (i,!p)
  have oldValid : ∀ e ∈ graph rows, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices := by
    intro e he
    change e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length
    simpa only [List.length_map] using closedEdges_endpoints he
  have newValid : ∀ e ∈ graph changed, e.1 ∈ bridge.vertices ∧ e.2 ∈ bridge.vertices := by
    intro e he
    change e.1 ∈ closedVertices n rows.length ∧ e.2 ∈ closedVertices n rows.length
    simpa only [List.length_map, changed, List.length_set] using closedEdges_endpoints he
  have beforeEq : componentsOf bridge.vertices (graph rows) = closedComponents (rows.map toRouting) := by
    simp [bridge,switchBridge,componentsOf,graph,closedComponents]
  have afterEq : componentsOf bridge.vertices (graph changed) = closedComponents (changed.map toRouting) := by
    simp [bridge,switchBridge,componentsOf,graph,closedComponents,changed]
  rcases switch_connectivity rows spec with ⟨old,new⟩ | ⟨old,new⟩
  · have count := bridge.coarsening_count oldValid newValid old new
    have parts := bridge.coarsening_of_connectivity oldValid newValid old new
    rw [beforeEq,afterEq] at count parts
    exact .inl ⟨count,parts⟩
  · have count := bridge.coarsening_count newValid oldValid new old
    have parts := bridge.coarsening_of_connectivity newValid oldValid new old
    rw [beforeEq,afterEq] at count parts
    exact .inr ⟨count,parts⟩

end Jones.Khovanov.ResolutionLabelDegree
