import ArborescentTopology.CutPartition

/-!
# A single torus cut gives exactly two connected compact pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {l : Torus → X} {r : Torus → Y} {p : X → W} {q : Y → W}

theorem Joint.symm (d : Joint l r p q) : Joint r l q p := by
  refine ⟨d.right,d.left,fun x y => ?_⟩
  rw [eq_comm,d.meet]
  exact exists_congr fun _ => and_comm

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W] in
theorem Spans.symm (s : Spans p q) : Spans q p := fun w => (s w).symm

variable [CompactSpace X] [CompactSpace Y] [T2Space W] [PreconnectedSpace W]

theorem Joint.empty_side (d : Joint l r p q) (s : Spans p q) {U : Set X}
    (h : IsClopen U) (t : ∀ z, l z ∉ U) : U = ∅ := by
  have e : (p '' U)ᶜ = p '' Uᶜ ∪ Set.range q := by
    ext w
    constructor
    · intro a
      rcases s w with ⟨x,rfl⟩|b
      · exact .inl ⟨x,fun z => a ⟨x,z,rfl⟩,rfl⟩
      exact .inr b
    rintro (⟨x,b,rfl⟩|⟨y,rfl⟩) ⟨z,h,j⟩
    · exact b (d.left.injective j ▸ h)
    obtain ⟨a,rfl,_⟩ := (d.meet _ _).mp j
    exact t _ h
  have c : IsClopen (p '' U) := by
    refine ⟨(h.isClosed.isCompact.image d.left.continuous).isClosed,?_⟩
    apply isClosed_compl_iff.mp
    rw [e]
    exact (h.compl.isClosed.isCompact.image d.left.continuous).isClosed.union
      (isCompact_range d.right.continuous).isClosed
  rcases isClopen_iff.mp c with a|a
  · exact Set.image_eq_empty.mp a
  have b : p (l 0) ∈ p '' U := by rw [a];trivial
  exact (t 0 (d.left.injective.mem_set_image.mp b)).elim

theorem Joint.connected (d : Joint l r p q) (s : Spans p q) (u : Continuous l) :
    ConnectedSpace X := by
  refine connectedSpace_iff_clopen.mpr ⟨⟨l 0⟩,fun U h => ?_⟩
  rcases isClopen_iff.mp (h.preimage u) with a|a
  · exact .inl (d.empty_side s h (fun t => show t ∉ l ⁻¹' U by rw [a];simp))
  right
  suffices Uᶜ = ∅ by simpa using congrArg (fun S : Set X => Sᶜ) this
  apply d.empty_side s h.compl
  intro t b
  exact b (show t ∈ l ⁻¹' U by rw [a];trivial)

omit [PreconnectedSpace W] in
theorem Cut.sides [T2Space X] {f : X → W} {i j : Torus → X}
    (d : Cut f i j) (m : ClosedThree W) (w : W)
    (a : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    ∃ U : Set X, IsClopen U ∧ ConnectedSpace U ∧ ConnectedSpace ↥(Uᶜ) ∧
      ∃ (l : Torus → U) (r : Torus → ↥(Uᶜ)), IsEmbedding l ∧ IsEmbedding r ∧
        (∀ t, (l t).val = i t) ∧ (∀ t, (r t).val = j t) ∧
        Joint l r (restrictCut f U) (restrictCut f Uᶜ) ∧
        Spans (restrictCut f U) (restrictCut f Uᶜ) := by
  have := m.connected
  obtain ⟨U,h,b,c⟩ := d.partition (vanishing m w a)
  have := isCompact_iff_compactSpace.mp h.isClosed.isCompact
  have := isCompact_iff_compactSpace.mp h.compl.isClosed.isCompact
  obtain ⟨e,s⟩ := d.pair h b c
  have u : IsEmbedding (fun t => (⟨i t,b t⟩ : U)) :=
    IsEmbedding.of_comp (d.left.continuous.subtype_mk _) continuous_subtype_val d.left
  have v : IsEmbedding (fun t => (⟨j t,c t⟩ : ↥(Uᶜ))) :=
    IsEmbedding.of_comp (d.right.continuous.subtype_mk _) continuous_subtype_val d.right
  exact ⟨U,h,e.connected s u.continuous,e.symm.connected s.symm v.continuous,
    _,_,u,v,fun _ => rfl,fun _ => rfl,e,s⟩

end Jones.Arborescent.Pillow.Geometry.Graph
