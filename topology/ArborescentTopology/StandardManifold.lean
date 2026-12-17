import ArborescentTopology.BallOccurrence

/-!
# Manifold charts for all standard branched doubles of the round sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Periods Patch Three

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem extension_of_charts (l : LocalExtension Y) (a : ∀ x : X, Around Y x) :
    LocalExtension X := by
  intro x V v
  obtain ⟨e,h⟩ := a x
  have t := e.isOpenEmbedding_restrict
  have k : LocalExtension e.source := by
    intro z U u
    exact Comparison.extend_chart l t.isEmbedding
      (t.isOpen_range.mem_nhds (Set.mem_range_self z)) u
  have s : Set.range (Subtype.val : e.source → X) ∈ 𝓝 x := by
    rw [Subtype.range_val]
    exact e.open_source.mem_nhds h
  obtain ⟨W,w,b⟩ := k.embedded IsEmbedding.subtypeVal (mem_of_mem_nhds s) v
  exact ⟨_,inter_mem w s,b.enlarge Set.inter_subset_left⟩

theorem three_extension (a : Nonempty (ChartedSpace Space X)) : LocalExtension X := by
  obtain ⟨_⟩ := a
  exact extension_of_charts ((real_extension.prod real_extension).prod real_extension)
    (fun x => ⟨chartAt Space x,mem_chart_source Space x⟩)

theorem ClosedThree.extension (a : ClosedThree X) : LocalExtension X :=
  three_extension a.charts

theorem ClosedThree.paths (a : ClosedThree X) : PathConnectedSpace X := by
  have := a.compact
  have := a.separated
  have := a.connected
  have := a.extension.local_paths
  exact PathConnectedSpace.of_locallyPathConnectedSpace

theorem ClosedThree.move (a : ClosedThree X) (e : X ≃ₜ Y) : ClosedThree Y := by
  have := a.compact
  have := a.separated
  have := a.connected
  have := a.countable
  obtain ⟨_⟩ := a.charts
  exact ⟨e.compactSpace,e.surjective.connectedSpace e.continuous,e.t2Space,
    e.symm.secondCountableTopology,⟨e.chartedSpace⟩⟩

theorem round_manifold : ClosedThree RoundThree := by
  let P : Diagram.Presentation (Extremal.closeCap Ball.flat) :=
    ⟨.horizontal,.vertical,Screen.ambient_refl _⟩
  obtain ⟨c,_,_,h,_,a⟩ := standard_cover P
  obtain ⟨e⟩ := Comparison.sphere_of_unknot h a Trimming.empty
  exact c.move e

theorem Axis.euclidean {τ : X → X} {x : X} (h : Axis τ x) : Euclidean x := by
  obtain ⟨f,k,s,b,_⟩ := h _ univ_mem
  rw [← s] at b ⊢
  apply Around.push k b
  exact Around.pull centerBox_embedding (by rw [centerBox_zero];exact centerBox_near)
    ⟨.refl _,trivial⟩

variable [T2Space X] {K : Set RoundThree} {p : X → RoundThree} {τ : X → X}

theorem Standard.charts (a : Standard τ) (h : BranchMap p τ K) :
    Nonempty (ChartedSpace Space X) := by
  apply charted
  intro x
  by_cases k : τ x = x
  · exact (a x k).euclidean
  obtain ⟨u,b,_⟩ := h.local_chart x (fun y => k ((h.fixed x).mp y))
  obtain ⟨_⟩ := round_manifold.charts
  exact ⟨u.trans (chartAt Space (u x)),b,mem_chart_source Space _⟩

theorem Standard.extension (a : Standard τ) (h : BranchMap p τ K) :
    LocalExtension X := three_extension (a.charts h)

theorem Standard.manifold [CompactSpace X] (a : Standard τ) (h : BranchMap p τ K)
    (k : K.Nonempty) : ClosedThree X := by
  have := round_connected
  obtain ⟨e⟩ := a.charts h
  exact ⟨inferInstance,h.connected k,inferInstance,
    ChartedSpace.secondCountable_of_sigmaCompact Space _,⟨e⟩⟩

end Jones.Arborescent.Pillow.Geometry.Charts
