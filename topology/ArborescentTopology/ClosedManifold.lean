import ArborescentTopology.TorusCharts

/-!
# Closed three-manifolds with the prescribed branched covering and abelianization
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {A B : Set Ball}

theorem Bordered.reparametrize (p : Bordered i) (g : Torus ≃ₜ Torus) :
    Bordered (i ∘ g) := by
  obtain ⟨F⟩ := p.collar
  let f : Band ≃ₜ Band := (Homeomorph.refl I).prodCongr g
  refine ⟨⟨⟨F.put ∘ f,F.embed.comp f.isEmbedding,fun t => F.wall (g t),?_⟩⟩,?_⟩
  · intro t
    rw [Set.range_comp,Set.range_eq_univ.mpr f.surjective,Set.image_univ]
    exact F.near _
  rw [Set.range_comp,Set.range_eq_univ.mpr g.surjective,Set.image_univ]
  exact p.inside

theorem Bordered.mark {C : TangleCover X A} (p : Bordered C.port) (g : M.Marking)
    (h : g.linearPart.det = 1) : Bordered (C.marked g h).port :=
  p.reparametrize (rechart g h).symm

theorem Bordered.move {U : Piece A} (p : Bordered U.cover.port) (h : Ball.Relative A B) :
    Bordered (U.move h).cover.port := by
  change Bordered (U.cover.relative h).choose.port
  rwa [(U.cover.relative h).choose_spec]

theorem diagram_bordered (d : Diagram) : Bordered (Piece.diagram d).cover.port := by
  induction d with
  | horizontal => exact solid_bordered
  | vertical =>
    apply Bordered.move (U := Piece.horizontal.mark M.turn ⟨0,0⟩ (by decide)) _ Piece.vertical_step
    exact solid_bordered.mark _ _
  | tile b =>
    apply Bordered.move (U := Piece.horizontal.mark _ ⟨0,0⟩ (Redraw.twist_det (exponent b)))
      _ (single_crossing b)
    exact solid_bordered.mark _ _
  | turn d ih => exact ih.mark ⟨M.turn,⟨0,1⟩⟩ (by decide)
  | translate k d ih => exact ih.mark ⟨M.one,k⟩ (show M.one.det = 1 by decide)
  | sum d e ih jh => exact ih.sum jh

/-- A compact connected Hausdorff second-countable space without
boundary, locally modeled on real three-space. -/
structure ClosedThree (X : Type) [TopologicalSpace X] : Prop where
  compact : CompactSpace X
  connected : ConnectedSpace X
  separated : T2Space X
  countable : SecondCountableTopology X
  charts : Nonempty (ChartedSpace Space X)

theorem Bordered.manifold {Y : Type} [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] {C : TangleCover X A} {D : TangleCover Y B}
    (p : Bordered C.port) (q : Bordered D.port) : ClosedThree (filling C D).Space := by
  obtain ⟨e⟩ := p.close q
  exact ⟨inferInstance,filling_connected C D,inferInstance,
    ChartedSpace.secondCountable_of_sigmaCompact Space _,⟨e⟩⟩

open Raw.Laurent Three

variable {K : Set RoundThree} (P : Diagram.Presentation K)

theorem manifold : ClosedThree (closure P).Space :=
  (diagram_bordered P.left).manifold (diagram_bordered P.right)

theorem branched_manifold :
    ClosedThree (closure P).Space ∧
    ∃ (p : (closure P).Space → RoundThree) (τ : (closure P).Space → (closure P).Space),
      BranchMap p τ K ∧ IsCoveringMap (Kᶜ.restrictPreimage p) ∧
      (∀ y ∈ K, (p ⁻¹' {y}).ncard = 1) ∧ (∀ y ∉ K, (p ⁻¹' {y}).ncard = 2) :=
  ⟨manifold P,constructed P⟩

theorem integral_first (h : IsConnected K) (u : V.UnitVal (value P.coefficients)) :
    ClosedThree (closure P).Space ∧
    (∀ x, Subsingleton (Group.Abelianization (FundamentalGroup (closure P).Space x))) ∧
    Periods.Spliced (closure P) (Piece.diagram P.left).cover (Piece.diagram P.right).cover :=
  ⟨manifold P,(Periods.determinant_one P h u).choose_spec.choose_spec.2.2.2.2,
    Periods.cover_splice P h u⟩

end Jones.Arborescent.Pillow.Geometry.Charts
