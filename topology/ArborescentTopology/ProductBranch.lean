import ArborescentTopology.ProductTree

/-!
# A short branch diagram starting from a closed tree of product pieces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Screen Raw.Laurent

variable {W : Type} [TopologicalSpace W] [T2Space W]

omit [T2Space W] in
theorem ClosedTree.compact (d : ClosedTree W) : CompactSpace W := by
  cases d with
  | @glue X Y _ _ _ _ _ _ _ _ _ _ _ _ f q s t =>
    have u : Function.Surjective (Sum.elim f q) := by
      intro w
      rcases t w with ⟨x,e⟩|⟨y,e⟩
      · exact ⟨.inl x,e⟩
      exact ⟨.inr y,e⟩
    exact u.compactSpace (s.left.continuous.sumElim s.right.continuous)

theorem ClosedTree.presentation (d : ClosedTree W) :
    ∃ (K : Set RoundThree) (P : Diagram.Presentation K),
      Nonempty (W ≃ₜ (Branched.closure P).Space) := by
  have := d.compact
  obtain ⟨K,P,_,_,h,a⟩ := realize d
  exact ⟨K,P,Comparison.presented P h a (ambient_refl _)⟩

theorem ClosedTree.manifold (d : ClosedTree W) : ClosedThree W := by
  obtain ⟨K,P,⟨e⟩⟩ := d.presentation
  have := (Charts.manifold P).connected
  have := (Charts.manifold P).countable
  obtain ⟨c⟩ := (Charts.manifold P).charts
  exact ⟨d.compact,e.symm.surjective.connectedSpace e.symm.continuous,
    inferInstance,e.secondCountableTopology,⟨e.symm.chartedSpace⟩⟩

/-- No branch locus, involution, diagram or marking of the cover is
needed as input. The level is the tensor evaluation of a traced forest. -/
theorem ClosedTree.branch_bound (d : ClosedTree W)
    (x : W) (s : Subsingleton (Group.Abelianization (FundamentalGroup W x))) :
    ∃ (K : Set RoundThree) (P : Diagram.Presentation K)
      (r : W → RoundThree) (τ : W → W),
    BranchMap r τ K ∧ Standard τ ∧ IsCoveringMap (Kᶜ.restrictPreimage r) ∧
    Diagram.IsCircle K ∧ V.UnitVal (value P.coefficients) ∧
    ∃ z, ∃ p : Assembly.Picture z,
      Raw.Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw p ∧
      LMO.connected z = (z.score.level:Rat) ∧ 0 ≤ z.score.level ∧
      48*z.score.level ≤ curvature P.coefficients ∧
      curvature P.coefficients ≤ 288*z.score.level ∧
      (z.score.level = 0 → Nonempty (W ≃ₜ RoundThree)) ∧
      (z.score.level = 1 ↔ Connector.first z) ∧
      ∃ Q : Diagram.Presentation K, V.UnitVal (value Q.coefficients) ∧
        Nonempty (W ≃ₜ (Branched.closure Q).Space) ∧
        HasProjection K (Q.left.count+Q.right.count) ∧
        2*((Q.left.count:ℤ)+Q.right.count) ≤ 63*z.score.level ∧
        24*((Q.left.count:ℤ)+Q.right.count) ≤ 5*curvature P.coefficients := by
  have := d.compact
  obtain ⟨K,P,r,τ,h,a⟩ := realize d
  exact ⟨K,P,r,τ,h,a,h.complement,Periods.branch_bound P h a x s⟩

end Jones.Arborescent.Pillow.Geometry.Graph
