import ArborescentTopology.CutSystem

/-!
# Two-way recognition and a short branch presentation from a torus cut system
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Three Raw.Laurent Screen

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {i : Torus → X}

theorem Tree.decomposed (h : Tree i) : ∀ [CompactSpace X] [T2Space X], Decomposed i := by
  induction h with
  | disk => intros;exact .disk
  | copy e h _ p =>
    intro _ _
    have := e.symm.compactSpace
    have := e.symm.t2Space
    exact .copy e h p
  | mark g d _ p =>
    intro _ _
    exact .change (rechart g d) (affine_class 0 d (fun _ => (add_zero _).symm)) p
  | pants c _ _ p q => intros;exact .pants c p q

theorem ClosedTree.system (d : ClosedTree W) : CutSystem W := by
  cases d with
  | glue a b g h s t =>
    obtain ⟨k,u,v⟩ := reverse_chart g h
    let e := seam.trans (rechart k u)
    have z : ⇑e = lift g := v.symm
    rw [← z] at s
    exact .glue a.decomposed b.decomposed e (affine_class 0 h
      (fun x => (congrFun z x).trans (add_zero _).symm)) s t

theorem system_iff (m : ClosedThree W)
    (w : W) (a : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    CutSystem W ↔ Realized W := by
  have := m.separated
  have := m.compact
  exact ⟨fun d => realize (d.reduce m w a),fun b => (tree_iff.mpr b).system⟩

theorem CutSystem.branch (d : CutSystem W) (m : ClosedThree W)
    (w : W) (a : Subsingleton (Group.Abelianization (FundamentalGroup W w))) :
    ∃ (K : Set RoundThree) (P : Diagram.Presentation K)
      (r : W → RoundThree) (τ : W → W),
      BranchMap r τ K ∧ Standard τ ∧ Diagram.IsCircle K ∧
      V.UnitVal (value P.coefficients) ∧
      ∃ z, ∃ p : Assembly.Picture z,
        Raw.Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw p ∧
        LMO.connected z = (z.score.level:Rat) ∧ 0 ≤ z.score.level ∧
        48*z.score.level ≤ curvature P.coefficients ∧
        curvature P.coefficients ≤ 288*z.score.level ∧
        (z.score.level = 0 → Nonempty (W ≃ₜ RoundThree)) ∧
        ∃ Q : Diagram.Presentation K, V.UnitVal (value Q.coefficients) ∧
          Nonempty (W ≃ₜ (Branched.closure Q).Space) ∧
          HasProjection K (Q.left.count+Q.right.count) ∧
          2*((Q.left.count:ℤ)+Q.right.count) ≤ 63*z.score.level := by
  have := m.separated
  obtain ⟨K,P,r,τ,h,k,_,u,v,z,p,t,e,b,l,j,y,_,Q,f,g,c,i,_⟩ :=
    (d.reduce m w a).branch_bound w a
  exact ⟨K,P,r,τ,h,k,u,v,z,p,t,e,b,l,j,y,Q,f,g,c,i⟩

end Jones.Arborescent.Pillow.Geometry.Graph
