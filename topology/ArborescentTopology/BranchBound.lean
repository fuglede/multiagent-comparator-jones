import ArborescentTopology.KnotCriterion

/-!
# Drawing a short branch presentation from an arborescent branched cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

open Raw.Laurent Three Charts Screen
attribute [local instance] Branched.two_pos

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {K : Set RoundThree} {τ : X → X} {r : X → RoundThree}

/-- Starting with the covering manifold, a standard cover over a
presented link, and trivial abelianized fundamental group. The trace
and tensor calculation refer to P. The shorter diagram Q gives the
same covering manifold and satisfies the unit determinant test. -/
theorem branch_bound (P : Diagram.Presentation K) (h : BranchMap r τ K)
    (a : Standard τ) (x : X) (s : Subsingleton (Group.Abelianization (FundamentalGroup X x))) :
    Diagram.IsCircle K ∧ V.UnitVal (value P.coefficients) ∧
    ∃ z, ∃ p : Assembly.Picture z,
      Raw.Trace (fun _ => ⟨0,0⟩) P.left.raw P.right.raw p ∧
      LMO.connected z = (z.score.level:Rat) ∧ 0 ≤ z.score.level ∧
      48*z.score.level ≤ curvature P.coefficients ∧
      curvature P.coefficients ≤ 288*z.score.level ∧
      (z.score.level = 0 → Nonempty (X ≃ₜ RoundThree)) ∧
      (z.score.level = 1 ↔ Connector.first z) ∧
      ∃ Q : Diagram.Presentation K, V.UnitVal (value Q.coefficients) ∧
        Nonempty (X ≃ₜ (Branched.closure Q).Space) ∧
        HasProjection K (Q.left.count+Q.right.count) ∧
        2*((Q.left.count:ℤ)+Q.right.count) ≤ 63*z.score.level ∧
        24*((Q.left.count:ℤ)+Q.right.count) ≤ 5*curvature P.coefficients := by
  obtain ⟨k,t⟩ := (knot_iff P h a x).mp s
  obtain ⟨z,p,u,_,b,l,j,_,v,_,w,_,d,g,_⟩ :=
    reduction_bound P k.connected t (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  obtain ⟨Q,e,i,_⟩ := trace_projection P u w
  refine ⟨k,t,z,p,u,b,by omega,l,j,?_,v,Q,(unit_isotopic P Q k.connected
    (ambient_refl _)).mp t,Comparison.presented Q h a (ambient_refl _),i,by omega,by omega⟩
  intro m
  exact Comparison.sphere_of_zero P u (by rw [b,m];rfl) h a

end Jones.Arborescent.Pillow.Geometry.Periods
