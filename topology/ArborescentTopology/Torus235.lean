import ArborescentTopology.PretzelSlopes

/-!
# The extremal knots are the (3,5) torus knot and its mirror
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Weave

variable {K : Set RoundThree} {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem negative_torus : Pairs (Three.round '' Signed (-1)) (torusCurve 3 5) :=
  (Pairs.symm ⟨Three.round,rfl⟩).trans ((Pairs.ambient original_signed).trans original_torus)

theorem signed_torus (e : ℤ) (a : V.UnitVal e) : TorusKnot (Three.round '' Signed e) 3 5 := by
  rcases a with rfl|rfl
  · have h : Pairs (Three.round '' Signed 1) (oppositeSphere '' (Three.round '' Signed 1)) :=
      ⟨oppositeSphere,rfl⟩
    exact h.trans ((Pairs.ambient (reverse_signed 1)).trans negative_torus)
  exact negative_torus

theorem factor_torus (h : Factor K) : TorusKnot K 3 5 := by
  obtain ⟨e,u,f⟩ := h
  exact (Pairs.ambient f).trans (signed_torus e u)

theorem torus_surgery (d : BranchMap r τ K) (j : Standard τ) (a : TorusKnot K 3 5) :
    Nonempty (W ≃ₜ trefoilSurgery.Space) := by
  obtain ⟨e,m⟩ := Pairs.trans a negative_torus.symm
  exact factor_surgery (d.transport e) j
    ⟨-1,Or.inr rfl,by rw [m];exact Screen.ambient_refl _⟩

theorem torus_iff (P : Presentation K) : TorusKnot K 3 5 ↔ Factor K := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  exact ⟨fun h => (factor_iff P d j).mpr (torus_surgery d j h),factor_torus⟩

theorem torus_gap (P : Presentation K) :
    IsConnected K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48 ↔
      TorusKnot K 3 5 :=
  (gap_iff P).trans (torus_iff P).symm

end Jones.Arborescent.Pillow.Geometry.Direct
