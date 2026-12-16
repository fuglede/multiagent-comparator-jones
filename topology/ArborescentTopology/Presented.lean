import ArborescentTopology.Connected

/-!
# Detection for a connected subset of the round sphere with a Conway diagram
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Topology unitInterval Ball SumBall

open Raw.Laurent Three

/-- A marked Conway diagram for a subset of the round three-sphere.
No connectedness or coefficient conditions are part of the presentation. -/
structure Presentation (K : Set RoundThree) where
  left : Diagram
  right : Diagram
  realizes : Ambient K (left.close right)

namespace Presentation

variable {K : Set RoundThree} (P : Presentation K)

def coefficients : Poly := P.left.polynomial P.right

theorem single (h : IsConnected K) : SingleCycle P.left P.right := by
  obtain ⟨H, _, t⟩ := P.realizes
  apply single_of_connected
  rw [← t]
  exact h.image _ (H.atTime 1).continuous.continuousOn

include P in
theorem isKnot (h : IsConnected K) : IsCircle K :=
  (single_circle P.left P.right (P.single h)).motion P.realizes.symm

theorem normalized (h : IsConnected K) :
    ∃! w, Writhe P.left P.right w ∧
      ∀ k, Diagram.normalized P.left P.right w k = coeff (substitute P.coefficients) k := by
  have t := P.single h
  have r := writhe_iff _ _ t
  exact ⟨_, ⟨(r _).mpr rfl, oriented_coeff _ _ t ((r _).mpr rfl)⟩, fun _ a => (r _).mp a.1⟩

theorem detects (h : IsConnected K) (u : ∀ n : ℤ, coeff P.coefficients n = if n = 0 then 1 else 0) :
    Ambient K (Equator (m := euclidean)) :=
  P.realizes.trans (Diagram.detects _ _ (P.single h) u)

theorem gap (h : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (k : ¬ Ambient K (Equator (m := euclidean))) : 48 ≤ curvature P.coefficients :=
  Diagram.gap _ _ (P.single h) u (fun a => k (P.realizes.trans a))

theorem below (h : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (c : curvature P.coefficients < 48) : Ambient K (Equator (m := euclidean)) := by
  by_contra k
  exact (not_le_of_gt c) (P.gap h u k)

end Presentation

end Jones.Arborescent.Pillow.Geometry.Diagram
