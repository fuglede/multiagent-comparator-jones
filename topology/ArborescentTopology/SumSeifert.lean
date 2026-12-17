import ArborescentTopology.SeifertRank

/-!
# A lower bound on Seifert circles in every projection of a signed sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly Patch
open Screen (Visit Projection Crossings seifertCount)

variable {K L : Set RoundThree} {n m : ℤ} {c : ℕ} {D : Crossings L c}
    {e : Angle ≃ₜ L} {π : Equiv.Perm (Visit c)}

theorem KnotCounts.ambient (a : KnotCounts K n m) (h : Ambient K L) : KnotCounts L n m := by
  obtain ⟨P,ρ,s,p,i,u,t,j,k⟩ := a
  let Q : Presentation L := ⟨P.left,P.right,h.symm.trans P.realizes⟩
  have b : IsConnected L := by
    obtain ⟨H,_,rfl⟩ := h
    exact i.image _ (H.atTime 1).continuous.continuousOn
  exact ⟨Q,ρ,s,p,b,u,t,j,k⟩

theorem KnotCounts.seifert (a : KnotCounts K n m) (v : 0 < n) (h : Ambient K L)
    (t : Projection L c) (p : Screen.CircuitOrder.Next (D.index e) π) :
    2*n + 1 ≤ (seifertCount π : ℤ) := by
  have b := a.projection_lower v (c := c) ⟨L,h,t⟩
  exact t.seifert_lower (by omega) p (a.ambient h)

theorem BallFactors.seifert (a : BallFactors K n) (P : Presentation K)
    (v : 0 < n) (h : Ambient K L) (t : Projection L c)
    (p : Screen.CircuitOrder.Next (D.index e) π) :
    2*n + 1 ≤ (seifertCount π : ℤ) :=
  (a.counts P).seifert v h t p

end Jones.Arborescent.Pillow.Geometry.Direct
