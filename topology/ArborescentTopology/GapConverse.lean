import ArborescentTopology.TraceCurvature

/-!
# The first positive curvature is intrinsic for every Conway presentation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {ρ : Marks}
    {z : Jones.Arborescent.Tree.Presentation} {p : Assembly.Picture z}

theorem finite_curvature (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) (h : Finite (FundamentalGroup W x)) (i : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (t : Trace ρ P.left.raw P.right.raw p) :
    (curvature P.coefficients : ℚ) = 48 * LMO.connected z := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  have := cover_paths P d j
  have k := finite_parts d j (finite_at_base h) t a b
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round))
  exact parts_presented P i u t k.1

theorem finite_order_curvature (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) (h : Finite (FundamentalGroup W x))
    (a : Subsingleton (Group.Abelianization (FundamentalGroup W x))) :
    IsCircle K ∧ V.UnitVal (value P.coefficients) ∧
      48 * (Nat.card (FundamentalGroup W x) : ℤ) = 48 + 119 * curvature P.coefficients := by
  obtain ⟨i,u⟩ := (Periods.knot_iff P d j x).mp a
  obtain ⟨_,_,t,_⟩ := Screen.reduction_bound P i.connected u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  have b := finite_order_tensor P d j x h t
  have c := finite_curvature P d j x h i.connected u t
  refine ⟨i,u,?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

theorem gap_iff (P : Presentation K) :
    IsConnected K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48 ↔
      Factor K := by
  refine ⟨fun ⟨i,u,t⟩ => first_gap P i u t,?_⟩
  intro t
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (cover_local P).2.2.nonempty
  obtain ⟨e⟩ := (factor_group_iff P d j x).mp t
  obtain ⟨i,u,a⟩ := finite_order_curvature P d j x (Finite.of_injective _ e.injective)
    (five_perfect e)
  rw [Nat.card_congr e.toEquiv,Five.order] at a
  exact ⟨i.connected,u,by omega⟩

theorem gap_group_iff (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ) (x : W) :
    IsConnected K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48 ↔
      Nonempty (FundamentalGroup W x ≃* Five.Group5) :=
  (gap_iff P).trans (factor_group_iff P d j x)

theorem gap_invariant {L : Set RoundThree} (P : Presentation K) (Q : Presentation L)
    (e : Ambient K L) :
    (IsConnected K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48) ↔
    IsConnected L ∧ V.UnitVal (value Q.coefficients) ∧ curvature Q.coefficients = 48 := by
  rw [gap_iff,gap_iff]
  exact ⟨fun h => h.pre e.symm,fun h => h.pre e⟩

end Jones.Arborescent.Pillow.Geometry.Direct
