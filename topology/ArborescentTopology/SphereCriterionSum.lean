import ArborescentTopology.SphereFactors

/-!
# Equality for branched doubles that split along spheres into trefoil surgeries
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Graph (SphereFactors SphereSum)
open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem BallFactors.admissible (h : BallFactors K n) : AdmissibleCover K := by
  induction h with
  | empty a =>
    obtain ⟨_,_,_,_,_,_,p,j,_⟩ := product_empty a
    obtain ⟨_,_,_,_,v,_⟩ := KnotCounts.empty a
    exact Comparison.admissible p j v.nonempty
  | single a =>
    obtain ⟨_,_,_,_,_,_,p,j,_⟩ := product_single a
    exact Comparison.admissible p j (ten_tiles a).1.connected.nonempty
  | pair h _ _ l r => exact Comparison.rejoin h l r

theorem BallFactors.multiplicity (a : BallFactors K n) (b : BallFactors K m) : n = m := by
  obtain ⟨_,_,_,_,_,_,d,j,l,h⟩ := a.admissible
  obtain ⟨x⟩ := h.nonempty
  exact (a.group d j l x).unique (b.group d j l x)

theorem BallFactors.lift (a : BallFactors K n) (d : BranchMap r τ K) (j : Standard τ) :
    SphereFactors W n := by
  induction a generalizing W with
  | empty h => exact .empty (Comparison.sphere_of_unknot d j h).some
  | single h => exact .single (factor_surgery d j h).some
  | pair h _ _ l v =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,b,_,q,c,_,s⟩ := ball_lift h d j (j.extension d)
    exact .pair (j.manifold d h.1.connected.nonempty) s (l p b) (v q c)

theorem sphere_factors_iff (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ) :
    SphereFactors W n ↔ BallFactors K n := by
  obtain ⟨x⟩ := (cover_paths P d j).nonempty
  exact ⟨fun h => (ball_factors_iff P).mpr ((sum_group_iff P d j x).mpr (h.group x)),
    fun h => h.lift d j⟩

theorem sphere_group_iff (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (w : W) : SphereFactors W n ↔ FiveProduct (FundamentalGroup W w) n :=
  (sphere_factors_iff P d j).trans ((ball_factors_iff P).trans (sum_group_iff P d j w))

theorem sphere_diagram (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (s : SphereFactors W n) :
    IsCircle K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48*n ∧
      (Screen.crossings K : ℤ) ≤ 10*n ∧
      ∀ {ρ : Marks} {z : Forest} {p : Picture z},
        Trace ρ P.left.raw P.right.raw p → Parts235 z ∧ LMO.connected z = n :=
  sum_diagram P ((ball_factors_iff P).mp ((sphere_factors_iff P d j).mp s))

theorem sphere_comparison (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (i : IsConnected K) (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ z, ∃ p : Picture z, Trace ρ P.left.raw P.right.raw p ∧
      (48 * LMO.connected z ≤ (curvature P.coefficients : ℚ)) ∧
      ((curvature P.coefficients : ℚ) ≤ 288 * LMO.connected z) ∧
      ((curvature P.coefficients : ℚ) = 48 * LMO.connected z ↔ ∃ n, SphereFactors W n) ∧
      (∀ n, SphereFactors W n → BallFactors K n ∧ LMO.connected z = n ∧
        curvature P.coefficients = 48*n ∧ (Screen.crossings K:ℤ) ≤ 10*n) := by
  obtain ⟨z,p,t,a,b,c,k⟩ := ball_comparison P i u ρ
  exact ⟨z,p,t,a,b,c.trans (exists_congr fun _ => (sphere_factors_iff P d j).symm),
    fun n f => ⟨(sphere_factors_iff P d j).mp f,k n ((sphere_factors_iff P d j).mp f)⟩⟩

end Jones.Arborescent.Pillow.Geometry.Direct
