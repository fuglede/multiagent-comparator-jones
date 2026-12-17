import ArborescentTopology.ConwayMinimum

/-!
# Sharpness in the class of all Conway presentations and the remaining projection comparison
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n m' n' : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Graph (SphereFactors SphereSum)
open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

open Reduced (GroupCounts HasFive FiveIndex)

open Trimming (Trim Cut)

theorem conway_upper (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    24*(conwayMin K:ℤ) ≤ 5*curvature P.coefficients ∧
    (24*(conwayMin K:ℤ) = 5*curvature P.coefficients → ∃ n, BallFactors K n) := by
  obtain ⟨_,p,t,k,_⟩ := Screen.reduction_bound P h u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  obtain ⟨c,w,_,l,r⟩ := (Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.2.2.2.2
  obtain ⟨Q,e,_⟩ := Screen.trace_projection P t w
  have := conway_le Q
  refine ⟨by omega,fun a => ?_⟩
  exact ⟨_,(ball_factors_iff P).mpr (sharp_diagram P t (r (by omega)))⟩

theorem BallFactors.counts (a : BallFactors K n) (P : Presentation K) : KnotCounts K n n := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨w⟩ := (cover_local P).2.2.nonempty
  have v := a.group d j (j.extension d) w
  have f : CoverCounts K n n := ⟨(product_diagram P d j w v).1,_,_,inferInstance,
    inferInstance,_,_,w,d,j,v.perfect,Reduced.count_products v⟩
  exact f.presented P

theorem BallFactors.minimum (a : BallFactors K n) (P : Presentation K) :
    (conwayMin K:ℤ) = 10*n ∧ curvature P.coefficients = 48*n := by
  obtain ⟨h,u,e,_⟩ := sum_diagram P ((ball_factors_iff P).mp a)
  have := (conway_upper P h.connected u).1
  have := (a.counts P).lower
  exact ⟨by omega,e⟩

theorem conway_sharp (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    Screen.crossings K ≤ conwayMin K ∧
    24*(conwayMin K:ℤ) ≤ 5*curvature P.coefficients ∧
    (24*(conwayMin K:ℤ) = 5*curvature P.coefficients ↔ ∃ n, BallFactors K n) := by
  obtain ⟨c,e⟩ := conway_upper P h u
  refine ⟨(conway_projection P).2,c,e,?_⟩
  rintro ⟨_,b⟩
  obtain ⟨_,_⟩ := b.minimum P
  omega

theorem conway_least (P : Presentation K) (a : BallFactors K n) :
    IsLeast {c : ℤ | ∃ Q : Presentation K, (Q.left.count:ℤ)+Q.right.count = c} (10*n) := by
  have t := (a.minimum P).1
  obtain ⟨Q,b⟩ := conway_minimum P
  refine ⟨⟨Q,by omega⟩,?_⟩
  rintro c ⟨R,e⟩
  have := conway_le R
  change 10*n ≤ c
  omega

theorem projection_equality (P : Presentation K) (h : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) :
    24*(Screen.crossings K:ℤ) = 5*curvature P.coefficients ↔
      (∃ n, BallFactors K n) ∧ Screen.crossings K = conwayMin K := by
  obtain ⟨a,b,c⟩ := conway_sharp P h u
  exact ⟨fun e => ⟨c.mp (by omega),by omega⟩,fun ⟨v,k⟩ => k.symm ▸ c.mpr v⟩

theorem BallFactors.projection_iff (a : BallFactors K n) (P : Presentation K) :
    24*(Screen.crossings K:ℤ) = 5*curvature P.coefficients ↔
      ∀ c, Screen.HasProjection K c → 10*n ≤ (c:ℤ) := by
  obtain ⟨t,e⟩ := a.minimum P
  constructor
  · intro l c f
    have := f.bound
    omega
  intro b
  have := b _ (Screen.minimum P).1
  have := (conway_projection P).2
  omega

end Jones.Arborescent.Pillow.Geometry.Direct
