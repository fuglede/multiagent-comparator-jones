import ArborescentTopology.SumCover

/-!
# Signed sums, their curvature, and the intrinsic number of summands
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

variable {m n : ℤ}

theorem unique_summand_count (h : Sum235 K m) (k : Sum235 K n) : m = n := by
  obtain ⟨W,_,_,_,_,_,d,j,_,g⟩ := sum_cover h
  have := round_simply_connected
  obtain ⟨x⟩ := d.quotient.surjective.nonempty
  exact (g x).unique ((sum_cover k).group d j x)

theorem product_level {l : ℚ} (x : W) (h : FiveProduct (FundamentalGroup W x) n)
    (u : HasTensorLevel W ρ l) : l = n := by
  have : PathConnectedSpace W := by
    obtain ⟨K,r,τ,_,_,_,_,_,_,d,j,a,b,m,_⟩ := u
    obtain ⟨Q,_⟩ := draw_presentation a b
    exact cover_paths (K := K) ⟨_,_,m.trans Q.realizes⟩ d j
  obtain ⟨a,rfl,t⟩ := count_formula u (restricted_point h.restrictions) x
  have b : a = n.toNat := Nat.pow_right_injective multiple (t.symm.trans h.count.2)
  rw [b,← Int.cast_natCast,Int.toNat_of_nonneg h.count.1]

theorem product_diagram (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) (h : FiveProduct (FundamentalGroup W x) n) :
    IsCircle K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48*n ∧
      ∀ {ρ : Marks} {z : Jones.Arborescent.Tree.Presentation} {p : Assembly.Picture z},
        Trace ρ P.left.raw P.right.raw p → Parts235 z ∧ LMO.connected z = n := by
  obtain ⟨i,u⟩ := (Periods.knot_iff P d j x).mp h.perfect
  have := cover_paths P d j
  have v := restricted_point h.restrictions
  obtain ⟨_,_,t,_⟩ := Screen.reduction_bound P i.connected u (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  have a := restricted_curvature P d j i.connected u v t
  rw [product_level x h (presented_level P d j t)] at a
  exact ⟨i,u,by exact_mod_cast a,fun t => ⟨(recognize_presentation P d j t).1.mp v,
    product_level x h (presented_level P d j t)⟩⟩

theorem sum_group_iff (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) : Sum235 K n ↔ FiveProduct (FundamentalGroup W x) n := by
  refine ⟨fun h => (sum_cover h).group d j x,?_⟩
  intro h
  obtain ⟨i,u,c,v⟩ := product_diagram P d j x h
  obtain ⟨z,p,t,_,l,_,_,a,_⟩ := Screen.reduction_bound P i.connected u
    (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  have k : z.score.level = n := Int.cast_injective (α := ℚ) (l.symm.trans (v t).2)
  rw [← k] at c ⊢
  exact sharp_diagram P t (a.mp c)

theorem sum_diagram (P : Presentation K) (h : Sum235 K n) :
    IsCircle K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 48*n ∧
      (Screen.crossings K : ℤ) ≤ 10*n ∧
      ∀ {ρ : Marks} {z : Jones.Arborescent.Tree.Presentation} {p : Assembly.Picture z},
        Trace ρ P.left.raw P.right.raw p → Parts235 z ∧ LMO.connected z = n := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (cover_local P).2.2.nonempty
  obtain ⟨i,u,c,v⟩ := product_diagram P d j x ((sum_cover h).group d j x)
  have k := (Screen.global_bound P i.connected u).2.1
  exact ⟨i,u,c,by omega,v⟩

theorem lower_sum_iff (P : Presentation K)
    (i : IsConnected K) (u : V.UnitVal (value P.coefficients))
    (t : Trace ρ P.left.raw P.right.raw p) (e : z.score.curvature = curvature P.coefficients) :
    (curvature P.coefficients : ℚ) = 48 * LMO.connected z ↔ Sum235 K z.score.level := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  have v := (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid
  constructor
  · intro h
    rw [LMO.connected_eq v,← e] at h
    exact sharp_diagram P t ((Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.2.2.2.1 (by exact_mod_cast h))
  intro h
  exact restricted_curvature P d j i u (fun x => ((sum_cover h).group d j x).restrictions) t

theorem sum_comparison (P : Presentation K) (i : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (ρ : Marks) :
    ∃ z, ∃ p : Assembly.Picture z, Trace ρ P.left.raw P.right.raw p ∧
      (48 * LMO.connected z ≤ (curvature P.coefficients : ℚ)) ∧
      ((curvature P.coefficients : ℚ) ≤ 288 * LMO.connected z) ∧
      ((curvature P.coefficients : ℚ) = 48 * LMO.connected z ↔ ∃ n, Sum235 K n) ∧
      (∀ n, Sum235 K n → LMO.connected z = n ∧ curvature P.coefficients = 48*n) := by
  obtain ⟨z,p,t,e,l,a,b,_⟩ := Screen.reduction_bound P i u ρ ⟨0,0⟩ ⟨0,0⟩
  refine ⟨z,p,t,by rw [l];exact_mod_cast a,by rw [l];exact_mod_cast b,?_,?_⟩
  · refine ⟨fun h => ⟨_,(lower_sum_iff P i u t e).mp h⟩,?_⟩
    rintro ⟨n,h⟩
    obtain ⟨_,_,c,_,v⟩ := sum_diagram P h
    rw [(v t).2]
    exact_mod_cast c
  intro n h
  obtain ⟨_,_,c,_,v⟩ := sum_diagram P h
  exact ⟨(v t).2,c⟩

end Jones.Arborescent.Pillow.Geometry.Direct
