import ArborescentTopology.TraceRank

/-!
# Crossing lower bounds for every nonempty component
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


theorem projection_rank (h : BranchMap r τ K) (j : Standard τ) (k : IsCircle K)
    (w : W) {c : ℕ} (t : Screen.HasProjection K (c+1)) :
    ∃ a : Group.FG (FundamentalGroup W w), @Group.rank _ _ a ≤ c := by
  obtain ⟨f,l⟩ := t.generators h j k w
  have v := Group.fg_iff.mpr ⟨_,l,Set.finite_range f⟩
  have e : {x | x ∈ List.ofFn f} = Set.range f := Set.ext fun _ => List.mem_ofFn
  have b := rank_list (List.ofFn f) (by rwa [e])
  exact ⟨v,by rwa [List.length_ofFn] at b⟩

theorem standard_fg (P : Presentation K) (i : IsConnected K) (h : BranchMap r τ K)
    (j : Standard τ) (w : W) : Group.FG (FundamentalGroup W w) := by
  have t := (Screen.minimum P).1
  cases v : Screen.crossings K with
  | zero =>
    have := (show Screen.HasProjection K 0 by rwa [← v]).simple h j i
    infer_instance
  | succ n => exact (projection_rank h j (P.isKnot i) w (c := n) (by rwa [← v])).choose

theorem KnotCounts.rank (a : KnotCounts K n m) (h : BranchMap r τ K) (j : Standard τ) (w : W)
    [Group.FG (FundamentalGroup W w)] : 2*n ≤ (Group.rank (FundamentalGroup W w) : ℤ) := by
  obtain ⟨P,_,_,_,i,u,t,rfl,_⟩ := a
  exact_mod_cast presented_rank P i u h j w t

theorem KnotCounts.projection (a : KnotCounts K n m) (v : 0 < n) {c : ℕ}
    (t : Screen.HasProjection K c) : 2*n + 1 ≤ (c : ℤ) := by
  obtain ⟨P,_,_,_,i,_⟩ := id a
  cases c with
  | zero => exact (v.ne' (a.criterion.1.mpr (Screen.zero_unknot P i t))).elim
  | succ c =>
    obtain ⟨_,_,_,h,_,j⟩ := standard_cover P
    obtain ⟨w⟩ := (cover_local P).2.2.nonempty
    obtain ⟨_,l⟩ := projection_rank h j (P.isKnot i) w t
    have := a.rank h j w
    omega

theorem KnotCounts.crossings (a : KnotCounts K n m) (v : 0 < n) :
    2*n + 1 ≤ (Screen.crossings K : ℤ) := by
  obtain ⟨P,_⟩ := id a
  exact a.projection v (Screen.minimum P).1

theorem BallFactors.rank (a : BallFactors K n) (d : BranchMap r τ K) (j : Standard τ)
    (w : W) [Group.FG (FundamentalGroup W w)] :
    (Group.rank (FundamentalGroup W w) : ℤ) = 2*n :=
  (a.group d j (j.extension d) w).rank

theorem BallFactors.range (a : BallFactors K n) (P : Presentation K) (v : 0 < n) :
    2*n + 1 ≤ (Screen.crossings K : ℤ) ∧ Screen.crossings K ≤ conwayMin K ∧
      (conwayMin K : ℤ) = 10*n :=
  ⟨(a.counts P).crossings v,(conway_projection P).2,(a.minimum P).1⟩

end Jones.Arborescent.Pillow.Geometry.Direct
