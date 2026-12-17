import ArborescentTopology.HalfGenerators

/-!
# Uniform crossing estimates by alternating overcrossings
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

theorem KnotCounts.projection_lower (a : KnotCounts K n m) (v : 0 < n) {c : ℕ}
    (t : Screen.HasProjection K c) : 4*n + 1 ≤ (c : ℤ) := by
  obtain ⟨P,_,_,_,i,_⟩ := id a
  cases c with
  | zero => exact (v.ne' (a.criterion.1.mpr (Screen.zero_unknot P i t))).elim
  | succ c =>
    obtain ⟨_,_,_,h,_,j⟩ := standard_cover P
    obtain ⟨w⟩ := (cover_local P).2.2.nonempty
    have := standard_fg P i h j w
    have b := t.rank h j (P.isKnot i) w
    have := a.rank h j w
    omega

theorem KnotCounts.crossing_lower (a : KnotCounts K n m) (v : 0 < n) :
    4*n + 1 ≤ (Screen.crossings K : ℤ) := by
  obtain ⟨P,_⟩ := id a
  exact a.projection_lower v (Screen.minimum P).1

theorem BallFactors.bounds (a : BallFactors K n) (P : Presentation K) (v : 0 < n) :
    4*n + 1 ≤ (Screen.crossings K : ℤ) ∧ Screen.crossings K ≤ conwayMin K ∧
      (conwayMin K : ℤ) = 10*n :=
  ⟨(a.counts P).crossing_lower v,(conway_projection P).2,(a.minimum P).1⟩

end Jones.Arborescent.Pillow.Geometry.Direct
