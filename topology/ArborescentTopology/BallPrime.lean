import ArborescentTopology.BallCriterion

/-!
# Testing decompositions outside the chosen Conway diagram
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {K L M J : Set RoundThree} {i j m n : ℤ} {ρ : Marks}
    {s : Forest} {p : Picture s}

open Comparison (ball_lift ball_product)

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

def SimpleSummand (K : Set RoundThree) :=
  ∀ {L M}, BallSum K L M → HasSimpleCover L ∨ HasSimpleCover M

def BallPrime (K : Set RoundThree) :=
  ¬ Unknotted K ∧ ∀ {L M}, BallSum K L M →
    Presentation L → Presentation M → Unknotted L ∨ Unknotted M

theorem simple_summand_test (P : Presentation K) (i : IsCircle K)
    (t : Trace ρ P.left.raw P.right.raw p) :
    SimpleSummand K ↔ components s ≤ 1 := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (cover_local P).2.2.nonempty
  obtain ⟨_,_,k,v,_⟩ := components_criterion P d j x t
  constructor
  · intro h
    apply le_of_not_gt
    intro w
    obtain ⟨_,_,a,b,m,⟨Q⟩,⟨R⟩,l,r⟩ := k.mp w
    rcases h (vertical_ball_sum a b m i) with u|u
    · exact l ((simple_iff Q).mp u)
    exact r ((simple_iff R).mp u)
  intro w L M h
  exact h.simple d j (closure_extension P) (v.mp w)

theorem ball_prime_iff (P : Presentation K) (i : IsCircle K)
    (t : Trace ρ P.left.raw P.right.raw p) :
    BallPrime K ↔ PresentedPrime K := by
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  obtain ⟨x⟩ := (cover_local P).2.2.nonempty
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,fun a b m => h (vertical_ball_sum a b m i)⟩
  intro h
  have v := (components_criterion P d j x t).2.1.mpr h
  refine ⟨h.1,fun c Q R => ?_⟩
  exact ((simple_summand_test P i t).mpr v.le c).imp (simple_iff Q).mp (simple_iff R).mp

theorem family_summand {n p : ℕ} (a : 0 < n) (b : p ≤ n) :
    SimpleSummand (Series.knot n p) ∧ BallPrime (Series.knot n p) := by
  let P : Presentation (Series.knot n p) := ⟨Series.left n p,Series.right,Screen.ambient_refl _⟩
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  have h : SimpleSummand (Series.knot n p) := fun c =>
    c.simple d j (closure_extension P) (family_fixed a b d j)
  exact ⟨h,family_nontrivial a b,fun c Q R => (h c).imp (simple_iff Q).mp (simple_iff R).mp⟩

end Jones.Arborescent.Pillow.Geometry.Direct
