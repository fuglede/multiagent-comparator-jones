import ArborescentTopology.FixedCuts

/-!
# Free indecomposability for all covers in the sharp growth family
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Holonomy Reduced Three Examples

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W} {n p : ℕ}

theorem family_fixed (a : 0 < n) (b : p ≤ n)
    (d : BranchMap r τ (Series.knot n p)) (j : Standard τ) : FixedLoops W := by
  let x := FamilyPoly.input n p
  have t := inputs a b
  exact tidy_edge (placed x) (placed partner) t.regular end_data.1 t.node end_data.2.1
    ((numerator_relative (expanded x) (expanded partner)).transport Three.round).symm d j

theorem family_indecomposable (a : 0 < n) (b : p ≤ n)
    (d : BranchMap r τ (Series.knot n p)) (j : Standard τ) (x : W)
    {A B : Type} [Group A] [Group B] (h : FreeJoin A B (FundamentalGroup W x)) :
    Subsingleton A ∨ Subsingleton B :=
  FixesFactor.indecomposable (family_fixed a b d j x) h

theorem family_prime (a : 0 < n) (b : p ≤ n) : PresentedPrime (Series.knot n p) := by
  obtain ⟨_,_,_,_,d,j,_⟩ := standard_splice (FamilyPoly.input n p) partner
  exact prime_of_fixed d j (family_fixed a b d j) (family_nontrivial a b)

end Jones.Arborescent.Pillow.Geometry.Direct
