import ArborescentTopology.IntrinsicBounds
import ArborescentTopology.SeriesPrime
import ArborescentTopology.TrefoilSplice

/-!
# Prime arborescent knots with the same second-order Jones jet
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Diagram Raw Raw.Laurent
open scoped Classical

variable {K L : Set RoundThree} {n m : ℕ} {f g : ℤ → ℤ}

open Direct Listing

variable {J : Poly}

variable {p : ℕ}

theorem family_jet (a : 0 < n) (b : p ≤ n)
    (j : HasJones (Series.knot n p) (coeff J)) :
    value J = 1 ∧ linearTerm J = 0 ∧ quadraticTerm J = -144*(n:ℤ) ∧
      curvature J = 288*(n:ℤ) := by
  obtain ⟨v,f,s,_⟩ := Series.moments n p a b
  have e := ext_weight (congrFun (j.unique (family_jones a b)))
  have l : firstMoment J = 0 := (e _).trans f
  have u : secondMoment J = -288*(n:ℤ) := (e _).trans s
  obtain ⟨r,t⟩ := taylor J
  have w : value J = 1 := (e _).trans v
  exact ⟨w,by omega,by omega,by unfold curvature;rw [l,u,w];ring⟩

theorem prime_examples (a : 0 < n) :
    (∀ p : Fin (n+1), ArborescentKnot (Series.knot n p) ∧
      Brown.PrimePair (Series.knot n p) ∧ HasJones (Series.knot n p) (coeff (Series.poly n p)) ∧
      value (Series.poly n p) = 1 ∧ linearTerm (Series.poly n p) = 0 ∧
      quadraticTerm (Series.poly n p) = -144*(n:ℤ) ∧ curvature (Series.poly n p) = 288*(n:ℤ)) ∧
    Function.Injective (fun p : Fin (n+1) => coeff (Series.poly n p)) ∧
    (7*n+6 ≤ crossings (Series.knot n n) ∧ crossings (Series.knot n n) ≤ 11*(n+1)) := by
  refine ⟨fun p => ?_,(Series.family n a).2.1,family_crossings a⟩
  have b : p.val ≤ n := by omega
  have t := Brown.family_prime_pair a b
  have j := family_jones a b
  exact ⟨⟨t.1,⟨Series.left n p,Series.right,ambient_refl _⟩⟩,t,j,family_jet a b j⟩

theorem example_covers {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {r : W → RoundThree} {τ : W → W} (a : 0 < n) (b : p ≤ n)
    (d : BranchMap r τ (Series.knot n p)) (j : Standard τ) :
    ClosedThree W ∧ Graph.ClosedTree W ∧ Brown.Irreducible W ∧
    (∀ z, Subsingleton (Group.Abelianization (FundamentalGroup W z))) ∧
    TrefoilSplice W n ∧ ∀ ρ, HasTensorLevel W ρ (n:ℚ) := by
  obtain ⟨h,c,u,t⟩ := family_manifold a b d j
  refine ⟨h,c,Brown.family_irreducible a b d j,u,t,fun ρ => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,s,y,g,l,_⟩ := family_cover a b ρ
  exact ⟨_,_,_,_,_,_,_,s,y,d,j,Direct.placed _,Direct.placed _,
    ((numerator_relative (expanded _) (expanded _)).symm.transport Three.round),g,l⟩

end Jones.Arborescent.Pillow.Geometry.Screen
