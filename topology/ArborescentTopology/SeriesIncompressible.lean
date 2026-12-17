import ArborescentTopology.TorusSubgroup

/-!
# An incompressible splice torus in every cover of the example knots
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Examples
open Holonomy (Injects)
open Holonomy (IncompressibleTorus)

variable {n p : ℕ}

theorem splice_injections (a : 0 < n) (b : p ≤ n) :
    let P := splice (FamilyPoly.input n p) partner
    Injects P.left_continuous ∧ Injects P.right_continuous ∧
    Injects (P.left_continuous.comp P.a.continuous) := by
  obtain ⟨i,_⟩ := left_data (inputs a b)
  obtain ⟨j,_⟩ := right_data
  have t : PeripheralInjection (FamilyPoly.input n p) :=
    series_injection (FamilyPoly.lastHand p) (FamilyPoly.hands n p)
  exact Holonomy.sewn_torus (C := (piece (FamilyPoly.input n p)).cover)
    (D := (piece partner).cover) (profile i).2 (profile j).2 t partner_injection

theorem splice_torus (a : 0 < n) (b : p ≤ n) :
    IncompressibleTorus (splice (FamilyPoly.input n p) partner).Space := by
  let P := splice (FamilyPoly.input n p) partner
  exact ⟨P.left ∘ P.l,P.left_embedding.comp P.a,(splice_injections a b).2.2⟩

/-- Nontriviality of the embedded circles follows from the covering
space alone, independently of polynomial invariance. -/
theorem family_nontrivial (a : 0 < n) (b : p ≤ n) : ¬ Unknotted (Series.knot n p) := by
  obtain ⟨_,_,_,_,t,j,_⟩ := standard_splice (FamilyPoly.input n p) partner
  intro u
  obtain ⟨e⟩ := Comparison.sphere_of_unknot t j u
  exact (splice_torus a b).not_sphere.false e

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {r : W → RoundThree} {τ : W → W}

theorem family_group (a : 0 < n) (b : p ≤ n)
    (h : BranchMap r τ (Series.knot n p)) (k : Standard τ) :
    IncompressibleTorus W ∧ IsEmpty (W ≃ₜ RoundThree) ∧
    ∀ x : W, Infinite (FundamentalGroup W x) ∧
      Subsingleton (Group.Abelianization (FundamentalGroup W x)) ∧
      ∃ f : Multiplicative (ℤ × ℤ) →* FundamentalGroup W x, Function.Injective f := by
  obtain ⟨_,_,_,_,t,j,_⟩ := standard_splice (FamilyPoly.input n p) partner
  obtain ⟨e,_⟩ := Comparison.unique t h j k
  have v := (splice_torus a b).transport e
  let P : Presentation (Series.knot n p) := ⟨Series.left n p,Series.right,Screen.ambient_refl _⟩
  have := (cover_local P).2.2
  obtain ⟨_,_,_,u,_,d⟩ := standard_cover P
  obtain ⟨g,_⟩ := Comparison.unique u h d k
  have := g.surjective.pathConnectedSpace g.continuous
  obtain ⟨_,_,w,_⟩ := family_manifold a b h k
  exact ⟨v,v.not_sphere,fun x => ⟨v.infinite x,w x,v.subgroup x⟩⟩

end Jones.Arborescent.Pillow.Geometry.Direct
