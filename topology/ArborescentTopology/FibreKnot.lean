import ArborescentTopology.BoxAxes

/-!
# Regular fibre cores of two rational pieces are torus knots
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Patch Examples

theorem middle_chart {X : Type} [TopologicalSpace X] {i : Torus → X}
    {f F : X → RoundThree} {g : Solid → RoundThree}
    (c : Enlarged i false f g F) (s : ℝ) :
    F (i (phase 0,phase s)) = g (core (phase s)) := by
  have t : belt false (half,phase s) = (phase 0,phase s) := by
    refine Prod.ext (congrArg phase ?_) rfl
    norm_num [half,position]
  rw [← t,c.attached,middle_core]

theorem on_torus {x y : Expr}
    (a : x.box) (b : y.box) (h : V.UnitVal (x.vec.pair y.vec))
    (E : Realization (piece (.sum x y)).cover.port (Homeomorph.refl _)) :
    ∃ e : RoundThree ≃ₜ RoundThree, ∀ s,
      e (E.tube (core (phase s))) = torus (line ⟨x.vec.q,y.vec.q⟩ ⟨0,0⟩ s) := by
  let C := (piece x).cover
  let D := (piece y).cover
  obtain ⟨F,c⟩ := Realization.extend_left (C := C) (D := D) E (bordered x)
  obtain ⟨G,d⟩ := Realization.extend_right (C := C) (D := D) E (bordered y)
  obtain ⟨U,V,g,p,q,l⟩ := rational_pair a b h
  obtain ⟨e,j⟩ := product_comparison (Realization.torus_joint c d)
    (Realization.torus_span c d) U V g p q
  exact ⟨e,fun s => (congrArg e (middle_chart c s).symm).trans
    ((j _).trans (congrArg torus (l s)))⟩

theorem fibre_knot {x y : Expr}
    (a : x.box) (b : y.box) (h : V.UnitVal (x.vec.pair y.vec))
    (E : Realization (piece (.sum x y)).cover.port (Homeomorph.refl _)) :
    TorusKnot E.knot x.vec.q y.vec.q := by
  obtain ⟨e,j⟩ := on_torus a b h E
  refine ⟨e,?_⟩
  ext p
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    obtain ⟨s,rfl⟩ := phase_quotient.surjective u
    exact ⟨s,(j s).symm⟩
  rintro ⟨s,rfl⟩
  exact ⟨_,⟨phase s,rfl⟩,j s⟩

theorem denominators (b : Bool) :
    (firstBox b).box ∧ (secondBox b).box ∧
    V.UnitVal ((firstBox b).vec.pair (secondBox b).vec) ∧
    (firstBox b).vec.q = 2 ∧ (secondBox b).vec.q = 3 := by
  cases b <;> refine ⟨True.intro,True.intro,?_,rfl,rfl⟩ <;> unfold V.UnitVal <;> decide

/-- Either hand is carried by a homeomorphism of the surrounding
sphere to the (2,3) curve on the product torus. -/
theorem trefoil (b : Bool) (E : Realization (piece (hand b)).cover.port verticalChart) :
    TorusKnot E.knot 2 3 := by
  obtain ⟨F,k⟩ := hand_chart b E
  obtain ⟨a,c,d,u,v⟩ := denominators b
  rw [← k,← u,← v]
  exact fibre_knot a c d F

theorem partner_trefoil (E : Realization (piece partner).cover.port horizontalChart) :
    TorusKnot E.knot 2 3 := by
  obtain ⟨F,r⟩ := partner_core (hand false) E
  change F.knot = E.knot at r
  rw [← r]
  exact trefoil _ F

end Jones.Arborescent.Pillow.Geometry.Direct
