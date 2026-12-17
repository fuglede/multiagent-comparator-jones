import ArborescentTopology.JonesOneIff

/-!
# The normalized and unnormalized unknot tests for arbitrary marked placements
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram.AtOne

open Raw Raw.Moves Raw.Laurent Resolution Flow

open Three

variable {x y : Expr} {A B : Set Ball} (a : Placed SumBall.join x A) (b : Placed SumBall.join y B)

include a b

theorem drawn_one_iff :
    (∀ n, coeff (polynomial (draw x) (draw y)) n = if n = 0 then 1 else 0) ↔
      Unknotted (Three.round '' Three.numerator A B) := by
  obtain ⟨P,l,r,_⟩ := draw_presentation a b
  rw [← l,← r,← jones_one_iff P]
  constructor
  · intro h
    have d := (single_unmark _ _).mp (single_of_one _ _ h)
    rwa [polynomial_unmark _ _ d] at h
  intro h
  have d := single_of_one P.left P.right h
  rw [polynomial_unmark _ _ d]
  exact h

theorem marked_one_iff :
    (∀ n, coeff (jones x y (writhe (draw x) (draw y))) n = if n = 0 then 1 else 0) ↔
      Unknotted (Three.round '' Three.numerator A B) := by
  refine ⟨fun h => arborescent_jones_one _ _ _ h a b,?_⟩
  intro u
  have t := (drawn_one_iff a b).mpr u
  exact fun n => (draw_represents _ _ (single_of_one _ _ t) n).trans (substitute_one _ t n)

theorem marked_monomial_iff :
    Monomial (closed x y) ↔ Unknotted (Three.round '' Three.numerator A B) := by
  refine ⟨fun h => Three.signed_monomial h _ _ a b,?_⟩
  intro u
  obtain ⟨P,l,r,_⟩ := draw_presentation a b
  obtain ⟨c,k,v,h⟩ := (Direct.monomial_iff P).mpr u
  refine ⟨c,k,v,fun n => ?_⟩
  have d := (evaluate_draw l r (fun i => if i = n then 1 else 0) 0).symm.trans (expansion ..)
  refine Eq.trans ?_ (h n)
  simpa only [act,zero_add,coeff] using d

theorem moves_iff :
    Moves.Circle x y ↔ Unknotted (Three.round '' Three.numerator A B) :=
  (exact_result _ _).1.trans (marked_monomial_iff a b)

end Jones.Arborescent.Pillow.Geometry.Diagram.AtOne
