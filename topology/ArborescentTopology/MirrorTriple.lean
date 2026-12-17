import ArborescentTopology.LevelModels

/-!
# Reflection of a marked closure and the two signs of the exceptional triple
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Ball Screen Extremal Examples

theorem reverse_numerator (A B : Set Ball) :
    Ambient (reversed '' numerator A B) (numerator (SumBall.mirror '' A) (SumBall.mirror '' B)) := by
  have e : reversed '' numerator A B = numerator (SumBall.mirror '' B) (SumBall.mirror '' A) := by
    change reversed '' link A (SumBall.mirror '' B) = link (SumBall.mirror '' B) (SumBall.mirror '' (SumBall.mirror '' A))
    rw [mirror_mirror,reversed_link]
  rw [e]
  exact numerator_swap _ _

def oppositeSphere := (Three.round.symm.trans reversed).trans Three.round

theorem reflect_numerator (A B : Set Ball) :
    Ambient (oppositeSphere '' (Three.round '' numerator A B))
      (Three.round '' numerator (SumBall.mirror '' A) (SumBall.mirror '' B)) := by
  have h : oppositeSphere '' (Three.round '' numerator A B) =
      Three.round '' (reversed '' numerator A B) := by
    simp only [Set.image_image,oppositeSphere,Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply]
  rw [h]
  exact (reverse_numerator _ _).transport Three.round

theorem mirror_slope (d : V) : SumBall.mirror '' slope d = slope d.dual := reflected_slope d

theorem reverse_signed (i : ℤ) :
    Ambient (oppositeSphere '' (Three.round '' Signed i)) (Three.round '' Signed (-i)) := by
  have m := reflect_numerator (join (slope ⟨2,-i⟩) (slope ⟨3,i⟩)) (slope ⟨5,i⟩)
  rw [Resolution.mirror_join,mirror_slope,mirror_slope,mirror_slope] at m
  exact m.trans ((reverse_boxes ..).transport Three.round)

theorem triple_sign (b : Bool) :
    Nonempty ((tripleCover b).Space ≃ₜ (tripleCover (!b)).Space) := by
  have h := (round_cover (piece (pairBox b)).cover (piece (five b)).cover).transport oppositeSphere
  have m := reverse_signed (Extremal.handSign b)
  rw [← signed_place,show -Extremal.handSign b = Extremal.handSign (!b) by cases b <;> rfl,
    ← signed_place] at m
  obtain ⟨_,v,_⟩ := presented_cover (piece (pairBox (!b))).cover (piece (five (!b))).cover m
  obtain ⟨e,_⟩ := Comparison.unique h v ((axial _).close (axial _)) ((axial _).close (axial _))
  exact ⟨e⟩

theorem triple_first (b : Bool) : Nonempty ((tripleCover false).Space ≃ₜ (tripleCover b).Space) := by
  cases b
  · exact ⟨Homeomorph.refl _⟩
  exact triple_sign false

end Jones.Arborescent.Pillow.Geometry.Direct
