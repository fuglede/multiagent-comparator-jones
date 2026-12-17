import ArborescentTopology.RestoreBalls

/-!
# Every collared vertical cut of an embedded circle is a connected sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Graph Patch
open Comparison (hemi hemi_eq hemi_wall hemi_embed)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K L M : Set RoundThree} {A B : Set Ball} {S T : Set X} {x y : X}

open Ball

attribute [local irreducible] Ball.pt Three.round hem polarBlock

open Extremal (closeCap)

open Screen (reversed_cap reversed image_inverse)
open Resolution (mirror_join)

theorem mirror_collared (a : Collared A) : Collared (mirror '' A) := by
  apply a.cone
  change reflect '' {p : Boundary | Path.Corner p} = {p | Path.Corner p}
  rw [← corners_lines, reflected_lines]
  rfl

theorem sum_halves (A B : Set Ball) :
    Ambient (closeCap (join A B)) (halves (join B (cap half)) (join (mirror '' A) (cap half))) := by
  rw [halves_round]
  apply Ambient.transport
  change Ambient (numerator (join A B) (slope ⟨0,1⟩)) _
  rw [vertical_join]
  have v := four_balls A B (cap half) (mirror '' cap half)
  unfold numerator at v
  rwa [mirror_join _ A,Screen.mirror_mirror] at v

theorem long_cap (A : Set Ball) :
    Ambient (closeCap A) (halves (join A (cap half)) rays) := by
  rw [halves_round]
  exact (cap_link A).transport Three.round

theorem reflected_cap (A : Set Ball) :
    ∃ e : RoundThree ≃ₜ RoundThree, e '' halves (join (mirror '' A) (cap half)) rays = closeCap A := by
  obtain ⟨H,_,d⟩ := (((reversed_cap A).transport Three.round).trans (long_cap _)).symm
  let e := (Three.round.symm.trans reversed.symm).trans Three.round
  refine ⟨(H.atTime 1).trans e,?_⟩
  change (fun x => e (H.atTime 1 x)) '' _ = _
  rw [← Set.image_image,d]
  have m : e '' (Three.round '' (reversed '' Screen.capClose A)) =
      Three.round '' (reversed.symm '' (Three.round.symm '' (Three.round '' (reversed '' Screen.capClose A)))) := by
    simp only [Set.image_image]
    rfl
  rw [m,image_inverse,image_inverse]
  rfl

end Jones.Arborescent.Pillow.Geometry.Direct
