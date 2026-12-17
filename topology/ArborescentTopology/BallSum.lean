import ArborescentTopology.VerticalKnotSum

/-!
# Connected sums with ball charts and radial collars at the two ends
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

/-- The cuts are allowed in any position. Charts carry the two halves onto
round balls with radial ends in a collar. The summands are specified up to
homeomorphism of pairs, allowing either orientation. -/
def BallSum (K L M : Set RoundThree) :=
  IsCircle K ∧ ∃ (A B : Set Ball) (e f g : RoundThree ≃ₜ RoundThree),
    StandardNear A poles ∧ StandardNear B poles ∧ e '' halves A B = K ∧
    f '' halves A rays = L ∧ g '' halves B rays = M

theorem BallSum.geometric (s : BallSum K L M) :
    KnotSum K L M ∧ IsCircle L ∧ IsCircle M := by
  obtain ⟨c,A,B,e,f,g,a,b,d,i,j⟩ := s
  have h := c.image e.symm
  rw [← d,Screen.image_inverse] at h
  obtain ⟨l,r⟩ := halves_segments a b h
  refine ⟨halves_sum a b e f g d i j h,?_,?_⟩
  · rw [← i]
    exact (restored_circle l a).image _
  rw [← j]
  exact (restored_circle r b).image _

def swapBalls := (Three.round.symm.trans Screen.reversed).trans Three.round

theorem swap_halves (A B : Set Ball) : swapBalls '' halves A B = halves B A := by
  rw [halves_round,halves_round,← Screen.reversed_link A B]
  change (fun x => Three.round (Screen.reversed (Three.round.symm x))) '' _ = _
  rw [← Set.image_image Three.round (fun x => Screen.reversed (Three.round.symm x)),
    ← Set.image_image Screen.reversed Three.round.symm,Screen.image_inverse]

theorem BallSum.symm (s : BallSum K L M) : BallSum K M L := by
  obtain ⟨c,A,B,e,f,g,a,b,d,i,j⟩ := s
  refine ⟨c,B,A,swapBalls.trans e,g,f,b,a,?_,j,i⟩
  change (fun x => e (swapBalls x)) '' _ = _
  rw [← Set.image_image,swap_halves,d]

theorem vertical_ball_sum (a : Collared A) (b : Collared B)
    (m : Ambient K (closeCap (join A B))) (c : IsCircle K) :
    BallSum K (closeCap A) (closeCap B) := by
  obtain ⟨H,_,e⟩ := (m.trans (sum_halves A B)).symm
  obtain ⟨F,_,d⟩ := (long_cap B).symm
  obtain ⟨g,i⟩ := reflected_cap A
  exact BallSum.symm ⟨c,_,_,_,_,_,long_ends b,long_ends (mirror_collared a),e,d,i⟩

theorem vertical_knot_sum (a : Collared A) (b : Collared B)
    (m : Ambient K (closeCap (join A B))) (c : IsCircle K) :
    KnotSum K (closeCap A) (closeCap B) ∧ IsCircle (closeCap A) ∧ IsCircle (closeCap B) :=
  (vertical_ball_sum a b m c).geometric

theorem ball_sum_of_cut (s : Trimming.Cut K L M) (h : IsCircle K) : BallSum K L M := by
  obtain ⟨_,_,_,_,a,b,_,_,m,rfl,rfl⟩ := s
  exact vertical_ball_sum a b m h

end Jones.Arborescent.Pillow.Geometry.Direct
