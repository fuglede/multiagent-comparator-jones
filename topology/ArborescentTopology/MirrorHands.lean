import ArborescentTopology.MirrorTriple

/-!
# Simultaneous reversal of the two trefoil hands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Ball Screen Extremal Examples

theorem mirror_pair (b : Bool) :
    SumBall.mirror '' place (pairBox b) =
      Geometry.action M.one (shiftBy true false) (place (pairBox (!b))) := by
  rw [pair_slopes,pair_slopes,Resolution.mirror_join,mirror_slope,mirror_slope]
  have e := Insertion.flip_attach true false true (slope ⟨2,handSign (!b)⟩)
    (slope ⟨3,-handSign (!b)⟩)
  rw [shift_fixed,shift_fixed] at e
  cases b <;> exact e.symm

def reflectMatrix := Geometry.reflection.linearPart

theorem mirror_action (g : M) (k : V) (A : Set Ball) :
    ∃ l, SumBall.mirror '' Geometry.action g k A =
      Geometry.action (reflectMatrix.mul (g.mul reflectMatrix)) l (SumBall.mirror '' A) := by
  have t : SumBall.mirror '' Geometry.action g k A =
      Geometry.action reflectMatrix ⟨1,0⟩ (Geometry.action g k
        (Geometry.action reflectMatrix ⟨1,0⟩ (SumBall.mirror '' A))) := by
    change _ = SumBall.mirror '' Geometry.action g k (SumBall.mirror '' (SumBall.mirror '' A))
    rw [mirror_mirror]
  rw [action_comp,action_comp,M.assoc] at t
  exact ⟨_,t⟩

theorem hand_wind (b : Bool) :
    ∃ k, place (hand b) = Geometry.action (handInverse b).inv k (place (pairBox b)) := by
  cases b
  · refine ⟨⟨1,-6⟩,?_⟩
    rw [pair_unwind,action_comp]
    exact (action_id _).symm
  refine ⟨⟨0,1⟩,?_⟩
  rw [pair_unwind,action_comp]
  exact (action_id _).symm

theorem mirror_hand (b : Bool) :
    ∃ k, SumBall.mirror '' place (hand b) = Geometry.action M.one k (place (hand (!b))) := by
  obtain ⟨k,e⟩ := hand_wind b
  rw [e]
  obtain ⟨l,h⟩ := mirror_action (handInverse b).inv k (place (pairBox b))
  rw [h,mirror_pair,pair_unwind,action_comp,action_comp]
  have t : (reflectMatrix.mul ((handInverse b).inv.mul reflectMatrix)).mul
      (M.one.mul (handInverse (!b))) = M.one := by cases b <;> rfl
  rw [M.assoc,t]
  exact ⟨_,rfl⟩

theorem mirror_partner (c : Bool) :
    ∃ k, SumBall.mirror '' place (turn3 (hand c)) =
      Geometry.action returnTurn k (place (hand (!c))) := by
  have t : place (turn3 (hand c)) = Geometry.action returnTurn ⟨1,0⟩ (place (hand c)) := by
    simp only [turn3,place,action_comp]
    rfl
  obtain ⟨k,h⟩ := mirror_hand c
  obtain ⟨l,g⟩ := mirror_action returnTurn ⟨1,0⟩ (place (hand c))
  rw [t,g,h,action_comp,show (reflectMatrix.mul (returnTurn.mul reflectMatrix)).mul M.one =
    M.turn by rfl,signed_turn]
  exact ⟨_,rfl⟩

theorem hands_sign (b c : Bool) :
    Nonempty ((twoHands (!b) (!c)).Space ≃ₜ (twoHands b c).Space) := by
  have h := (round_cover (piece (hand b)).cover (piece (turn3 (hand c))).cover).transport
    oppositeSphere
  have m := reflect_numerator (place (hand b)) (place (turn3 (hand c)))
  obtain ⟨k,t⟩ := mirror_hand b
  obtain ⟨l,u⟩ := mirror_partner c
  rw [t,u] at m
  let g : M.Marking := ⟨M.one,k⟩
  have s := transfer (place (hand (!b))) (Geometry.action returnTurn l (place (hand (!c))))
    g (by rfl)
  change Ambient _ (numerator _ (Geometry.action (opposite g).linearPart (opposite g).offset
    (Geometry.action returnTurn l (place (hand (!c)))))) at s
  rw [opposite_part,action_comp,show g.linearPart.adj.mul returnTurn = returnTurn by rfl] at s
  exact displaced_splice _ _ _ h ((axial _).close (axial _))
    (m.trans (s.transport Three.round))

end Jones.Arborescent.Pillow.Geometry.Direct
