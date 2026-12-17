import ArborescentTopology.EdgeTranslation

/-!
# Every level-one trace leads to a signed triple or a splice of two hands
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Redraw Extremal Assembly Examples

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}
    {ρ : Marks} {z : Jones.Arborescent.Tree.Presentation} {p : Picture z}
    {x y : Expr} {A B : Set Ball}

def tripleCover (b : Bool) := splice (pairBox b) (five b)
def twoHands (b c : Bool) := splice (hand b) (turn3 (hand c))

def LevelModels (W : Type) [TopologicalSpace W] :=
  (∃ b, Nonempty ((tripleCover b).Space ≃ₜ W)) ∨
    (∃ b c, Nonempty ((twoHands b c).Space ≃ₜ W))

theorem signed_place (b : Bool) :
    numerator (place (pairBox b)) (place (five b)) = Signed (Extremal.handSign b) := by
  have t := (placed (five b)).rational_eq (by cases b <;> trivial)
  have f := (five_placed b).rational_eq (by cases b <;> trivial)
  rw [t,← f,pair_slopes]
  cases b <;> rfl

theorem triple_model (d : BranchMap r τ K) (j : Standard τ) (u : Factor K) :
    ∃ b, Nonempty ((tripleCover b).Space ≃ₜ W) := by
  obtain ⟨e,h,m⟩ := u
  obtain ⟨b,rfl⟩ : ∃ b, e = Extremal.handSign b := by
    rcases h with l|l
    · exact ⟨false,l⟩
    exact ⟨true,l⟩
  rw [← signed_place] at m
  obtain ⟨_,v,_⟩ := presented_cover (piece (pairBox b)).cover (piece (five b)).cover m
  obtain ⟨f,_⟩ := Comparison.unique v d ((axial _).close (axial _)) j
  exact ⟨b,⟨f⟩⟩

theorem first_trace (d : BranchMap r τ K) (j : Standard τ) (h : Trace ρ x y p)
    (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (s : Connector.first z) :
    LevelModels W := by
  induction h generalizing A B with
  | root r _ ih =>
    obtain ⟨D,E,i,k,t⟩ := root_motion r a b
    exact ih i k (m.trans (t.transport Three.round)) s
  | wind l v f _ ih =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,t⟩ := wind_motion x y z l v f
    exact ih g y (m.trans ((k.trans t).transport Three.round)) s
  | split u v l r ih jh =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    rcases s with ⟨p,q⟩|⟨p,q⟩
    · have t := circle_sound (Moves.from_trace r q) E _ y infinity
      have c := Screen.erase_right D (placed_collared y) t
      exact ih x infinity (m.trans ((k.trans c).transport Three.round)) p
    have t := circle_sound (Moves.from_trace l p) D _ x infinity
    have c := Screen.erase_left E (placed_collared x) t
    exact jh y infinity (m.trans ((k.trans c).transport Three.round)) q
  | base => exact False.elim s
  | triple u w r e g f =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨i,t,l⟩ := signed_triple x y z u w r e g f s
    exact .inl (triple_model d j ⟨i,t,m.trans ((k.trans l).transport Three.round)⟩)
  | edge i l g _ =>
    obtain ⟨b,c,k,u⟩ := hand_edge i l g a b s.1 s.2
    exact .inr ⟨b,c,displaced_splice _ _ k d j (m.trans (u.transport Three.round))⟩

theorem level_trace (d : BranchMap r τ K) (j : Standard τ) (h : Trace ρ x y p)
    (a : Placed join x A) (b : Placed join y B)
    (m : Ambient K (Three.round '' numerator A B)) (s : LMO.connected z = 1) :
    LevelModels W := by
  rw [LMO.connected_eq (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid,Int.cast_eq_one] at s
  exact first_trace d j h a b m ((Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.2.1 s)

theorem level_presented (P : Presentation K) (d : BranchMap r τ K) (j : Standard τ)
    (h : Trace ρ P.left.raw P.right.raw p) (s : LMO.connected z = 1) : LevelModels W := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  exact level_trace d j h a b
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round)) s

end Jones.Arborescent.Pillow.Geometry.Direct
