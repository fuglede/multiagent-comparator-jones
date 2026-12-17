import ArborescentTopology.PlacedCriteria

/-!
# The peripheral chart of a trefoil branch in either hand
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Ball Examples Assembly

def handSign : Bool → ℤ
  | false => -1
  | true => 1

/-- Inverse linear part of the six twists and quarter turns in the model. -/
def handInverse : Bool → M
  | false => ⟨6,1,-1,0⟩
  | true => ⟨6,-1,1,0⟩

theorem pair_slopes (b : Bool) :
    place (pairBox b) = join (slope ⟨2,handSign b⟩) (slope ⟨3,-handSign b⟩) := by
  rw [pairBox,place,(placed _).rational_eq (denominators b).1,
    (placed _).rational_eq (denominators b).2.1]
  cases b <;> rfl

theorem pair_unwind (b : Bool) :
    place (pairBox b) = Geometry.action (handInverse b) (if b then ⟨1,0⟩ else ⟨0,1⟩)
      (place (hand b)) := by
  cases b
  · change place (pairBox false) = Geometry.action _ _
      (place (twists true 6 (turn3 (pairBox false))))
    simp only [twists,Moves.step,turn3,place,action_comp]
    exact (action_id _).symm
  change place (pairBox true) = Geometry.action _ _
    (place (twists false 6 (pairBox true).turn))
  simp only [twists,Moves.step,place,action_comp]
  exact (action_id _).symm

def handMatrix (s : Slot) (b : Bool) := (M.twist (-s.x.p)).mul (handInverse b)

structure HandMark (s : Slot) (g : M) : Prop where
  det : g.det = 1
  longitude : g.act ⟨1,0⟩ = s.w
  meridian : V.Projective (g.adj.act s.x) ⟨0,1⟩

theorem hand_mark (s : Slot) (b : Bool) (x : s.x.q = 1) (w : s.w.q = 6)
    (e : s.x.pair s.w = handSign b) : HandMark s (handMatrix s b) := by
  constructor
  · rw [handMatrix,M.det_mul,Redraw.twist_det]
    cases b <;> rfl
  · apply V.eq <;> cases b <;>
      simp only [handMatrix,handInverse,M.act,M.mul,M.twist,V.pair,x,w,handSign] at * <;> omega
  · cases b
    · right
      apply V.eq <;> simp [handMatrix,handInverse,M.act,M.mul,M.adj,M.twist,x,V.sign]
      omega
    left
    apply V.eq <;> simp [handMatrix,handInverse,M.act,M.mul,M.adj,M.twist,x]
    omega

theorem hand_shifts {x y z : V} {e : ℤ} (a : x.q = 1) (c : y.q = 2) (d : z.q = 3)
    (h : x.pair (y.sum z) = e) :
    ∃ j k : ℤ, -x.p+j+k = 0 ∧ y.shift j = ⟨2,e⟩ ∧ z.shift k = ⟨3,-e⟩ := by
  simp only [V.sum,V.pair,a,c,d] at h
  refine ⟨(e-y.p)/2,(-e-z.p)/3,?_⟩
  simp only [V.shift,c,d,V.mk.injEq,true_and]
  omega

open Screen Extremal

variable {s : Slot} {y z : V}

theorem hand_sorted (a : s.x.q = 1) (c : y.q = 2) (d : z.q = 3) (e : s.w = y.sum z)
    (l : Collared (slope y)) (r : Collared (slope z)) :
    ∃ b k, HandMark s (handMatrix s b) ∧ Relative (join (slope y) (slope z))
      (Geometry.action (handMatrix s b) k (place (hand b))) := by
  obtain ⟨b,h⟩ : ∃ b, s.x.pair s.w = handSign b := by
    rcases s.unit with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  have t := hand_mark s b a (by simp [e,V.sum,c,d]) h
  rw [e] at h
  obtain ⟨j,k,g,u,v⟩ := hand_shifts a c d h
  have m := Redraw.balanced l r _ _ _ g
  simp only [action_slope _ _ _ (Redraw.twist_det _),Raw.shift_action,u,v] at m
  rw [← pair_slopes b,pair_unwind b,action_comp] at m
  exact ⟨b,_,t,m⟩

theorem hand_boxes (a : s.x.q = 1) (c : y.q = 2 ∧ z.q = 3 ∨ y.q = 3 ∧ z.q = 2)
    (e : s.w = y.sum z) (l : Collared (slope y)) (r : Collared (slope z)) :
    ∃ b k, HandMark s (handMatrix s b) ∧ Relative (join (slope y) (slope z))
      (Geometry.action (handMatrix s b) k (place (hand b))) := by
  rcases c with ⟨i,j⟩|⟨i,j⟩
  · exact hand_sorted a i j e l r
  have u : s.w = z.sum y := by
    rw [e]
    apply V.eq <;> simp only [V.sum] <;> ring
  obtain ⟨b,k,t,h⟩ := hand_sorted a j i u r l
  have f := Insertion.flip_attach true false true (slope z) (slope y)
  rw [shift_fixed,shift_fixed] at f
  change Geometry.action M.one (shiftBy true false) (join (slope z) (slope y)) =
    join (slope y) (slope z) at f
  have m := action_relative h M.one (shiftBy true false) (by decide)
  rw [f,action_comp,show M.one.mul (handMatrix s b) = handMatrix s b by
    apply M.eq <;> simp [M.mul,M.one]] at m
  exact ⟨b,_,t,m⟩

end Jones.Arborescent.Pillow.Geometry.Direct
