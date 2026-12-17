import ArborescentTopology.AlexanderAssembly

/-!
# Alexander jets and first-order Jones columns on all primitive diagrams
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Raw Jones.TL₂.SecondOrder
attribute [local instance] Branched.two_pos

def amount (d : Diagram) := f d.raw.col + 1

theorem amount_sum (d e : Diagram) :
    amount (.sum d e) = combine d.raw.vec e.raw.vec (amount d) (amount e) := by
  rw [amount,Diagram.raw,Expr.col,f_join,d.raw.atVec.1,e.raw.atVec.1]
  unfold combine amount
  ring

theorem measured (d : Diagram) (a : Primitive d.raw.vec) :
    Measures (Piece.diagram d) d.raw.vec (amount d) := by
  induction d with
  | horizontal =>
    rw [show amount .horizontal = 0 by decide +kernel]
    exact horizontal
  | vertical =>
    rw [show amount .vertical = 0 by decide +kernel]
    exact (horizontal.marked M.turn ⟨0,0⟩ (by decide)).move Piece.vertical_step
  | tile b =>
    rw [show amount (.tile b) = 0 by cases b <;> decide +kernel]
    have t := (horizontal.marked _ ⟨0,0⟩ (Redraw.twist_det (SumBall.exponent b))).move
      (SumBall.single_crossing b)
    cases b <;> exact t
  | turn d ih =>
    rw [show amount (.turn d) = amount d by rw [amount,Diagram.raw,Expr.col,S,f_rotate];rfl]
    exact (ih (Primitive.of_mark (m := M.turn) a)).marked M.turn ⟨0,1⟩ (by decide)
  | translate k d ih =>
    have t := (ih a).marked M.one k (by decide)
    rw [action_one] at t
    exact t
  | sum d e ih jh =>
    have k : Primitive (d.raw.vec.sum e.raw.vec) := a
    rw [amount_sum]
    exact (ih k.parts.1).sum (jh k.parts.2.1) k

/-- The order polynomial from the dual of the abelianized commutator
subgroup. Its normalization here is monic with constant term one. -/
def polynomial (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) (m : V) :=
  let U := Piece.diagram d
  let _ := finite_dual d a z
  (operator _ (conjugation (peripheral U.cover.embedding.continuous z m))).charpoly

theorem jet (d : Diagram) (a : Primitive d.raw.vec) (z : Plane) (m : V)
    (w : Jones.Arborescent.Boundary.det m d.raw.vec = 1) :
    Normalized (polynomial d a z m) (amount d) := by
  obtain ⟨c,h,_,t,_,_,F,k⟩ := diagram d a z
  have b := diagram_finite d a 1 one_ne_zero c h t
  have j := (measured d a).jet 1 one_ne_zero c h t
  rw [Int.cast_one,one_pow,one_mul] at j
  have u := k m
  rw [w] at u
  have := finite_dual d a z
  have e : characteristic h = polynomial d a z m := intertwines _ _ F u
  rwa [← e]

end Jones.Arborescent.Pillow.Geometry.Alexander
