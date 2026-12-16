import ArborescentTopology.EvenPartner

/-!
# Realizing a normalizing word while keeping the same exterior
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Branched Charts Periods
attribute [local instance] Branched.two_pos

def shift (i : Bool) (d : Diagram) := d.sum (.tile i)
def shear (i : Bool) : M.Marking := ⟨M.twist (SumBall.exponent i),⟨0,0⟩⟩

theorem shift_vec (i : Bool) (d : Diagram) :
    (shift i d).raw.vec = (shear i).linearPart.act d.raw.vec := by
  cases i <;> apply V.eq <;> simp [shift,shear,raw,M.act,M.twist,SumBall.exponent,
    Expr.vec,V.shift,V.sum,Moves.step,Moves.O] <;> ring

theorem shift_col (i : Bool) (d : Diagram) :
    (shift i d).raw.col = (if i then B else D) d.raw.col := by
  cases i
  · change join d.raw.col (D H) = D d.raw.col
    rw [Raw.add_comm,add_D,addH]
  change join d.raw.col (B H) = B d.raw.col
  rw [Raw.add_comm,add_B,addH]

theorem shift_relative (i : Bool) (d : Diagram) :
    Ball.Relative (Pillow.Geometry.action (shear i).linearPart (shear i).offset d.realize)
      (shift i d).realize := by
  obtain ⟨A,u,v⟩ := d.placed
  exact (SumBall.action_relative v.symm _ _ (Redraw.twist_det _)).trans
    ((SumBall.twist_crossing (SumBall.placed_collared u) i).trans
      (SumBall.join_relative v (.refl _)))

theorem draw_col (x : Expr) : (draw x).raw.col = x.col := by
  induction x with
  | flat => rfl
  | turn x h =>
    change S (draw x).raw.col = S x.col
    rw [h]
  | down x h =>
    change (shift false (draw x)).raw.col = D x.col
    rw [shift_col,h];rfl
  | back x h =>
    change (shift true (draw x)).raw.col = B x.col
    rw [shift_col,h];rfl
  | sum x y h k =>
    change join (draw x).raw.col (draw y).raw.col = join x.col y.col
    rw [h,k]

theorem column_eq {x y : Expr} (h : x.col = y.col) : x.vec = y.vec := by
  have t := x.atVec
  rw [h] at t
  exact V.eq (Rat.intCast_inj.mp (t.1.symm.trans y.atVec.1))
    (Rat.intCast_inj.mp (t.2.symm.trans y.atVec.2))

theorem draw_vec (x : Expr) : (draw x).raw.vec = x.vec := column_eq (draw_col x)

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {d : Diagram}

structure Exterior (X : Type) [TopologicalSpace X] (d : Diagram) where
  cover : TangleCover X d.realize
  axial : Axial cover
  border : Bordered cover.port
  profile : Profile cover.port d.raw.vec

def initial (h : Primitive d.raw.vec) : Exterior (Piece.diagram d).X d :=
  ⟨_,diagram_axial _,diagram_bordered _,diagram_profile _ h⟩

namespace Exterior

variable (U : Exterior X d)

def turn : Exterior X d.turn :=
  ⟨_,U.axial.mark ⟨M.turn,⟨0,1⟩⟩ (by decide),
    U.border.mark ⟨M.turn,⟨0,1⟩⟩ (by decide),U.profile.mark ⟨M.turn,⟨0,1⟩⟩ (by decide)⟩

def twist (i : Bool) : Exterior X (shift i d) :=
  let P : Piece d.realize := ⟨X,U.cover⟩
  let R := P.mark (shear i).linearPart (shear i).offset (Redraw.twist_det _)
  ⟨(R.move (shift_relative i d)).cover,
    Axial.move (U := R) (U.axial.mark (shear i) (Redraw.twist_det _)) _,
    Bordered.move (U := R) (U.border.mark (shear i) (Redraw.twist_det _)) _,
    by rw [shift_vec];exact U.profile.mark (shear i) (Redraw.twist_det _)⟩

theorem chart {x y : Raw.C} (h : Splice.Chart x y) :
    ∀ {d : Diagram}, Exterior X d → d.raw.col = x →
      ∃ e : Diagram, Nonempty (Exterior X e) ∧ e.raw.col = y := by
  induction h with
  | start => exact fun {d} E t => ⟨d,⟨E⟩,t⟩
  | turn _ ih => exact fun {d} E t => ih E.turn (congrArg S t)
  | back _ ih => exact fun {d} E t => ih (E.twist true) (by rw [shift_col,t];rfl)
  | down _ ih => exact fun {d} E t => ih (E.twist false) (by rw [shift_col,t];rfl)

end Exterior

end Jones.Arborescent.Pillow.Geometry.EvenFillings
