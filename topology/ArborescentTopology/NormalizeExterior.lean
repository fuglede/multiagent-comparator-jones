import ArborescentTopology.ExteriorChart

/-!
# Normalization at a primitive Conway column and realization of the cap
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Branched Charts Periods
attribute [local instance] Branched.two_pos

theorem rational_diagram {x : Expr} (u : x.box) :
    Ball.Relative (Ball.slope x.vec) (draw x).realize := by
  induction x with
  | flat => exact .refl _
  | turn x ih =>
    have t := SumBall.action_relative (ih u) M.turn ⟨0,1⟩ (by decide)
    rw [action_slope _ _ _ (by decide)] at t
    exact t
  | down x ih =>
    have t := (SumBall.action_relative (ih u) _ _ (Redraw.twist_det _)).trans
      (shift_relative false (draw x))
    rw [action_slope _ _ _ (Redraw.twist_det _)] at t
    have e : (M.twist (SumBall.exponent false)).act x.vec = x.vec.shift 1 := by
      apply V.eq <;> simp [M.twist,M.act,SumBall.exponent,V.shift,_root_.add_comm]
    rw [e] at t
    exact t
  | back x ih =>
    have t := (SumBall.action_relative (ih u) _ _ (Redraw.twist_det _)).trans
      (shift_relative true (draw x))
    rw [action_slope _ _ _ (Redraw.twist_det _)] at t
    have e : (M.twist (SumBall.exponent true)).act x.vec = x.vec.shift (-1) := by
      apply V.eq <;> simp [M.twist,M.act,SumBall.exponent,V.shift,_root_.add_comm]
    rw [e] at t
    exact t
  | sum => exact u.elim

theorem cap_relative (i : Bool) : Ball.Relative (Ball.slope (column i)) (box i).realize := by
  rw [← (partner_data i).2.1]
  exact rational_diagram (partner_data i).1

theorem normal_vec {d : Diagram} (p : d.raw.col.a.c = 1) (q : d.raw.col.b.c = 0) :
    d.raw.vec = ⟨1,0⟩ := by
  obtain ⟨a,b⟩ := d.raw.atVec
  apply V.eq
  · exact Rat.intCast_inj.mp (a.symm.trans p)
  exact Rat.intCast_inj.mp (b.symm.trans q)

theorem normalize (d : Diagram) (p : Primitive d.raw.vec) :
    ∃ e : Diagram, Nonempty (Exterior (Piece.diagram d).X e) ∧
      Splice.Chart d.raw.col e.raw.col ∧ e.raw.vec = ⟨1,0⟩ := by
  obtain ⟨v,j⟩ := p.companion
  obtain ⟨x,b,t⟩ := Raw.realize d.raw.vec v.dual (.inl ((dual_pair _ _).trans j))
  have a := x.atVec
  rw [t] at a
  have m : Matches d.raw.col x.col :=
    ⟨d.raw.atVec.1.trans a.1.symm,d.raw.atVec.2.trans a.2.symm⟩
  obtain ⟨z,k,l,r⟩ := Splice.undo b m
  obtain ⟨e,u,f⟩ := Exterior.chart k (initial p) rfl
  subst z
  exact ⟨e,u,k,normal_vec l r⟩

end Jones.Arborescent.Pillow.Geometry.EvenFillings
