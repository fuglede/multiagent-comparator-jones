import ArborescentTopology.Jet235

/-!
# A curvature formula for all traces with only (2,3,5) components
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent Assembly

variable {ρ : Marks} {z : Jones.Arborescent.Tree.Presentation} {p : Picture z}
    {x y : Expr} {K : Set RoundThree}

theorem parts_curvature (t : Trace ρ x y p) (e : Parts235 z) (d : Det x.col y.col) :
    Raw.K x.col y.col = 48 * (z.score.level : ℚ) := by
  induction t with
  | root r _ ih =>
    rw [Raw.K,r.sound.1]
    exact ih e (r.det d)
  | wind l v w _ ih =>
    obtain ⟨i,k⟩ := trace_wind l v w d
    exact k.trans (ih e i)
  | @split _ x y z s u _ _ h f _ _ ih jh =>
    obtain ⟨a,b,c⟩ := Raw.separate (x := x) (y := y) h f d
    rw [Expr.col,c,ih e.1 a,jh e.2 b]
    change _ = 48 * ((s.score.level + u.score.level : ℤ) : ℚ)
    rw [Int.cast_add,mul_add]
  | base a b _ =>
    rw [rational_cap (Expr.rational a) (Expr.rational b) d]
    change 0 = 48 * ((0:ℤ) : ℚ)
    norm_num
  | @triple _ _ _ _ v f l m n i j k a b c =>
    have u : (Jones.Arborescent.Tree.Presentation.single v).valid := ((Picture.single f l m n).draw ⟨0,0⟩ ⟨0,0⟩).1.valid
    rw [jet_triple i j k a b c e d,(Connector.first_iff u).mpr e,Int.cast_one,mul_one]
  | edge => exact False.elim e

theorem parts_presented (P : Presentation K) (i : IsConnected K)
    (u : V.UnitVal (value P.coefficients)) (t : Trace ρ P.left.raw P.right.raw p) (e : Parts235 z) :
    (curvature P.coefficients : ℚ) = 48 * LMO.connected z := by
  have g : Represents P.left.raw P.right.raw _ P.coefficients :=
    oriented_represents _ _ (P.single i)
  rw [← g.invariants.2,LMO.connected_eq (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid]
  exact parts_curvature t e (g.det u)

end Jones.Arborescent.Pillow.Geometry.Direct
