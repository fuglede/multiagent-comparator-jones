import ArborescentTopology.ExteriorSplice

/-!
# Realize twists as changes of chart before passing to crossing diagrams
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

/-- A fixed placement with no translation at a sum. -/
def place : Expr → Set Ball
  | .flat => Ball.flat
  | .turn x => action M.turn ⟨0,1⟩ (place x)
  | .down x => action (M.twist 1) ⟨0,0⟩ (place x)
  | .back x => action (M.twist (-1)) ⟨0,0⟩ (place x)
  | .sum x y => join (place x) (place y)

theorem placed (x : Expr) : Placed join x (place x) := by
  induction x with
  | flat => rfl
  | turn _ h | down _ h | back _ h => exact ⟨_,_,h,rfl⟩
  | sum _ _ h k => exact ⟨⟨0,0⟩,_,_,h,k,(action_id _).symm⟩

theorem expanded (x : Expr) : Ball.Relative (place x) (draw x).realize := by
  induction x with
  | flat => exact .refl _
  | turn _ h => exact action_relative h M.turn ⟨0,1⟩ (by decide)
  | down x h =>
    exact (twist_crossing (placed_collared (placed x)) false).trans
      (join_relative h (.refl _))
  | back x h =>
    exact (twist_crossing (placed_collared (placed x)) true).trans
      (join_relative h (.refl _))
  | sum _ _ h k => exact join_relative h k

/-- Only binary nodes create seams. -/
def piece : (x : Expr) → Piece (place x)
  | .flat => Piece.horizontal
  | .turn x => (piece x).mark M.turn ⟨0,1⟩ (by decide)
  | .down x => (piece x).mark (M.twist 1) ⟨0,0⟩ (by decide)
  | .back x => (piece x).mark (M.twist (-1)) ⟨0,0⟩ (by decide)
  | .sum x y => (piece x).sum (piece y)

theorem axial (x : Expr) : Axial (piece x).cover := by
  induction x with
  | flat => exact standard_axial
  | turn _ h => exact h.mark ⟨M.turn,⟨0,1⟩⟩ (by decide)
  | down _ h => exact h.mark ⟨M.twist 1,⟨0,0⟩⟩ (by decide)
  | back _ h => exact h.mark ⟨M.twist (-1),⟨0,0⟩⟩ (by decide)
  | sum _ _ h k => exact h.sum k

theorem comparison (x : Expr) :
    ∃ e : (piece x).X ≃ₜ (Piece.diagram (draw x)).X,
      (∀ a, e ((piece x).cover.deck a) = (Piece.diagram (draw x)).cover.deck (e a)) ∧
      ∀ t, e ((piece x).cover.port t) = (Piece.diagram (draw x)).cover.port t :=
  Comparison.relative (axial x) (diagram_axial _) (expanded x)

theorem profile {x : Expr} (p : Primitive x.vec) :
    Profile (piece x).cover.port x.vec ∧ LocalExtension (piece x).X := by
  have t := Alexander.exterior_profile (axial x) (expanded x) (by rwa [draw_vec])
  rwa [draw_vec] at t

theorem coefficient {x : Expr} {n : ℤ} (p : Primitive x.vec) (a : Index x.col n) :
    Alexander.HasCoefficient (piece x).X n := by
  have k : Primitive (draw x).raw.vec := by rwa [draw_vec]
  have e := Alexander.index k
  have t : Alexander.amount (draw x) = 24 * (n:ℚ) := by
    rw [Alexander.amount,draw_col]
    exact a
  rw [t] at e
  push_cast at e
  rw [show (n:ℝ) = Alexander.a2 (draw x) k by linarith]
  exact Alexander.exterior_coefficient (axial x) (expanded x) k

end Jones.Arborescent.Pillow.Geometry.Direct
