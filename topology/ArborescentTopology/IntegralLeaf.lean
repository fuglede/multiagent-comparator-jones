import ArborescentTopology.TerminalDraw

/-!
# Absorbing an integral leaf into the adjacent tangle of the closed knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Redraw

open Topology unitInterval Ball SumBall

open Raw (Expr Wind infBox)
open Raw.Moves Three

variable {x y z d : Expr} {n : ℤ} {A B C : Set Ball}

theorem integral_leaf (c : Placed join z C) (h : z.box) (u : z.vec.q.natAbs = 1) :
    C = action (M.twist (z.vec.p*z.vec.q)) ⟨0,0⟩ flat := by
  change _ = action _ _ (slope ⟨1,0⟩)
  rw [c.rational_eq h, action_slope _ _ _ (twist_det _)]
  apply slope_sign
  have t : z.vec.q = 1 ∨ z.vec.q = -1 := by omega
  rcases t with e|e
  · left
    apply V.eq <;> simp [M.act, M.twist, e]
  · right
    apply V.eq <;> simp [M.act, M.twist, e, V.sign]

theorem wind_placement (w : Wind n x d) (a : Placed join x A) (k : V) :
    Placed join d (action (M.twist n) k A) := by
  induction w generalizing k with
  | start => exact a.translate k
  | @down n x y _ i =>
    refine ⟨k, _, i a ⟨0,0⟩, ?_⟩
    rw [action_comp, twist_mul, Int.add_comm n 1]
    simp [M.plus, M.act, M.twist]
  | @back n x y _ i =>
    refine ⟨k, _, i a ⟨0,0⟩, ?_⟩
    rw [action_comp, twist_mul, show n-1 = -1+n by omega]
    simp [M.plus, M.act, M.twist]

theorem wind_motion (a : Placed join x A) (b : Placed join y B)
    (c : Placed join z C) (h : z.box) (u : z.vec.q.natAbs = 1)
    (w : Wind (z.vec.p*z.vec.q) x d) :
    ∃ D, Placed join d D ∧ Ambient (numerator (join A B) C) (numerator D B) := by
  rw [integral_leaf c h u]
  have k := slide_motion (z.vec.p*z.vec.q) B (placed_collared a) collared_flat
  have e := k.trans (associate _ _ _)
  exact ⟨_, wind_placement w a _,
    e.trans (numerator_relative (.refl _) (neutral (placed_collared b)).symm)⟩

theorem vertical_leaf (c : Placed join z C) (h : z.box) (u : z.vec.q = 0) :
    C = slope ⟨0,1⟩ :=
  (vertical_placed C).mp ((Placed.move_iff ((axes h).2 u)).mp c)

theorem infinity : Placed join infBox (slope ⟨0,1⟩) :=
  (Placed.move_iff (Move.half (x:=Vt) trivial).sym).mp ((vertical_placed _).mpr rfl)

end Jones.Arborescent.Pillow.Geometry.Redraw
