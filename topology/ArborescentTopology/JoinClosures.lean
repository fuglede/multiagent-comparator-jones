import ArborescentTopology.BudgetClose

/-!
# Shortening both sides of a vertical cut in a single ambient knot
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Raw (Expr Wind)
open Three Redraw

variable {T A B C : Set Ball} {x y z : Expr} {i j m n : ℤ} {q r : ℕ}

theorem close_side (i : Bool) (A B : Set Ball) :
    Ambient (capClose (attach i A B)) (numerator A (attach (!i) Screen.vertical B)) := by
  cases i
  · exact (SumBall.cycle B A _).trans (associate ..)
  exact associate ..

theorem attach_budget (a : Collared A) (d : Draws A m) (i : Bool) :
    Budget T (attach i Screen.vertical A) m 0 := by
  have v : Draws Screen.vertical 0 := ⟨Raw.infBox,_,Redraw.infinity,.refl _,rfl⟩
  have b := (Budget.plain (T := T) vertical_collared v).attach (.plain a d) i
  simpa only [zero_add] using b

/-- This quantifies over both ordinary placements and placements
containing a single distinguished input. -/
def Shorten (x y : Expr) (i : ℤ) :=
  ∀ {T A B m n q r}, Weighted T x A m q → Weighted T y B n r →
    Done T (numerator A B) (i+m+n) (q+r)

theorem one_side (a : Weighted T x A m 0) (b : Weighted T y B n r) (s : Bool)
    (u : Shorten x Raw.infBox i) (v : Shorten y Raw.infBox j) :
    Done T (capClose (attach s A B)) (i+j+(m+n)) r := by
  have h := u (a.relabel B) (Weighted.infinity
    (load_cap b.collar (!s) (distinguished b.collar (!s))))
  obtain ⟨D,k,c,d,e⟩ := h.2 rfl
  have f := v b (Weighted.infinity
    (load_cap c (!k) (attach_budget c d (!k))))
  rw [Nat.add_zero, show j+n+(i+m+0) = i+j+(m+n) by omega] at f
  exact f.pre ((close_side s A B).trans (e.trans (close_side k B D)))

theorem both_sides (a : Weighted T x A m q) (b : Weighted T y B n r)
    (u : Shorten x Raw.infBox i) (v : Shorten y Raw.infBox j) :
    Done T (capClose (join A B)) (i+j+(m+n)) (q+r) := by
  by_cases h : q = 0
  · subst q
    rw [zero_add]
    exact one_side a b true u v
  by_cases k : r = 0
  · subst r
    rw [add_zero, add_comm m n, add_comm i j]
    exact one_side b a false v u
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem winding (w : Wind i x z) (a : Weighted T x A m q) (k : V) :
    Weighted T z (action (M.twist i) k A) m q := by
  induction w generalizing k with
  | start => exact a.shift k
  | @down n x y _ ih =>
    refine ⟨k, _, ih a ⟨0,0⟩, ?_⟩
    rw [action_comp, twist_mul, Int.add_comm n 1]
    simp [M.plus, M.act, M.twist]
  | @back n x y _ ih =>
    refine ⟨k, _, ih a ⟨0,0⟩, ?_⟩
    rw [action_comp, twist_mul, show n-1 = -1+n by omega]
    simp [M.plus, M.act, M.twist]

theorem rewind {d : Expr} (a : Weighted T x A m q) (b : Weighted T y B n r)
    (h : z.box) (u : z.vec.q.natAbs = 1) (w : Wind (z.vec.p*z.vec.q) x d)
    (v : Shorten d y i) : Done T (numerator (join A B) (slope z.vec)) (i+m+n) (q+r) := by
  have c := (Placed.rational_iff (join := join) h).mpr rfl
  rw [integral_leaf c h u]
  have k := slide_motion (z.vec.p*z.vec.q) B a.collar collared_flat
  have e := k.trans (associate _ _ _)
  exact (v (winding w a _) b).pre
    (e.trans (numerator_relative (.refl _) (neutral b.collar).symm))

end Jones.Arborescent.Pillow.Geometry.Insertion
