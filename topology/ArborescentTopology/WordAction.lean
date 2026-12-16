import ArborescentTopology.Rebalance

/-!
# Using a short word with the offset required by an actual placement
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Redraw

open Topology unitInterval Ball SumBall

open Raw (Expr applyWord)
open Assembly

theorem compose_zero (g h : M) (A : Set Ball) :
    action (g.mul h) ⟨0,0⟩ A = action g ⟨0,0⟩ (action h ⟨0,0⟩ A) := by
  rw [action_comp]
  simp [M.plus, M.act]

theorem inv_mul (g h : M) : (g.mul h).inv = h.inv.mul g.inv := by
  apply M.eq <;> simp only [M.inv, M.mul] <;> ring

theorem word_zero (w : M.Word) (r : Bool) {x A} (a : Placed join x A) :
    Placed join (applyWord w r x) (action (if r then w.val.inv else w.val) ⟨0,0⟩ A) := by
  induction w generalizing r x A with
  | empty =>
    cases r <;> change Placed join x (action M.one ⟨0,0⟩ A) <;> rwa [action_id]
  | T => cases r <;> exact ⟨_,_,a,rfl⟩
  | S =>
    cases r
    · exact ⟨_,_,a,rfl⟩
    change Placed join _ (action (M.turn.mul (M.turn.mul M.turn)) ⟨0,0⟩ A)
    rw [compose_zero, compose_zero]
    exact ⟨_,_,⟨_,_,⟨_,_,a,rfl⟩,rfl⟩,rfl⟩
  | rev w i =>
    cases r
    · exact i true a
    · rw [M.Word.val, show w.val.inv.inv = w.val by simp [M.inv]]
      exact i false a
  | cat u v i j =>
    cases r
    · simp only [Bool.false_eq_true, ite_false, M.Word.val, compose_zero]
      exact i false (j false a)
    · simp only [ite_true, M.Word.val, inv_mul, compose_zero]
      exact j true (i true a)

theorem word_placed (w : M.Word) (k : V) {x A} (a : Placed join x A) :
    Placed join (applyWord w false x) (action w.val k A) := by
  rw [Diagram.translate_action _ _ _ ⟨0,0⟩]
  exact (word_zero w false a).translate _

/-- Exact number of crossing balls in a placement up to a relative isotopy. -/
def Draws (A : Set Ball) (n : ℤ) :=
  ∃ (x : Expr) (D : Set Ball), Placed join x D ∧ Relative A D ∧ (x.cost:ℤ) = n

variable {A B C : Set Ball} {n m : ℤ}

theorem Draws.diagram (a : Draws A n) :
    ∃ d : Diagram, Relative A d.realize ∧ (d.count:ℤ) = n := by
  obtain ⟨x, _, p, h, k⟩ := a
  obtain ⟨d, e, r⟩ := Diagram.diagram_of_placement p
  exact ⟨d, h.trans r, by rw [← Diagram.count_unmark, e, Diagram.draw_count, k]⟩

theorem Draws.move (a : Draws A n) (r : Relative B A) : Draws B n := by
  obtain ⟨x,D,p,h,k⟩ := a
  exact ⟨x,D,p,r.trans h,k⟩

theorem Draws.sum (a : Draws A n) (b : Draws B m) : Draws (join A B) (n+m) := by
  obtain ⟨x,D,p,h,rfl⟩ := a
  obtain ⟨y,E,q,g,rfl⟩ := b
  exact ⟨_,_,Three.putTogether p q, join_relative h g, by rw [Expr.cost, Nat.cast_add]⟩

theorem Draws.word (a : Draws A n) (w : M.Word) (k : V) :
    Draws (action w.val k A) (n+w.cost) := by
  obtain ⟨x,D,p,h,rfl⟩ := a
  exact ⟨_,_,word_placed w k p, action_relative h _ _ w.unimodular,
    by rw [(Raw.word w false x).2.1, Nat.cast_add]⟩

theorem Draws.edge {s t : V} {a b : Slot} {e : Edge a b}
    (h : Draws A n) (w : e.Words s t m) (k : V) :
    Draws (action e.marking.linearPart k A) (n+m) := by
  obtain ⟨d,r,rfl⟩ := w
  rw [← r.1]
  exact h.word _ _

theorem leaf {a : Slot} {x : Expr} (p : Placed join x A)
    (b : x.box) (j : a.x = Raw.orient x.vec) (w : LeafWords a n) (k : V) :
    Draws (action (M.twist a.n) k A) n := by
  obtain ⟨u,m,rfl⟩ := w
  have t := (Raw.word u false .flat).2.2 trivial
  have e : (applyWord u false .flat).vec = (M.twist a.n).act a.x := by
    rw [Raw.shift_action, ← m]
    exact (Raw.word u false .flat).1
  rw [p.rational_eq b, action_slope _ _ _ (twist_det _)]
  have l : slope ((M.twist a.n).act x.vec) = slope (applyWord u false .flat).vec := by
    rw [e, j]
    exact (slope_sign (Raw.carries _ (Raw.signed _))).symm
  exact ⟨_,_,(Placed.rational_iff t).mpr l, .refl _, by rw [(Raw.word u false _).2.1, Expr.cost,
    Nat.zero_add]⟩

end Jones.Arborescent.Pillow.Geometry.Redraw
