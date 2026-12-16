import ArborescentTopology.Translations

/-!
# Expanding a placed Conway expression into explicit crossing balls
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

open Ball SumBall

def draw : Expr → Diagram
  | .flat => .horizontal
  | .turn x => .turn (draw x)
  | .down x => .sum (draw x) (.tile false)
  | .back x => .sum (draw x) (.tile true)
  | .sum x y => .sum (draw x) (draw y)

theorem draw_count (x : Expr) : (draw x).count = x.cost := by
  induction x <;> simp_all [draw, count, Expr.cost]

theorem draw_step (i : Bool) (x : Expr) : draw (step i x) = .sum (draw x) (.tile i) := by
  cases i <;> rfl

theorem translate_action (A : Set Ball) (g : M) (k l : V) :
    action g k A = action M.one ⟨k.q-l.q, k.p-l.p⟩ (action g l A) := by
  rw [action_comp]
  simp [M.mul, M.one, M.act, M.plus]

theorem draw_twist {x : Expr} {A : Set Ball} (i : Bool) (k : V) (a : Placed join x A)
    {d : Diagram} (r : Relative A d.realize) :
    Relative (action (M.twist (SumBall.exponent i)) k A)
      ((d.sum (.tile i)).translate k).realize := by
  have t := (twist_crossing (placed_collared a) i).trans
    (join_relative r (.refl (crossing i)))
  rw [translate_action _ _ _ ⟨0,0⟩]
  simp only [Int.sub_zero]
  exact action_relative t _ _ (by decide)

theorem diagram_of_placement {x : Expr} {A : Set Ball} (a : Placed join x A) :
    ∃ d : Diagram, d.unmark = draw x ∧ Relative A d.realize := by
  induction x generalizing A with
  | flat =>
    rw [Placed] at a
    subst A
    exact ⟨.horizontal, rfl, .refl _⟩
  | turn x i =>
    obtain ⟨k, B, b, rfl⟩ := a
    obtain ⟨d, e, r⟩ := i b
    refine ⟨d.turn.translate ⟨k.q, k.p-1⟩, by rw [unmark, unmark, e, draw], ?_⟩
    rw [translate_action _ _ _ ⟨0,1⟩]
    simp only [Int.sub_zero]
    exact action_relative (action_relative r _ _ (by decide)) _ _ (by decide)
  | down x i =>
    obtain ⟨k, B, b, rfl⟩ := a
    obtain ⟨d, e, r⟩ := i b
    exact ⟨_, by simp only [unmark, e, draw], draw_twist false k b r⟩
  | back x i =>
    obtain ⟨k, B, b, rfl⟩ := a
    obtain ⟨d, e, r⟩ := i b
    exact ⟨_, by simp only [unmark, e, draw], draw_twist true k b r⟩
  | sum x y i j =>
    obtain ⟨k, B, C, b, c, rfl⟩ := a
    obtain ⟨d, e, r⟩ := i b
    obtain ⟨f, g, s⟩ := j c
    exact ⟨(d.sum f).translate k, by rw [unmark, unmark, e, g, draw],
      action_relative (join_relative r s) _ _ (by decide)⟩

theorem draw_presentation {x y : Expr} {A B : Set Ball} (a : Placed join x A) (b : Placed join y B) :
    ∃ P : Presentation (Three.round '' Three.numerator A B),
      P.left.unmark = draw x ∧ P.right.unmark = draw y ∧
      P.left.count = x.cost ∧ P.right.count = y.cost := by
  obtain ⟨d, h, r⟩ := diagram_of_placement a
  obtain ⟨e, k, s⟩ := diagram_of_placement b
  refine ⟨⟨d, e, (Three.numerator_relative r s).transport Three.round⟩, h, k, ?_, ?_⟩
  · exact (count_unmark d).symm.trans ((congrArg count h).trans (draw_count _))
  · exact (count_unmark e).symm.trans ((congrArg count k).trans (draw_count _))

end Jones.Arborescent.Pillow.Geometry.Diagram
