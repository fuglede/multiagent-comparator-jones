import ArborescentTopology.DrawInput

/-!
# The realized state sum and oriented coefficients of the original expression
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

def Coherent (p q : Pairing) := ∀ f g : Test, ways p f g = ways q f g

theorem Coherent.turn {p q : Pairing} (a : Coherent p q) :
    Coherent (p.2,p.1) (q.2,q.1) := by
  intro f g
  funext n
  have t := congrFun (a g f) n
  simp only [ways] at t ⊢
  omega

theorem Coherent.sum {p q r s : Pairing} (a : Coherent p q) (b : Coherent r s) :
    Coherent (Laurent.compose p r) (Laurent.compose q s) := by
  intro f g
  funext n
  rw [sum_act, sum_act, a, b, b]

theorem Coherent.closing {p q r s : Pairing} (a : Coherent p q) (b : Coherent r s) (f : Test) :
    act (Moves.close p r) f = act (Moves.close q s) f := by
  funext n
  rw [pair_act, pair_act, top, top, bottom, bottom, a, b, b]

theorem append_crossing (p q : Pairing) :
    Coherent (Laurent.compose p (Laurent.compose q (bracket O))) (Laurent.compose q p) := by
  intro f g
  funext n
  rw [swap_act, assoc_act]
  have e (u v) : ways (bracket O) u v = u := by
    funext k
    simp [bracket, ways, act_cons, act_nil]
  rw [sum_act, sum_act q p]
  have h (u v) : ways (Laurent.compose (bracket O) p) u v = ways p u v := by
    funext k
    rw [sum_act, e]
  rw [h, h]

theorem coherent_draw (x : Expr) : Coherent (bracket (draw x).raw) (bracket x) := by
  induction x with
  | flat => exact fun _ _ => rfl
  | turn x i => exact i.turn
  | sum x y i j => exact i.sum j
  | down x i =>
    have t := i.sum (r := bracket (step false O)) (s := bracket (step false O)) (fun _ _ => rfl)
    exact fun f g => (t f g).trans (append_crossing (bracket x) positive f g)
  | back x i =>
    have t := i.sum (r := bracket (step true O)) (s := bracket (step true O)) (fun _ _ => rfl)
    exact fun f g => (t f g).trans (append_crossing (bracket x) negative f g)

variable {d e : Diagram} {x y : Expr}

theorem evaluate_draw (l : d.unmark = draw x) (r : e.unmark = draw y) (f : Test) (n : ℤ) :
    evaluate d e f n = act (closed x y) f n := by
  rw [expansion, ← raw_unmark d, ← raw_unmark e, l, r]
  exact congrFun ((coherent_draw x).closing (coherent_draw y) f) n

theorem normalized_draw (l : d.unmark = draw x) (r : e.unmark = draw y) (w k : ℤ) :
    normalized d e w k = coeff (jones x y w) k := by
  rw [normalized, evaluate_draw l r, coeff, jones, weight_times]
  rfl

theorem polynomial_draw (l : d.unmark = draw x) (r : e.unmark = draw y)
    (h : SingleCycle d e) :
    Represents x y (writhe (draw x) (draw y)) (polynomial d e) := by
  have t := writhe_unmark _ _ h
  rw [l,r] at t
  intro n
  rw [t, ← normalized_draw l r]
  exact oriented_coeff _ _ h ((writhe_iff _ _ h _).mpr rfl) _

theorem original_coefficients {A B : Set Ball} (a : Placed SumBall.join x A)
    (b : Placed SumBall.join y B) (h : IsConnected (Three.round '' Three.numerator A B)) :
    ∃ P : Presentation (Three.round '' Three.numerator A B),
      P.left.count = x.cost ∧ P.right.count = y.cost ∧
      Writhe P.left P.right (writhe (draw x) (draw y)) ∧
      Represents x y (writhe (draw x) (draw y)) P.coefficients ∧
      P.coefficients = polynomial (draw x) (draw y) := by
  obtain ⟨P,l,r,u,v⟩ := draw_presentation a b
  have s := P.single h
  have w := writhe_unmark _ _ s
  have p := polynomial_unmark _ _ s
  rw [l,r] at w p
  exact ⟨P,u,v,(writhe_iff _ _ s _).mpr w, polynomial_draw l r s, p.symm⟩

theorem draw_unmark (x : Expr) : (draw x).unmark = draw x := by
  induction x <;> simp_all [draw, unmark]

theorem draw_represents (x y : Expr) (h : SingleCycle (draw x) (draw y)) :
    Represents x y (writhe (draw x) (draw y)) (polynomial (draw x) (draw y)) :=
  polynomial_draw (draw_unmark _) (draw_unmark _) h

theorem single_draw (x y : Expr) (w : ℤ) (v : Poly)
    (h : Represents x y w v) (u : V.UnitVal (value v)) : SingleCycle (draw x) (draw y) := by
  apply single_of_represents (w := w) (v := v) _ u
  intro n
  rw [← normalized_coeff, normalized_draw (draw_unmark _) (draw_unmark _), h]

end Jones.Arborescent.Pillow.Geometry.Diagram
