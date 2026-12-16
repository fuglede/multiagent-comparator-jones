import ArborescentTopology.Erase

/-!
# Removing all cuts with an unknotted side from a geometric realization
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Raw (Marks Expr Trace)
open Three Redraw Assembly Jones.Arborescent.Tree

def Trivial (S : Set Model) := Unknotted (Three.round '' S)

/-- Either one closed diagram suffices, or both capped sides at
the first remaining cut are nontrivial. Each side spends a positive
part of the available level. -/
inductive Plan : Set Model → ℤ → ℤ → Prop
  | leaf {S c n l} (d : ClosedDraw S c) (cost : c ≤ n) : Plan S n l
  | split {S A B i j l r n m}
      (a : Collared A) (b : Collared B)
      (e : Ambient S (capClose (join A B)))
      (x : ¬Trivial (capClose A)) (y : ¬Trivial (capClose B))
      (lp : 1 ≤ l) (rp : 1 ≤ r)
      (left : Plan (capClose A) i l) (right : Plan (capClose B) j r)
      (cost : i+j ≤ n) (level : l+r ≤ m) : Plan S n m

namespace Plan

variable {S T : Set Model} {i j l r : ℤ}

theorem extend (a : Plan T i l) (e : Ambient S T) (n : i ≤ j) (m : l ≤ r) : Plan S j r := by
  cases a with
  | leaf d k => exact .leaf (d.pre e) (k.trans n)
  | split a b f x y p q u v c h =>
    exact .split a b (e.trans f) x y p q u v (c.trans n) (h.trans m)

theorem nonnegative (a : Plan S i l) : 0 ≤ i := by
  induction a with
  | leaf d k =>
    obtain ⟨p,q,_,e⟩ := d
    omega
  | split => omega

end Plan

variable {x y : Expr} {A B : Set Ball} {n : ℤ} {s t : V} {ρ : Marks}
variable {d : Presentation} {p : Picture d}

theorem levels (p : Picture d) : 0 ≤ d.score.level ∧ (d.score.level = 0 ↔ d.trivial) := by
  obtain ⟨a, _, _⟩ := p.draw ⟨0,0⟩ ⟨0,0⟩
  have b := Connector.paper _ a
  exact ⟨b.1.1, b.2.2.2.1⟩

theorem positive (h : Trace ρ x Raw.infBox p) (a : Placed join x A)
    (k : ¬Trivial (capClose A)) : 1 ≤ d.score.level := by
  have v := (levels p).1
  have u : d.score.level ≠ 0 := fun e => k (circle_sound
    (Raw.Moves.from_trace h ((levels p).2.mp e)) A _ a infinity)
  omega

theorem prune (h : Trace ρ x y p) (a : Placed join x A) (b : Placed join y B)
    (w : p.Words s t n) : Plan (numerator A B) n d.score.level := by
  induction h generalizing A B n with
  | root r _ i =>
    obtain ⟨D,E,u,v,m⟩ := root_motion r a b
    exact (i u v w).extend m le_rfl le_rfl
  | wind u v f _ i =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨G,g,m⟩ := wind_motion x y z u v f
    exact (i g y w).extend (k.trans m) le_rfl le_rfl
  | @split _ _ _ _ L R P Q u v left right i j =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    rw [vertical_leaf z u v] at k
    obtain ⟨l,r,c,e,m⟩ := w
    have d := i x infinity c
    have g := j y infinity e
    change Plan _ _ (L.score.level + R.score.level)
    by_cases h : Trivial (capClose D)
    · exact g.extend (k.trans (erase_left E (placed_collared x) h))
        (by have := d.nonnegative; omega) (le_add_of_nonneg_left (levels P).1)
    by_cases f : Trivial (capClose E)
    · exact d.extend (k.trans (erase_right D (placed_collared y) f))
        (by have := g.nonnegative; omega) (le_add_of_nonneg_right (levels Q).1)
    exact .split (placed_collared x) (placed_collared y) k h f (positive left x h)
      (positive right y f) d g m.ge le_rfl
  | base u v r =>
    have t : n = 0 := w
    exact .leaf (base a b u v r) t.ge
  | triple u v r e g f =>
    obtain ⟨D,E,F,x,y,z,k⟩ := expose_sum a b
    obtain ⟨_,_,_,l,m,c,rfl⟩ := w
    exact .leaf ((triple x y z u v r e g f l m c).pre k) le_rfl
  | edge u v m _ =>
    obtain ⟨_,_,_,l,r,c,rfl⟩ := w
    exact .leaf (Redraw.edge a b u v m l r c) le_rfl

end Jones.Arborescent.Pillow.Geometry.Screen
