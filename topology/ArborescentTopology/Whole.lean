import ArborescentTopology.JoinClosures

/-!
# A single closed diagram realizing the full crossing budget of any reduction trace
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree Three Redraw

variable {T A B : Set Ball} {x y : Expr} {n : ℤ} {s t : V} {ρ : Marks}
variable {d : Presentation} {p : Picture d}

theorem shorten (h : Trace ρ x y p) (w : p.Words s t n) : Shorten x y n := by
  induction h generalizing n with
  | root r _ ih =>
    intro T A B m l q z a b
    obtain ⟨D,E,i,j,u,v,g,k,e,f,p⟩ := root r a b
    have d := (ih w g k).pre e
    rw [add_assoc, f, ← add_assoc, p] at d
    exact d
  | wind u v f _ ih =>
    intro T A B m l q z a b
    obtain ⟨D,E,F,i,j,r,s,g,k,c,e,rfl,rfl⟩ := expose a b
    obtain ⟨G,H,_,_,_,_,d,t,p,o,y⟩ := peel g k (c.rational u)
    have h := (rewind d t u v f (ih w)).pre (e.trans p)
    rw [add_assoc, o, ← add_assoc n, y] at h
    exact h
  | @split _ _ _ z _ _ _ _ u v _ _ ih jh =>
    intro T A B m l q z' a b
    obtain ⟨D,E,F,i,j,r,s,g,k,c,e,rfl,rfl⟩ := expose a b
    obtain ⟨G,H,_,_,_,_,d,t,p,o,y⟩ := peel g k (c.rational u)
    rw [vertical_leaf ((Placed.rational_iff (join := join) u).mpr rfl) u v] at p
    obtain ⟨x,y',f,h,rfl⟩ := w
    have b := (both_sides d t (ih f) (jh h)).pre (e.trans p)
    rw [o, y, ← add_assoc (x+y')] at b
    exact b
  | base u v r =>
    intro T A B m l q z a b
    rw [show n = 0 from w, zero_add]
    exact base a b u v r
  | triple u v r e g f =>
    intro T A B m l q z a b
    obtain ⟨D,E,F,_,_,_,_,x,y,z,k,rfl,rfl⟩ := expose a b
    obtain ⟨_,_,_,l,m,c,rfl⟩ := w
    exact (triple x y z u v r e g f l m c).pre k
  | edge u v m _ =>
    intro T A B m' l q z a b
    obtain ⟨_,_,_,l,r,c,rfl⟩ := w
    exact edge a b u v m l r c

theorem single_diagram (h : Trace ρ x y p) (w : p.Words s t n)
    (a : Placed join x A) (b : Placed join y B) : ClosedDraw (numerator A B) n := by
  have r := (shorten h w (Weighted.plain ∅ a) (Weighted.plain ∅ b)).1 rfl
  simpa only [add_zero] using r

theorem realized_projection (h : Trace ρ x y p) (w : p.Words s t n)
    (a : Placed join x A) (b : Placed join y B) {K : Set RoundThree}
    (e : Ambient K (Three.round '' numerator A B)) :
    ∃ c : ℕ, (c:ℤ) = n ∧ HasProjection K c ∧ (crossings K:ℤ) ≤ n :=
  closed_bound (single_diagram h w a b) e

end Jones.Arborescent.Pillow.Geometry.Insertion
