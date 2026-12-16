import ArborescentTopology.Attachment

/-!
# Conway placements carrying attached strands at their horizontal leaves
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Raw (Expr)
open Redraw

def Weighted (T : Set Ball) : Expr → Set Ball → ℤ → ℕ → Prop
  | .flat, A, n, q => Load T flat A n q
  | .turn x, A, n, q => ∃ k B, Weighted T x B n q ∧ A = action M.turn k B
  | .down x, A, n, q => ∃ k B, Weighted T x B n q ∧ A = action (M.twist 1) k B
  | .back x, A, n, q => ∃ k B, Weighted T x B n q ∧ A = action (M.twist (-1)) k B
  | .sum x y, A, n, q =>
    ∃ k B C l m r s, Weighted T x B l r ∧ Weighted T y C m s ∧
      A = action M.one k (join B C) ∧ n = l+m ∧ q = r+s

variable {T A B C D J : Set Ball} {n m : ℤ} {q r : ℕ} {x y : Expr}

theorem Load.relabel (h : Load T A B n q) (e : q = 0) (U) : Load U A B n q := by
  induction h with
  | start h => exact .start h
  | move _ b k ih => exact .move (ih e) b k
  | @tie _ _ _ _ p t _ j w i ih =>
    have v := Budget.plain (T := U) w.collar (w.ordinary (by omega))
    have z := Load.tie (ih (by omega)) j v i
    rwa [show t = 0 by omega]

namespace Weighted

theorem plain (T) (a : Placed join x A) : Weighted T x A 0 0 := by
  induction x generalizing A with
  | flat =>
    rw [Placed] at a
    subst A
    exact Load.start collared_flat
  | turn _ i | down _ i | back _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact ⟨k,B,i b,rfl⟩
  | sum _ _ i j =>
    obtain ⟨k,B,C,b,c,rfl⟩ := a
    exact ⟨k,B,C,0,0,0,0,i b,j c,rfl,rfl,rfl⟩

theorem collar (a : Weighted T x A n q) : Collared A := by
  induction x generalizing A n q with
  | flat => exact (Load.collar a).2
  | turn _ i | down _ i | back _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact (i b).marking _ _ (by decide)
  | sum _ _ i j =>
    obtain ⟨k,B,C,_,_,_,_,b,c,rfl,_,_⟩ := a
    exact ((i b).sum (j c)).marking _ _ (by decide)

theorem relabel (a : Weighted T x A n 0) (U) : Weighted U x A n 0 := by
  induction x generalizing A n with
  | flat => exact Load.relabel a rfl U
  | turn _ i | down _ i | back _ i =>
    obtain ⟨k,B,b,rfl⟩ := a
    exact ⟨k,B,i b,rfl⟩
  | sum _ _ i j =>
    obtain ⟨k,B,C,l,m,r,s,b,c,rfl,rfl,t⟩ := a
    obtain ⟨rfl,rfl⟩ : r = 0 ∧ s = 0 := by omega
    exact ⟨k,B,C,l,m,0,0,i b,j c,rfl,rfl,rfl⟩

theorem shift (a : Weighted T x A n q) (k) : Weighted T x (action M.one k A) n q := by
  have e (g : M) : M.one.mul g = g := by simp [M.mul,M.one]
  cases x with
  | flat => exact Load.shift a k
  | turn _ | down _ | back _ =>
    obtain ⟨l,B,b,rfl⟩ := a
    rw [action_comp,e]
    exact ⟨_,B,b,rfl⟩
  | sum _ _ =>
    obtain ⟨l,B,C,u,v,r,s,b,c,rfl,h,t⟩ := a
    rw [action_comp,e]
    exact ⟨_,B,C,u,v,r,s,b,c,rfl,h,t⟩

theorem sum (a : Weighted T x A n q) (b : Weighted T y B m r) :
    Weighted T (.sum x y) (join A B) (n+m) (q+r) :=
  ⟨⟨0,0⟩,A,B,_,_,_,_,a,b,(action_id _).symm,rfl,rfl⟩

theorem rational (a : Weighted T x A n q) (h : x.box) : Load T (slope x.vec) A n q := by
  induction x generalizing A with
  | flat => exact a
  | sum => exact False.elim h
  | turn _ j | down _ j | back _ j =>
    obtain ⟨k,B,b,rfl⟩ := a
    first
    | have u := (j b h).action M.turn k (by decide)
      rw [action_slope M.turn _ _ (by decide)] at u
      exact u
    | have u := (j b h).action (M.twist 1) k (by decide)
      rw [action_slope (M.twist 1) _ _ (by decide)] at u
      simpa only [Expr.vec,M.act,M.twist,V.shift,Int.one_mul,Int.zero_mul,Int.zero_add,
        Int.add_zero,Int.add_comm] using u
    | have u := (j b h).action (M.twist (-1)) k (by decide)
      rw [action_slope (M.twist (-1)) _ _ (by decide)] at u
      simpa [Expr.vec,M.act,M.twist,V.shift,Int.add_comm] using u

theorem infinity (h : Load T vertical A n q) : Weighted T Raw.infBox A n q := by
  have u := h.action M.turn ⟨0,0⟩ (by decide)
  have f : action M.turn ⟨0,0⟩ vertical = flat := action_slope _ _ ⟨0,1⟩ (by decide)
  rw [f] at u
  refine ⟨⟨0,0⟩,_,⟨⟨0,0⟩,_,⟨⟨0,0⟩,_,u,rfl⟩,rfl⟩,?_⟩
  rw [← compose_zero, ← compose_zero, ← compose_zero, show
    ((M.turn.mul M.turn).mul M.turn).mul M.turn = M.one by decide, action_id]

end Weighted

end Jones.Arborescent.Pillow.Geometry.Insertion
