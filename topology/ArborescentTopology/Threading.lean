import ArborescentTopology.Weighted

/-!
# Moving an attachment down a Conway expression to a horizontal leaf
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Raw (Expr)
open Redraw

variable {T A B C D J : Set Ball} {n m : ℤ} {q r : ℕ} {x y : Expr}

theorem forward_action (g : M) (k : V) (d : g.det = 1) (A : Set Ball) :
    action g k (action (undoMark ⟨g,k⟩).linearPart (undoMark ⟨g,k⟩).offset A) = A := by
  let f := undoMark ⟨g,k⟩
  have inv : onSphere (R := ℝ) ⟨g,k⟩ ∘ onSphere f = id := by
    obtain ⟨H,_,e⟩ := marking_path ⟨g,k⟩ d
    funext p
    obtain ⟨z,rfl⟩ := (H.atTime 1).surjective p
    rw [e]
    have a : onSphere f (onSphere ⟨g,k⟩ z) = z := congrFun (undone (g := ⟨g,k⟩) d) z
    exact congrArg (onSphere ⟨g,k⟩) a
  rw [action, action, applyMap_comp]
  change applyMap (onSphere ⟨g,k⟩ ∘ onSphere f) A = _
  rw [inv, applyMap_id]

theorem pull_attachment (a : Collared A) (h : OneStrand J) (i : Bool)
    (g : M) (d : g.det = 1) (k : V) :
    ∃ j l, Relative (attach i (action g k A) J)
      (action g k (attach j A (action M.one l J))) := by
  let f := undoMark ⟨g,k⟩
  obtain ⟨j,l,e⟩ := move_attachment (a.marking g k d) h i f.linearPart
    (undo_det (g := ⟨g,k⟩) d) f.offset
  have r : action f.linearPart f.offset (action g k A) = A := back_action g k d A
  rw [r] at e
  have t := action_relative e g k d
  have w (X) : action g k (action f.linearPart f.offset X) = X := forward_action g k d X
  rw [w] at t
  exact ⟨_,_,t⟩

theorem thread (a : Weighted T x A n q) (j : OneStrand J) (w : Budget T J m r)
    (i : Bool) : ∃ D, Weighted T x D (n+m) (q+r) ∧ Relative (attach i A J) D := by
  induction x generalizing A J i n q with
  | flat => exact ⟨_, Load.tie a j w i, .refl _⟩
  | turn _ ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨u,l,h⟩ := pull_attachment b.collar j i M.turn (by decide) k
    obtain ⟨D,d,t⟩ := ih b (j.shift l) (w.shift l) u
    exact ⟨_, ⟨k,D,d,rfl⟩, h.trans (action_relative t _ _ (by decide))⟩
  | down _ ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨u,l,h⟩ := pull_attachment b.collar j i (M.twist 1) (by decide) k
    obtain ⟨D,d,t⟩ := ih b (j.shift l) (w.shift l) u
    exact ⟨_, ⟨k,D,d,rfl⟩, h.trans (action_relative t _ _ (by decide))⟩
  | back _ ih =>
    obtain ⟨k,B,b,rfl⟩ := a
    obtain ⟨u,l,h⟩ := pull_attachment b.collar j i (M.twist (-1)) (by decide) k
    obtain ⟨D,d,t⟩ := ih b (j.shift l) (w.shift l) u
    exact ⟨_, ⟨k,D,d,rfl⟩, h.trans (action_relative t _ _ (by decide))⟩
  | sum _ _ ih jh =>
    obtain ⟨k,B,C,o,p,v,s,b,c,rfl,rfl,rfl⟩ := a
    obtain ⟨u,l,h⟩ := pull_attachment (b.collar.sum c.collar) j i M.one (by decide) k
    cases u
    · obtain ⟨D,d,t⟩ := ih b (j.shift l) (w.shift l) false
      have z := (Three.join_associate _ _ _).symm.trans (join_relative t (.refl C))
      rw [show o+p+m=o+m+p by omega, show v+s+r=v+r+s by omega]
      exact ⟨_,(d.sum c).shift k,h.trans (action_relative z _ _ (by decide))⟩
    obtain ⟨D,d,t⟩ := jh c (j.shift l) (w.shift l) true
    have z := (Three.join_associate _ _ _).trans (join_relative (.refl B) t)
    rw [add_assoc,add_assoc]
    exact ⟨_,(b.sum d).shift k,h.trans (action_relative z _ _ (by decide))⟩

end Jones.Arborescent.Pillow.Geometry.Insertion
