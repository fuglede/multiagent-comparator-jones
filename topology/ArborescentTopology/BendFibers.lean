import ArborescentTopology.BendDraw

/-!
# Inserting the star preserves exactly the marked double points
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

variable {D : α × Bool → Plane} {T : α × Bool → ℝ} {B : α × Bool → ℝ → Plane}

theorem Insertion.locate (p : Insertion F G z x D d r T B) (a) :
    (G a = F a ∧ SumBall.norm ((G a).1 - x) ∉ Ioc 0 r) ∨
    ∃ k u, u ∈ Ioc 0 (T k) ∧ branch z k u = a ∧ (G a).1 = B k u := by
  rcases Bend.cover z d a with g|⟨k,u,y,rfl⟩
  · exact .inl ⟨p.fixed _ g,by rw [p.fixed _ g];exact fun t => (p.clear _ g).not_ge t.2⟩
  have l := p.arms k u y
  rcases y.1.eq_or_lt with rfl|a
  · refine .inl ⟨p.zero _,?_⟩
    rw [p.zero,branch,point_zero,p.center,sub_self,radius_zero]
    exact fun h => lt_irrefl _ h.1
  rcases le_or_gt u (T k) with h|h
  · exact .inr ⟨k,u,⟨a,h⟩,rfl,by rw [l,filled,ite_eq_left h]⟩
  have b : G (branch z k u) = F (branch z k u) :=
    Prod.ext (l.trans (p.star.unchanged h.le)) (p.same _)
  exact .inl ⟨b,by rw [b];exact fun w => (p.star.outer k u ⟨h,y.2⟩).not_ge w.2⟩

theorem Insertion.exterior (p : Insertion F G z x D d r T B)
    (h : SumBall.norm ((G a).1 - x) ∉ Ioc 0 r) : G a = F a := by
  rcases p.locate a with l|⟨k,u,y,_,e⟩
  · exact l.1
  rw [e] at h
  exact (h (p.star.inner _ _ y)).elim

theorem Insertion.fiber (p : Insertion F G z x D d r T B) (a b)
    (e : (G a).1 = (G b).1) : a = b ∨ (F a).1 = (F b).1 := by
  rcases p.locate a with ⟨h,l⟩|⟨k,u,y,t,r⟩
  · rw [e] at l
    exact .inr (by rw [← h,← p.exterior l,e])
  rcases p.locate b with ⟨_,l⟩|⟨j,v,w,g,f⟩
  · rw [← e,r] at l
    exact (l (p.star.inner _ _ y)).elim
  rw [r,f] at e
  obtain ⟨rfl,rfl⟩ := p.star.separate _ _ _ _ y w e
  exact .inl (t.symm.trans g)

theorem Insertion.marked (p : Insertion F G z x D d r T B) (w : Windows z m d)
    (q : Marked F m s) : Marked G m s := by
  refine ⟨p.cont,q.distinct,fun a b e => ?_,fun i => ?_,fun i => ?_⟩
  · exact (p.fiber a b e).elim Or.inl (q.fibers a b)
  · rw [p.mark w,p.mark w,q.crosses]
  rw [p.mark w,p.mark w]
  exact q.depth i

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
