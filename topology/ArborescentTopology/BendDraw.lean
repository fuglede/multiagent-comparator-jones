import ArborescentTopology.BendReplace

/-!
# Insertion a planar star with unchanged heights and fixed visit points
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

structure Insertion (F G : Angle → Space) (z : α → Angle) (x : Plane)
    (D : α × Bool → Plane) (d r : ℝ) (T : α × Bool → ℝ)
    (B : α × Bool → ℝ → Plane) : Prop where
  cont : Continuous G
  star : Star x (ExitOrder.along F z) D d r T B
  center : ∀ i, (F (z i)).1 = x
  clear : ∀ a ∈ outside z d, r < SumBall.norm ((F a).1 - x)
  fixed : ∀ a ∈ outside z d, G a = F a
  same : ∀ a, (G a).2 = (F a).2
  arms : ∀ k u, u ∈ Icc 0 d → (G (branch z k u)).1 = filled (ExitOrder.along F z) T B k u

theorem draw [Finite α] (w : Windows z m d) (c : Continuous F)
    (t : Star x (ExitOrder.along F z) D d r T B) (e : ∀ i, (F (z i)).1 = x)
    (v : ∀ a ∈ outside z d, r < SumBall.norm ((F a).1 - x)) :
    ∃ G, Insertion F G z x D d r T B := by
  obtain ⟨g,b,y,h⟩ := w.glue (B:=filled (ExitOrder.along F z) T B) c.fst
    (fun k => t.filled_cont (along_cont c z k))
    (fun i a b => by simp only [filled,ite_eq_left (t.short _).1.le,t.center])
    (fun k => t.unchanged (t.short k).2.le)
  exact ⟨fun a => (g a,(F a).2),b.prodMk c.snd,t,e,v,fun _ l => Prod.ext (y l) rfl,
    fun _ => rfl,h⟩

theorem Insertion.zero (p : Insertion F G z x D d r T B) (k) : G (branch z k 0) = F (branch z k 0) := by
  have v := p.star.short k
  refine Prod.ext ((p.arms k 0 ⟨le_rfl,(v.1.trans v.2).le⟩).trans ?_) (p.same _)
  rw [filled,ite_eq_left v.1.le,p.star.center,branch,point_zero,p.center]

theorem Insertion.mark (p : Insertion F G z x D d r T B) (w : Windows z m d) (k) :
    G (m k) = F (m k) := by
  rcases Bend.cover z d (m k) with l|⟨j,u,y,h⟩
  · exact p.fixed _ l
  rw [← h,w.only_center y h,p.zero]

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
