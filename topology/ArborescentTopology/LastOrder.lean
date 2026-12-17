import ArborescentTopology.LastVisit

/-!
# Cuts immediately before and after a marked point
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model

variable {α β ι : Type} {S : Set Bool} {b : Bool} {g : α → Source} {π τ : Equiv.Perm α}

variable {y : α × Bool → Source} {w : α × Bool → ℝ} {a : α × Bool}
    {f t : α × Bool → Prop} {e d : Edges S y}

theorem LastAt.after (r : Ranks y w) (c : (y a).1 = b)
    (u : ∀ x, (y x).1 = b → (f x ↔ w x ≤ w a)) :
    LastAt y w b f (Sum.inl a : Edges S y) := by
  refine ⟨c,fun x h => ?_⟩
  simp only [score,u a c,u x h,le_refl,ite_true]
  split
  · exact add_le_add_left ‹_› _
  linarith [(r a).1.1,(r x).1.2]

theorem before_score {x y z : ℝ} (a : x ∈ Ico 0 2) (c : z ∈ Ico 0 2)
    (u : InFront x y z) :
    (if z < y then z+2 else z) ≤ (if x < y then x+2 else x) := by
  unfold InFront at u
  split at u
  · split_ifs with h
    · exact add_le_add_left (le_of_not_gt (fun e => u e h)) _
    · linarith [a.1,c.2]
  have t := u.1
  simp [u.2,show ¬x < y from by assumption,le_of_not_gt t]

variable [Finite α]

theorem LastAt.before (p : Function.Injective y) (r : Ranks y w) (c : (y a).1 = b)
    (u : ∀ x, (y x).1 = b → (f x ↔ w x < w a)) :
    LastAt y w b f (Sum.inl ((order y).symm a) : Edges S y) := by
  have t := order_spec p ((order y).symm a)
  rw [Equiv.apply_symm_apply] at t
  have j := t.1.symm.trans c
  refine ⟨j,fun x h => ?_⟩
  have m := t.2 x (h.trans j.symm)
  rw [← (r _).2,← (r a).2,← (r x).2,inFront (r _).1 (r a).1 (r x).1] at m
  simp only [score,u x h,u _ j]
  exact before_score (r _).1 (r x).1 m

theorem last_congr (p : Function.Injective y) (r : Ranks y w) (h : b ∈ S)
    (m : ∀ x, (y x).1 = b → (f x ↔ t x)) :
    lastEdge y w h f = lastEdge y w h t :=
  LastAt.unique p r ((last_spec y w h f).congr m) (last_spec ..)

theorem last_wrap (p : Function.Injective y) (r : Ranks y w) (h : b ∈ S) :
    lastEdge y w h (fun _ => True) = lastEdge y w h (fun _ => False) :=
  LastAt.unique p r (last_spec y w h _).wrap (last_spec ..)

theorem last_free (p : Function.Injective y) (r : Ranks y w) (u : Free S y) (f) :
    lastEdge y w u.prop.1 f = Sum.inr u :=
  LastAt.unique p r (last_spec ..) rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
