import ArborescentTopology.GridBorder

/-!
# Separation of internal row names from the rest of the board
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

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

variable {A B R : List (Index N)}

theorem inside_inj (h : i ≠ j) (k) : Function.Injective (insideNames i j k) := by
  intro a b w
  fin_cases a <;> fin_cases b <;> simp [insideNames,hor,ver,h,h.symm] at w ⊢

theorem left_out (h : i ≠ j) (k l) : Outside (insideNames i j k) (hor l i false) := by
  intro t
  fin_cases t <;> simp [insideNames,hor,ver,h.symm]

theorem right_out (h : i ≠ j) (k l) : Outside (insideNames i j k) (hor l j true) := by
  intro t
  fin_cases t <;> simp [insideNames,hor,ver,h]

theorem col_out (a : l ≠ i) (b : l ≠ j) (k) (u : Socket N) (e : u.1.2 = l) :
    Outside (insideNames i j k) u := by
  intro t w
  have q := (congrArg (fun y : Socket N => y.1.2) w).trans e
  fin_cases t <;> simp [insideNames,hor,ver,a.symm,b.symm] at q

theorem row_out (a : k ≠ l) (i j : Index N) (s) :
    Outside (insideNames i j k) (insideNames i j l s) := by
  have f (k : Index N) (t) : (insideNames i j k t).1.1 = k := by
    fin_cases t <;> rfl
  intro t w
  exact a ((f k t).symm.trans ((congrArg (fun y : Socket N => y.1.1) w).trans (f l s)))

theorem fringe_out {u : Socket N} (a : u.1.2 ≠ i) (b : u.1.2 ≠ j)
    (g : Sorted P .x (A ++ i :: j :: B)) (h : i ≠ j) (S o R k) :
    Uses (Outside (insideNames i j k)) (fringe P S o u A B R i j) := by
  have t := col_out a b k u rfl
  have f (l) (m : l ∈ A ++ B) (y : Socket N) (e : y.1.2 = l) :=
    col_out (g.omit_pair m).1 (g.omit_pair m).2 k y e
  apply Uses.append
  · apply uses_flatMap
    intro x _
    unfold restLine
    refine Uses.append (Uses.append ?_ ?_) ?_
    · exact thread_uses t (left_out h k x) fun _ w _ => f _ (List.mem_append_left _ w) _ rfl
    · exact thread_uses (right_out h k x) t fun _ w _ => f _ (List.mem_append_right _ w) _ rfl
    apply uses_flatMap
    intro l w
    exact Uses.tile (f _ w _ rfl) (f _ w _ rfl) (f _ w _ rfl) (f _ w _ rfl) _
  exact uses_flatMap fun l w => thread_uses t t fun _ _ _ => f _ w _ rfl

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
