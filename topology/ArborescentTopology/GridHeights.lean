import ArborescentTopology.GridRowChain

/-!
# The adjusted height convention satisfies all the row hypotheses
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

def choices (P : Index N → Space) (i j : Index N) : Cell N → Bool := fun a =>
  if Paired i j (succ a.1) a.2 then decide ((P a.2).2 < (P (succ a.1)).2)
  else decide ((P a.2).2 < (P a.1).2)

def signed (P : Index N → Space) (o : Cell N → Bool) : Cell N → Bool :=
  fun a => sense P a.1 a.2 (o a)

theorem choices_eq (h : Along P Q i .x) (k l) : choices P k l = choices Q k l := by
  have t : ∀ a, (P a).2 = (Q a).2 := h.order_other (r:=.z) (by decide)
  funext a
  simp only [choices,t]

theorem choices_swap (P : Index N → Space) (i j) : choices P i j = choices P j i := by
  have t (k l : Index N) : Paired i j k l ↔ Paired j i k l := by unfold Paired;tauto
  funext a
  simp only [choices,t]

theorem choices_first (P : Index N → Space) (m : i ≠ j) (a : here k i) :
    choices P i j (k,j) = decide ((P j).2 < (P i).2) := by
  rcases a with rfl|rfl
  · by_cases t : k = succ k
    · simp [choices,Paired,← t]
    simp [choices,Paired,m,t]
  simp [choices,Paired]

theorem choices_free (P : Index N → Space) (a : ¬here k i) (b : ¬here k j) (l) :
    choices P i j (k,l) = decide ((P l).2 < (P k).2) := by
  simp [choices,Paired,Ne.symm (not_or.mp a).2,Ne.symm (not_or.mp b).2]

theorem choices_heights (p : Generic P) (m : i ≠ j) :
    Heights i j (choices P i j) (decide ((P j).2 < (P i).2)) := by
  constructor
  · exact fun _ a _ => choices_first P m a
  · intro k _ b
    rw [choices_swap,choices_first P m.symm b]
    rcases (p m).2.2.lt_or_gt with t|t <;> simp [t,t.not_gt]
  intro k a b
  rw [choices_free P a b,choices_free P a b]
  exact ordered_heights

theorem signed_choices (p : Generic P) (i j) (u : Hit P k l) :
    signed P (choices P i j) (k,l) = alignColumns P i j (k,l) := by
  unfold signed choices alignColumns
  split
  · rfl
  exact (u.sense p).symm

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
