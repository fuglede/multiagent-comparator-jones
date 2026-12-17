import ArborescentTopology.GridColumns

/-!
# Horizontal intersections at the two neighboring abscissae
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

theorem Columns.less (h : Columns P Q i j) (a : k ≠ i) (b : k ≠ j) :
    ((P k).1.1 < (P i).1.1 ↔ (P k).1.1 < (P j).1.1) ∧
    ((P i).1.1 < (P k).1.1 ↔ (P j).1.1 < (P k).1.1) := by
  rcases h.far a b with t|t
  · exact ⟨iff_of_true t (t.trans h.lt),iff_of_false t.not_gt (t.trans h.lt).not_gt⟩
  exact ⟨iff_of_false (h.lt.trans t).not_gt t.not_gt,iff_of_true (h.lt.trans t) t⟩

theorem Columns.across (h : Columns P Q i j) (a : ¬here k i) (b : ¬here k j) :
    spanX P k i = spanX P k j := by
  obtain ⟨r,s⟩ := h.less (not_or.mp a).1 (not_or.mp b).1
  obtain ⟨t,u⟩ := h.less (not_or.mp a).2 (not_or.mp b).2
  rw [Bool.eq_iff_iff]
  simp only [spanX,decide_eq_true_eq]
  simp only [withinLeg,r,s,t,u]

theorem Columns.off (h : Columns P Q i j) (a : ¬here k i ∧ ¬here k j ∨ l ≠ i ∧ l ≠ j) :
    spanX P k l = spanX Q k l := by
  have t : ¬Paired i j k l ∧ ¬Paired i j (succ k) l := by
    rcases a with ⟨a,b⟩|⟨a,b⟩
    · simp [Paired,Ne.symm (not_or.mp a).1,Ne.symm (not_or.mp a).2,Ne.symm (not_or.mp b).1,Ne.symm (not_or.mp b).2]
    simp [Paired,a.symm,b.symm]
  rw [Bool.eq_iff_iff]
  simp only [spanX,decide_eq_true_eq]
  simp only [withinLeg,h.fixed _ _ t.1,h.fixed _ _ t.2,h.fixed l k (mt Paired.flip t.1),
    h.fixed l (succ k) (mt Paired.flip t.2)]

theorem Columns.starts (h : Columns P Q i j) (v : 1 < N) (a : here k i) (b : ¬here k j) :
    spanX P k j = rightTurn P k i := by
  rw [Bool.eq_iff_iff]
  rcases a with rfl|rfl
  · have t := (h.less (succ_ne v k) (not_or.mp b).2).2
    simp [spanX,rightTurn,Sampling.revH,withinLeg,h.lt,h.lt.not_gt,← t,(h.left (succ_ne v k)).1.symm.le_iff_lt]
  have t := (h.less (succ_ne v k).symm (not_or.mp b).1).2
  simp [spanX,rightTurn,Sampling.revH,withinLeg,h.lt,h.lt.not_gt,← t,(succ_ne v k).symm]

theorem Columns.ends (h : Columns P Q i j) (v : 1 < N) (a : ¬here k i) (b : here k j) :
    spanX P k i = !(rightTurn P k j) := by
  rw [Bool.eq_iff_iff]
  rcases b with rfl|rfl
  · have t := (h.less (not_or.mp a).2 (succ_ne v k)).1
    simp [spanX,rightTurn,Sampling.revH,withinLeg,h.lt,h.lt.not_gt,t]
  have t := (h.less (not_or.mp a).1 (succ_ne v k).symm).1
  simp [spanX,rightTurn,Sampling.revH,withinLeg,h.lt,h.lt.not_gt,t,(succ_ne v k).symm,
    (h.left (succ_ne v k)).1.symm.le_iff_lt]

theorem Columns.turn (h : Columns P Q i j) (a : ¬here k i ∨ ¬here k j) (l) :
    rightTurn P k l = rightTurn Q k l := by simp only [rightTurn,h.revH a]

theorem Columns.top (h : Columns P Q i j) (k l) : topTurn P k l = topTurn Q k l := by
  simp only [topTurn,h.revV]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
