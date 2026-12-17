import ArborescentTopology.VisitRanks

/-!
# Order-preserving changes of plane coordinates preserve the crossing data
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

structure Parallel (P Q : Index N → Space) : Prop where
  x : ∀ i j, (P i).1.1 < (P j).1.1 ↔ (Q i).1.1 < (Q j).1.1
  y : ∀ i j, (P i).1.2 < (P j).1.2 ↔ (Q i).1.2 < (Q j).1.2

theorem Parallel.symm (p : Parallel P Q) : Parallel Q P :=
  ⟨fun i j => (p.x i j).symm,fun i j => (p.y i j).symm⟩

theorem Parallel.hit (p : Parallel P Q) (i j) : Hit P i j ↔ Hit Q i j := by
  simp only [Hit,withinLeg,p.x,p.y]

theorem Parallel.direction (p : Parallel P Q) (y : Cell N) : forward P y = forward Q y := by
  simp only [forward,dx,dy,mul_pos_iff,sub_pos,sub_neg,p.x,p.y]

theorem Parallel.signs_eq (p : Parallel P Q)
    (k : ∀ i j, (P i).2 < (P j).2 ↔ (Q i).2 < (Q j).2) : signs P = signs Q := by
  funext y
  simp only [signs,dx,dy,mul_pos_iff,mul_neg_iff,sub_pos,sub_neg,p.x,p.y,k]

def Parallel.names (p : Parallel P Q) (S : Set Bool) : Cross P S ≃ Cross Q S :=
  Equiv.subtypeEquiv (Equiv.refl _) (by
    intro a
    change a.1.1 ∈ S ∧ a.2.1 ∈ S ∧ Hit P a.1 a.2 ↔ a.1.1 ∈ S ∧ a.2.1 ∈ S ∧ Hit Q a.1 a.2
    rw [p.hit])

theorem Parallel.arc (p : Parallel P Q) (a : Cross P S × Bool) :
    arcIndex (label (p.names S) a) = arcIndex a := rfl

theorem Parallel.component (p : Parallel P Q) (a : Cross P S × Bool) :
    (visit a).1 = (visit (label (p.names S) a)).1 := by
  rw [visit_piece,visit_piece]
  rfl

theorem early_lt_early {x y a b : ℝ} (p : withinLeg x y a) (q : withinLeg x y b) :
    early p < early q ↔ if x < y then a < b else b < a := by
  change legTime p/2 < legTime q/2 ↔ _
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),legTime_lt]

theorem late_lt_late {x y a b : ℝ} (p : withinLeg x y a) (q : withinLeg x y b) :
    late p < late q ↔ if x < y then a < b else b < a := by
  change (1+legTime p)/2 < (1+legTime q)/2 ↔ _
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2),add_lt_add_iff_left,legTime_lt]

theorem early_lt_late {x y a b r s : ℝ} (p : withinLeg x y a) (q : withinLeg r s b) :
    early p < late q := by
  change (early p:ℝ) < (late q:ℝ)
  linarith [(early_spec p).2.1,(late_spec q).1]

theorem Parallel.time_iff (p : Parallel P Q) (a b : Cross P S × Bool)
    (h : arcIndex a = arcIndex b) :
    moment a < moment b ↔
      moment (label (p.names S) a) < moment (label (p.names S) b) := by
  rcases a with ⟨⟨⟨i,j⟩,t⟩,_|_⟩ <;> rcases b with ⟨⟨⟨k,l⟩,u⟩,_|_⟩
  · change i = k at h
    subst k
    simp only [moment,label,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
      Bool.false_eq_true,ite_false,Parallel.names,Equiv.subtypeEquiv_apply,early_lt_early,p.x]
  · exact iff_of_true (early_lt_late _ _) (early_lt_late _ _)
  · exact iff_of_false (not_lt.mpr (early_lt_late _ _).le) (not_lt.mpr (early_lt_late _ _).le)
  change pred j = pred l at h
  have e : j = l := by simpa only [succ_pred] using congrArg succ h
  subst l
  simp only [moment,label,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    ite_true,Parallel.names,Equiv.subtypeEquiv_apply,late_lt_late,p.y]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
