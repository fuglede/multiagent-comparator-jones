import ArborescentTopology.GridCut

/-!
# The order before and after two adjacent columns exchange places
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

structure Columns (P Q : Index N → Space) (i j : Index N) : Prop where
  left : Generic P
  right : Generic Q
  y : ∀ k, (P k).1.2 = (Q k).1.2
  lt : (P i).1.1 < (P j).1.1
  gt : (Q j).1.1 < (Q i).1.1
  fixed : ∀ k l, ¬Paired i j k l → ((P k).1.1 < (P l).1.1 ↔ (Q k).1.1 < (Q l).1.1)

theorem Columns.symm (h : Columns P Q i j) : Columns Q P j i :=
  ⟨h.right,h.left,fun _ => (h.y _).symm,h.gt,h.lt,fun k l w =>
    (h.fixed _ _ fun a => w (by unfold Paired at *;tauto)).symm⟩

theorem Columns.ne (h : Columns P Q i j) : i ≠ j := fun e => h.lt.ne (by rw [e])

theorem Along.columns (h : Along P Q i .x) (p : Generic P) (q : Generic Q)
    (a : Passed P Q i .x = {j}) : Columns P Q i j ∨ Columns P Q j i := by
  have v (k l) (e : ¬ Paired i j k l) :
      (P k).1.1 < (P l).1.1 ↔ (Q k).1.1 < (Q l).1.1 := by
    by_cases b : k = i
    · subst k
      exact h.order_same p q (fun t => t.1 rfl)
        (fun t => e (.inl ⟨rfl,(mem_singleton_iff.mp (a ▸ t)).symm⟩))
    by_cases c : l = i
    · subst l
      exact h.order_same p q (fun t => e (.inr ⟨rfl,(mem_singleton_iff.mp (a ▸ t)).symm⟩))
        (fun t => t.1 rfl)
    rw [h.1 _ b,h.1 _ c]
  have t : j ∈ Passed P Q i .x := by rw [a];exact mem_singleton _
  have g : ∀ k, (P k).1.2 = (Q k).1.2 := h.order_other (r:=.y) (by decide)
  have f := t.2
  simp only [Axis.get] at f
  rcases f with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨p,q,g,l,by rw [← h.1 j t.1];exact r,v⟩
  exact .inr ⟨p,q,g,r,by rw [← h.1 j t.1];exact l,
    fun k l w => v _ _ fun e => w (by unfold Paired at *;tauto)⟩

theorem Columns.far (h : Columns P Q i j) (a : k ≠ i) (b : k ≠ j) :
    (P k).1.1 < (P i).1.1 ∨ (P j).1.1 < (P k).1.1 := by
  rcases (h.left a).1.lt_or_gt with t|t
  · exact .inl t
  rcases (h.left b).1.lt_or_gt with r|r
  · have u := (h.fixed _ _ (by simp [Paired,a.symm,b.symm])).mp t
    have v := (h.fixed _ _ (by simp [Paired,a.symm,b.symm])).mp r
    exact False.elim (h.gt.not_ge (u.trans v).le)
  exact .inr r

theorem Columns.revV (h : Columns P Q i j) (l) : Sampling.revV P l = Sampling.revV Q l := by
  simp only [Sampling.revV,h.y]

theorem Columns.live (h : Columns P Q i j) (S k l) :
    Sampling.live P S k l = Sampling.live Q S k l := by
  simp only [Sampling.live,spanY,h.y]

theorem Columns.revH (h : Columns P Q i j) (a : ¬here k i ∨ ¬here k j) :
    Sampling.revH P k = Sampling.revH Q k := by
  have w : ¬Paired i j (succ k) k := by
    rcases a with t|t <;> rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [here] at t
  simp only [Sampling.revH,h.fixed _ _ w]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
