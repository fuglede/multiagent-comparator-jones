import ArborescentTopology.GridTransport

/-!
# Localizing a change of depth at an endpoint of an exchanged row or column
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

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

def Paired (i j k l : Index N) := i = k ∧ j = l ∨ i = l ∧ j = k

theorem Paired.members (h : Paired i j k l) : i = k ∨ i = l := h.imp And.left And.left

theorem Paired.flip (h : Paired i j k l) : Paired i j l k := Or.symm h

theorem Paired.ne (h : Paired i j k l) (q : i ≠ j) : k ≠ l := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact q
  exact Ne.symm q

def sense (P : Index N → Space) (k l : Index N) (horizontalOver : Bool) :=
  !(forward P (k,l) ^^ horizontalOver)

def alignColumns (P : Index N → Space) (i j : Index N) : Cell N → Bool := fun a =>
  if Paired i j (succ a.1) a.2 then sense P a.1 a.2 (decide ((P a.2).2 < (P (succ a.1)).2))
  else signs P a

def alignRows (P : Index N → Space) (i j : Index N) : Cell N → Bool := fun a =>
  if Paired i j a.1 (pred a.2) then sense P a.1 a.2 (decide ((P (pred a.2)).2 < (P a.1).2))
  else signs P a

theorem change_height {x y z : ℝ} (t : decide (z < y) ≠ decide (z < x)) :
    z ∈ uIcc x y := by
  by_cases a : z < y
  · have k : x ≤ z := le_of_not_gt fun h => t (by simp [a,h])
    exact mem_uIcc_of_le k a.le
  have k : z < x := by by_contra v;exact t (by simp [a,v])
  exact mem_uIcc_of_ge (le_of_not_gt a) k.le

theorem change_under {x y z : ℝ} (t : decide (x < z) ≠ decide (y < z)) :
    z ∈ uIcc x y := by
  by_cases a : x < z
  · have k : z ≤ y := le_of_not_gt fun h => t (by simp [a,h])
    exact mem_uIcc_of_le a.le k
  have k : y < z := by by_contra v;exact t (by simp [a,v])
  exact mem_uIcc_of_ge k.le (le_of_not_gt a)

theorem Around.shared (h : Around C ρ P) (k) {x : Space}
    (a : x ∈ uIcc (P k) (P (succ k))) :
    x ∈ Metric.ball (C k) ρ ∧ x ∈ Metric.ball (C (succ k)) ρ := by
  have u : P k ∈ Metric.ball (C (succ k)) ρ := by
    simpa only [show add (succ k) (-1) = k from pred_succ k] using
      h.2 (succ k) (-1) le_rfl (by decide)
  exact ⟨box_ball (h.2.center _) (h.2 _ 1 (by decide) le_rfl) a,
    box_ball u (h.2.center _) a⟩

theorem columns_local (p : Around C ρ P) (i j) : Altered P (alignColumns P i j) C ρ i := by
  intro k l t a
  unfold alignColumns at a
  split at a
  · rename_i h
    change Paired i j (succ k) l at h
    have d : (P l).2 ∈ uIcc (P k).2 (P (succ k)).2 := by
      apply change_height
      intro w
      exact a (by rw [t.sense p.1];unfold sense;rw [w])
    have u := p.shared k (x := (point P k l,(P l).2))
      ⟨⟨⟨t.1.inside.1,inf_le_left⟩,d.1⟩,⟨⟨t.1.inside.2,le_sup_left⟩,d.2⟩⟩
    refine ⟨_,?_,u.1,t.column p⟩
    rcases h.members with rfl|rfl
    · exact u.2
    exact t.column p
  exact False.elim (a rfl)

theorem rows_local (p : Around C ρ P) (i j) : Altered P (alignRows P i j) C ρ i := by
  intro k l t a
  unfold alignRows at a
  split at a
  · rename_i h
    change Paired i j k (pred l) at h
    have d : (P k).2 ∈ uIcc (P (pred l)).2 (P l).2 := by
      apply change_under
      intro w
      exact a (by rw [t.sense p.1];unfold sense;rw [w])
    have u := p.shared (pred l) (x := (point P k l,(P k).2)) (by
      rw [succ_pred]
      exact ⟨⟨⟨inf_le_right,t.2.inside.1⟩,d.1⟩,⟨⟨le_sup_right,t.2.inside.2⟩,d.2⟩⟩)
    rw [succ_pred] at u
    refine ⟨_,?_,t.row p,u.2⟩
    rcases h.members with rfl|rfl
    · exact t.row p
    exact u.1
  exact False.elim (a rfl)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
