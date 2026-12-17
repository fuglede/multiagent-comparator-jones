import ArborescentTopology.GridDecompose

/-!
# A shared interior point for every switch during a pure depth change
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

def Contact (C : Index N → Space) (ρ : ℝ) (i k l : Index N) :=
  ∃ x ∈ Metric.ball (C i) ρ, x ∈ Metric.ball (C k) ρ ∧ x ∈ Metric.ball (C l) ρ

theorem Hit.row (t : Hit P k l) (p : Around C ρ P) :
    (point P k l,(P k).2) ∈ Metric.ball (C k) ρ := by
  apply box_ball (p.2.center k) (p.2 k 1 (by decide) le_rfl)
  exact ⟨⟨⟨t.1.inside.1,inf_le_left⟩,inf_le_left⟩,
    ⟨⟨t.1.inside.2,le_sup_left⟩,le_sup_left⟩⟩

theorem Hit.column (t : Hit P k l) (p : Around C ρ P) :
    (point P k l,(P l).2) ∈ Metric.ball (C l) ρ := by
  apply box_ball (p.2 l (-1) le_rfl (by decide)) (p.2.center l)
  exact ⟨⟨⟨inf_le_right,t.2.inside.1⟩,inf_le_right⟩,
    ⟨⟨le_sup_right,t.2.inside.2⟩,le_sup_right⟩⟩

theorem Along.depth (h : Along P Q i .z) (j) : (P j).1 = (Q j).1 :=
  Prod.ext (h.order_other (r:=.x) (by decide) j) (h.order_other (r:=.y) (by decide) j)

theorem Along.parallel (h : Along P Q i .z) : Parallel P Q :=
  ⟨fun _ _ => by rw [h.depth,h.depth],fun _ _ => by rw [h.depth,h.depth]⟩

theorem Along.point (h : Along P Q i .z) (k l) :
    Sampling.point P k l = Sampling.point Q k l := by
  rw [Sampling.point,Sampling.point,h.depth,h.depth]

theorem Along.changed (h : Along P Q i .z) (p : Generic P) (q : Generic Q) (t : Hit P k l)
    (u : signs P (k,l) ≠ signs Q (k,l)) :
    (i = k ∧ l ∈ Passed P Q i .z) ∨ (i = l ∧ k ∈ Passed P Q i .z) := by
  rw [t.sense p,((h.parallel.hit _ _).mp t).sense q,h.parallel.direction] at u
  have v : ¬((P l).2 < (P k).2 ↔ (Q l).2 < (Q k).2) := fun e => u (by simp only [e])
  by_cases a : k = i
  · subst k
    exact .inl ⟨rfl,by by_contra x;exact v (h.order_same p q x (show i ∉ Passed P Q i .z from fun g => g.1 rfl))⟩
  by_cases b : l = i
  · subst l
    exact .inr ⟨rfl,by by_contra x;exact v (h.order_same p q (show i ∉ Passed P Q i .z from fun g => g.1 rfl) x)⟩
  exact False.elim (v (by rw [h.1 _ a,h.1 _ b]))

theorem Along.contact (h : Along P Q i .z) (p : Around C ρ P) (q : Around C ρ Q) (t : Hit P k l)
    (u : signs P (k,l) ≠ signs Q (k,l)) : Contact C ρ i k l := by
  have o := (h.parallel.hit _ _).mp t
  rcases h.changed p.1 q.1 t u with ⟨rfl,w⟩|⟨rfl,w⟩
  · have g := o.row q
    rw [← h.point] at g
    have d : (Sampling.point P i l,(P l).2) ∈ Metric.ball (C i) ρ :=
      box_ball (t.row p) g ⟨⟨inf_le_left,w.2.inside.1⟩,⟨le_sup_left,w.2.inside.2⟩⟩
    exact ⟨_,d,d,t.column p⟩
  have g := o.column q
  rw [← h.point] at g
  have d : (Sampling.point P k i,(P k).2) ∈ Metric.ball (C i) ρ :=
    box_ball (t.column p) g ⟨⟨inf_le_left,w.2.inside.1⟩,⟨le_sup_left,w.2.inside.2⟩⟩
  exact ⟨_,d,t.row p,d⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
