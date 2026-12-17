import ArborescentTopology.GridContact

/-!
# A comparison of all grid steps from local switches and adjacent planar exchanges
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

def NestedAt (C : Index N → Space) (ρ : ℝ) (i : Index N) (n : ℕ) :=
  Shells (fun j => Metric.ball (C j) ρ) i (C i) ρ n 1 (1/2)

def Altered (P : Index N → Space) (c : Cell N → Bool) (C : Index N → Space)
    (ρ : ℝ) (i : Index N) :=
  ∀ k l, Hit P k l → c (k,l) ≠ signs P (k,l) → Contact C ρ i k l

theorem Contact.on_circle (h : Contact C ρ i k l) (a : NestedAt C ρ i (n+1)) :
    k.1 = i.1 ∧ l.1 = i.1 := by
  obtain ⟨x,b,c,d⟩ := h
  cases a with
  | grow _ _ _ t _ g =>
    have w := Metric.closedBall_subset_closedBall g.bound (Metric.ball_subset_closedBall b)
    exact ⟨window_component (t k ⟨x,c,w⟩),window_component (t l ⟨x,d,w⟩)⟩

theorem Along.unchanged (h : Along P Q i s) (p : Generic P) (q : Generic Q)
    (e : Passed P Q i s = ∅) (r : Axis) (k l) :
    r.get (P k) < r.get (P l) ↔ r.get (Q k) < r.get (Q l) := by
  by_cases a : r = s
  · subst r
    exact h.order_same p q (by simp [e]) (by simp [e])
  rw [h.order_other a,h.order_other a]

variable [NeZero N]

def SwitchRule (v : 1 < N) (n : ℕ) :=
  ∀ (P : Index N → Space) C ρ i, 0 < ρ → NestedAt C ρ i n →
    ∀ (p : Around C ρ P) c, Altered P c C ρ i →
    ∀ k l, Hit P k l → Contact C ρ i k l →
      Connects n (data v p.1 (Function.update c (k,l) true))
        (data v p.1 (Function.update c (k,l) false))

def PlaneRule (v : 1 < N) (n : ℕ) :=
  ∀ (P Q : Index N → Space) C ρ i, 0 < ρ → NestedAt C ρ i n →
    ∀ (p : Around C ρ P) (q : Around C ρ Q) s, s ≠ Axis.z →
    Along P Q i s → ∀ j, Passed P Q i s = {j} →
      Connects n (diagram v p.1) (diagram v q.1)

theorem switch_first (v : 1 < N) : SwitchRule v 1 := by
  intro P C ρ i _ _ p c _ k l _ _
  exact switch_top v p.1 c [] (k,l) le_rfl

theorem SwitchRule.comparison {v : 1 < N} (a : SwitchRule v n)
    (b : 0 < ρ) (r : NestedAt C ρ i n) (p : Around C ρ P) {f : Cell N → Bool}
    (h : Altered P f C ρ i) : Connects n (diagram v p.1) (data v p.1 f) := by
  refine compare_switches (L:=[]) (c:=signs P) (f:=f) v p.1 ?_
  intro g w k l t _ m
  have j : Altered P g C ρ i := by
    intro x y z u
    exact h x y z (by rw [← (w (x,y)).resolve_left u];exact u)
  exact a P C ρ i b r p g j k l t (h k l t m.symm)

theorem Along.height_compare {v : 1 < N} (h : Along P Q i .z) (a : SwitchRule v n)
    (b : 0 < ρ) (r : NestedAt C ρ i n) (p : Around C ρ P) (q : Around C ρ Q) :
    Connects n (diagram v p.1) (diagram v q.1) := by
  have u : Altered P (signs Q) C ρ i := fun _ _ t w => h.contact p q t (Ne.symm w)
  exact Compare.trans (a.comparison b r p u) (h.parallel.compare v p.1 q.1 (signs Q) [])

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
