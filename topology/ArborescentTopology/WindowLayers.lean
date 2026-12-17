import ArborescentTopology.WindowCarry

/-!
# A nested pair of neighborhoods bounds every intermediate leg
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

variable {W V : Set (Index N)} {a : Cell N} {c f : Cell N → Bool} {L : List (Cell N)}

variable {R A : Index N → Space} {B : Set Space} {r : Axis}

variable {t₀ R₀ : ℝ}

structure Layer (C : Index N → Space) (ρ : ℝ) (i : Index N) (R₀ : ℝ)
    (W V : Set (Index N)) : Prop where
  inner : ∀ j ∈ W, Metric.ball (C j) ρ ⊆ Metric.ball (C i) R₀
  outer : ∀ j, (Metric.ball (C j) ρ ∩ Metric.closedBall (C i) R₀).Nonempty → j ∈ V

theorem Layer.center (g : Layer C ρ i R₀ W V) (p : Around C ρ A) :
    InBox W (Metric.ball (C i) R₀) A := ⟨p.1,fun j a => g.inner j a (p.2.center _)⟩

theorem Layer.at_edge (g : Layer C ρ i R₀ W V) (p : Around C ρ A)
    (x : Space) (a : x ∈ Metric.ball (C i) R₀) (h : x ∈ uIcc (A j) (A (succ j))) :
    j ∈ V ∧ succ j ∈ V := by
  have t := p.shared j h
  have b := Metric.ball_subset_closedBall a
  exact ⟨g.outer _ ⟨x,t.1,b⟩,g.outer _ ⟨x,t.2,b⟩⟩

theorem Layer.adjacent (g : Layer C ρ i R₀ W V) (p : Around C ρ A) (a : j ∈ W) :
    j ∈ V ∧ succ j ∈ V ∧ pred j ∈ V := by
  have b := (g.center p).2 _ a
  have h := g.at_edge p _ b (j:=j) left_mem_uIcc
  have t := g.at_edge p _ b (j:=pred j) (by rw [succ_pred];exact right_mem_uIcc)
  exact ⟨h.1,h.2,t.1⟩

theorem Layer.contact (g : Layer C ρ i R₀ W V) (p : Around C ρ A)
    (m : ∀ j, (Metric.ball (C j) ρ ∩ Metric.closedBall (C i) t₀).Nonempty → j ∈ W)
    (d : ρ ≤ t₀) (t : Contact C ρ i k l) : InnerSite V (k,l) := by
  obtain ⟨x,u,v,w⟩ := t
  have a := Metric.closedBall_subset_closedBall d (Metric.ball_subset_closedBall u)
  have f := g.adjacent p (m k ⟨x,v,a⟩)
  have e := g.adjacent p (m l ⟨x,w,a⟩)
  exact ⟨f.1,f.2.1,e.2.2,e.1⟩

theorem Layer.bounds (g : Layer C ρ i R₀ W V) (p : Around C ρ A)
    (h : Confined W (Metric.ball (C i) R₀) A P) :
    BoundsBox P W V (Metric.ball (C i) R₀) := by
  constructor
  · exact fun u v => box_ball u v
  · intro j u
    have e (k) (v : A k ∈ Metric.ball (C j) ρ) : P k ∈ Metric.ball (C i) R₀ := by
      by_cases m : k ∈ W
      · exact h.1.2 k m
      rw [h.2 k m]
      exact g.inner j u v
    exact ⟨h.1.2 j u,e _ (p.2 _ 1 (by decide) le_rfl),e _ (p.2 _ (-1) le_rfl (by decide))⟩
  intro j x u v
  by_cases a : j ∈ W
  · have t := g.adjacent p a
    exact ⟨t.1,t.2.1⟩
  by_cases b : succ j ∈ W
  · have t := g.adjacent p b
    rw [pred_succ] at t
    exact ⟨t.2.2,t.1⟩
  rw [h.2 _ a,h.2 _ b] at v
  exact g.at_edge p _ u v

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
