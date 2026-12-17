import ArborescentTopology.WindowSites

/-!
# A spatial box controlling the endpoints of every leg meeting the box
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

variable {B : Set Space}

structure BoundsBox (P : Index N → Space) (W V : Set (Index N)) (B : Set Space) : Prop where
  closed : ∀ {x y}, x ∈ B → y ∈ B → uIcc x y ⊆ B
  inner : ∀ i ∈ W, P i ∈ B ∧ P (succ i) ∈ B ∧ P (pred i) ∈ B
  outer : ∀ i, ∀ x ∈ B, x ∈ uIcc (P i) (P (succ i)) → i ∈ V ∧ succ i ∈ V

theorem BoundsBox.at_end (h : BoundsBox P W V B) (l) {x} (u : x ∈ B)
    (t : x ∈ uIcc (P (pred l)) (P l)) : pred l ∈ V ∧ l ∈ V := by
  simpa only [succ_pred] using h.outer (pred l) x u (by rw [succ_pred];exact t)

theorem BoundsBox.subset (h : BoundsBox P W V B) : W ⊆ V := by
  intro i t
  exact (h.outer i (P i) (h.inner i t).1 left_mem_uIcc).1

theorem Hit.in_vertical (t : Hit P k l) :
    (point P k l,(P l).2) ∈ uIcc (P (pred l)) (P l) :=
  ⟨⟨⟨inf_le_right,t.2.inside.1⟩,inf_le_right⟩,⟨⟨le_sup_right,t.2.inside.2⟩,le_sup_right⟩⟩

theorem Hit.in_horizontal (t : Hit P k l) {z} (e : z ∈ uIcc (P k).2 (P (succ k)).2) :
    (point P k l,z) ∈ uIcc (P k) (P (succ k)) :=
  ⟨⟨⟨t.1.inside.1,inf_le_left⟩,e.1⟩,⟨⟨t.1.inside.2,le_sup_left⟩,e.2⟩⟩

theorem BoundsBox.paired (h : BoundsBox P W V B) (u : i ∈ W) (w : Paired i j (succ k) l)
    (t : Hit P k l) (d : (P l).2 ∈ uIcc (P k).2 (P (succ k)).2) : InnerSite V (k,l) := by
  have g : (point P k l,(P l).2) ∈ B := by
    rcases w.members with rfl|rfl
    · have a := h.inner (succ k) u
      rw [pred_succ] at a
      exact h.closed a.2.2 a.1 (t.in_horizontal d)
    have a := h.inner _ u
    exact h.closed a.2.2 a.1 t.in_vertical
  have b := h.outer k _ g (t.in_horizontal d)
  exact ⟨b.1,b.2,h.at_end l g t.in_vertical⟩

theorem BoundsBox.between (h : BoundsBox P W V B) (u : i ∈ W) (w : k ∈ W)
    (t : Hit P k l) (d : (P l).2 ∈ uIcc (P k).2 (P i).2) : InnerSite V (k,l) := by
  have a := h.inner k w
  have b := h.outer k (P k) a.1 left_mem_uIcc
  have e := h.closed a.1 a.2.1 (t.in_horizontal left_mem_uIcc)
  have f : (point P k l,(P l).2) ∈ B := h.closed e (h.inner i u).1
    ⟨⟨inf_le_left,d.1⟩,⟨le_sup_left,d.2⟩⟩
  exact ⟨b.1,b.2,h.at_end l f t.in_vertical⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
