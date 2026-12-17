import ArborescentTopology.WindowLayers

/-!
# Descending one layer at the cost of one additional unresolved site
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

variable [NeZero N] {v : 1 < N} {m d₀ : ℕ} {R₀ a₀ : ℝ}

def StableIn (n d₀ : ℕ) (v : 1 < N) (A : Index N → Space)
    (V : Set (Index N)) (B : Set Space) :=
  ∀ P, ∀ h : Confined V B A P, ∀ L, InternalList V L → n ≤ L.length+d₀+1 →
    SafeChanges n v h.1.1 V L

theorem stable_zero (n) (v : 1 < N) (A : Index N → Space) (V B) :
    StableIn n 0 v A V B := fun _ h _ _ a => safe_top v h.1.1 V a

omit [NeZero N] in
theorem Confined.enlarge {D} (t : Confined W D A P) (g : InBox V B A)
    (u : W ⊆ V) (w : D ⊆ B) : Confined V B A P := by
  refine ⟨⟨t.1.1,fun k a => ?_⟩,fun j f => t.2 j fun e => f (u e)⟩
  by_cases b : k ∈ W
  · exact w (t.1.2 k b)
  rw [t.2 _ b]
  exact g.2 k a

theorem StableIn.descend (h : StableIn n d₀ v A V B) (g : InBox V B A)
    (y : Layer C ρ i R₀ W V) (p : Around C ρ A) (u : Metric.ball (C i) R₀ ⊆ B)
    (z : Sealed v W) : StableIn n (d₀+1) v A W (Metric.ball (C i) R₀) := by
  intro P t L l m
  apply z.reduce (V:=V) t l
  intro a f _ Q q
  have b := y.bounds p q
  refine ⟨b,h _ (q.enlarge g b.subset u) _ ?_ (by simp only [List.length_cons];omega)⟩
  apply InternalList.mono _ b.subset
  intro x e
  rcases List.mem_cons.mp e with rfl|e
  · exact f
  exact l _ e

def SealedWindows (v : 1 < N) :=
  ∀ (i : Index N) s, 0 < s → s + width N < 1 → Sealed v (window i s)

def CoveredChanges (n : ℕ) (v : 1 < N) (C : Index N → Space)
    (ρ : ℝ) (i : Index N) (p : Generic A) :=
  ∃ V, SafeChanges n v p V [] ∧ ∀ k l, Contact C ρ i k l → InnerSite V (k,l)

theorem Shells.descend (h : Shells (fun j => Metric.ball (C j) ρ) i (C i) ρ (m+1) R₀ a₀)
    (p : Around C ρ A) (z : SealedWindows v)
    (b : ∀ j, (Metric.ball (C j) ρ ∩ Metric.closedBall (C i) R₀).Nonempty → j ∈ V)
    (g : InBox V B A) (u : Metric.ball (C i) R₀ ⊆ B)
    (f : StableIn n d₀ v A V B) (w : n ≤ m+1+d₀) : CoveredChanges n v C ρ i p.1 := by
  induction m generalizing R₀ a₀ V B d₀ with
  | zero =>
    cases h with
    | grow _ _ _ l c a =>
      have y : Layer C ρ i R₀ _ V := ⟨c,b⟩
      exact ⟨V,f _ g.refl [] (by simp [InternalList]) (by simp;omega),
        fun _ _ => y.contact p l a.bound⟩
  | succ m ih =>
    cases h with
    | grow e t r l c a =>
      have y : Layer C ρ i R₀ _ V := ⟨c,b⟩
      exact ih a l (y.center p) (Metric.ball_subset_ball e.2.le)
        (f.descend g y p u (z _ _ t.1 r)) (by omega)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
