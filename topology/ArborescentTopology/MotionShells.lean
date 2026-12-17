import ArborescentTopology.CyclicWindows

/-!
# Uniform neighborhoods of entire consecutive runs of edges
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

variable {N : ℕ} [NeZero N] {z : Source} {s r b a : ℝ} {i j : Index N}

/-- The tube over an index may contain an entire routed edge. Each
window has a single predecessor and a single successor outside it. -/
inductive Shells (U : Index N → Set X) (i : Index N) (c : X) (ρ : ℝ) :
    ℕ → ℝ → ℝ → Prop
  | start {r a : ℝ} : ρ ≤ r → Shells U i c ρ 0 r a
  | grow {n : ℕ} {r b s a : ℝ} : b ∈ Ioo 0 r → s ∈ Ioo 0 a → s + width N < 1 →
      (∀ j, (U j ∩ Metric.closedBall c b).Nonempty → j ∈ window i s) →
      (∀ j ∈ window i s, U j ⊆ Metric.ball c r) →
      Shells U i c ρ n b s → Shells U i c ρ (n+1) r a

variable {F : I → Source → X} {ρ ε δ : ℝ}

omit [NeZero N] in
theorem Shells.bound {U : Index N → Set X} {c : X} {n : ℕ}
    (h : Shells U i c ρ n r a) : ρ ≤ r := by
  induction h with
  | start x => exact x
  | grow h _ _ _ _ _ ih => exact ih.trans h.2.le

def tubeAt (F : I → Source → X) (t : I) (ε : ℝ) (i : Index N) :=
  Metric.ball (F t (loc i)) ε

omit [NeZero N] in
theorem perturb (t : I) (p : 0 ≤ δ) (j : Index N) {x : X} (v : x ∈ tubeAt F t ε j) :
    Function.update (F t) (loc j) x ∈ Stages F δ ε := by
  refine ⟨t,fun z => ⟨t,by rwa [dist_self],?_⟩⟩
  have b := Metric.mem_ball.mp v
  by_cases q : z = loc j
  · rw [q,Function.update_self,dist_comm]
    exact b
  rw [Function.update_of_ne q,dist_self]
  exact dist_nonneg.trans_lt b

theorem Nested.shells {n} (h : Nested (Stages F δ ε) n r a)
    (u : a ≤ 1/2) (p : 0 ≤ δ) (q : 0 < ε) :
    ∃ ρ : ℝ, ρ ∈ Ioc 0 ε ∧ ∀ (N : ℕ) [NeZero N], width N < 1/2 → ∀ t (i : Index N),
      Shells (tubeAt F t ρ) i (F t (loc i)) ρ n r a := by
  induction h with
  | @start r a t _ =>
    exact ⟨min r ε,⟨lt_min t q,min_le_right ..⟩,fun _ _ _ _ _ => .start (min_le_left ..)⟩
  | @grow n r a b s t w k _ ih =>
    obtain ⟨ρ,l,m⟩ := ih (w.2.le.trans u)
    refine ⟨ρ,l,fun N _ v t' i =>
      .grow t w (by linarith [w.2]) ?_ ?_ (m N v t' i)⟩
    · rintro j ⟨x,g,d⟩
      by_cases y : j = i
      · subst j
        exact ⟨0,⟨by linarith [w.1],w.1.le⟩,shift_zero _⟩
      have e := (k _ (perturb t' p j (Metric.ball_subset_ball l.2 g)) (loc i)).1
      apply inside_arc _ _
      apply e
      rw [mem_preimage,Function.update_self,Function.update_of_ne (loc_injective.ne (Ne.symm y))]
      exact d
    intro j h x g
    by_cases y : j = i
    · subst j
      have c := (m N v t' i).bound
      exact Metric.ball_subset_ball (c.trans t.2.le) g
    have e := (k _ (perturb t' p j (Metric.ball_subset_ball l.2 g)) (loc i)).2
    rw [Function.update_of_ne (loc_injective.ne (Ne.symm y))] at e
    exact e ⟨loc j,h,Function.update_self ..⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
