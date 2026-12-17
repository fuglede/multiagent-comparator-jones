import ArborescentTopology.MeshRefineMove

/-!
# Breaking coordinate ties while preserving every strict comparison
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

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {M N : ℕ} [NeZero M] [NeZero N] {P : Index M → Space} {Q : Index N → Space}
    {f : Index N → Index M} {i j : Index N} {k l : Index M}

variable {h : Blocks f} {s : Axis}

omit [NeZero M] [NeZero N] in
theorem Axis.continuous (s : Axis) : Continuous s.get := by
  cases s
  · exact continuous_fst.fst
  · exact continuous_fst.snd
  exact continuous_snd

def Finer {α : Type} (P Q : α → Space) :=
  ∀ s : Axis, ∀ i j, s.get (P i) < s.get (P j) → s.get (Q i) < s.get (Q j)

omit [NeZero M] [NeZero N] in
theorem finer_near [Finite α] (P : α → Space) :
    ∀ᶠ Q in 𝓝 P, Finer P Q := by
  have t (s : Axis) : ∀ᶠ Q in 𝓝 P, ∀ i j, s.get (P i) < s.get (P j) →
      s.get (Q i) < s.get (Q j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases w : s.get (P i) < s.get (P j)
    · have c (i : α) : Tendsto (fun Q => s.get (Q i)) (𝓝 P) (𝓝 (s.get (P i))) :=
        (s.continuous.comp (continuous_apply i)).continuousAt
      exact ((c i).eventually_lt (c j) w).mono (fun _ a _ => a)
    exact Eventually.of_forall fun _ u => (w u).elim
  filter_upwards [t .x,t .y,t .z] with Q a b c r
  cases r
  · exact a
  · exact b
  exact c

omit [NeZero M] [NeZero N] in
theorem Finer.strict {P Q : α → Space} (h : Finer P Q) {i j : α} (e : s.get (P i) ≠ s.get (P j)) :
    s.get (Q i) < s.get (Q j) ↔ s.get (P i) < s.get (P j) := by
  refine ⟨fun u => ?_,h s i j⟩
  exact e.lt_or_gt.resolve_right (fun g => u.not_gt (h s _ _ g))

omit [NeZero M] [NeZero N] in
theorem regularize [Fintype α] (P : α → Space) {U : Set (α → Space)} (u : U ∈ 𝓝 P) :
    ∃ Q ∈ U, Generic Q ∧ Finer P Q := by
  obtain ⟨ε,a,b⟩ := Metric.mem_nhds_iff.mp
    (inter_mem u (show {Q | Finer P Q} ∈ 𝓝 P from finer_near P))
  obtain ⟨Q,p,g,_⟩ := generic_avoid P a finite_empty
  have r : Q ∈ Metric.ball P ε := Metric.mem_ball.mpr ((dist_pi_lt_iff a).mpr g)
  exact ⟨Q,(b r).1,p,(b r).2⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
