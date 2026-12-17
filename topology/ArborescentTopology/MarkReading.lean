import ArborescentTopology.MarkMatch

/-!
# From local step tests at crossings to the endpoint reading condition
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

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

def SamplesPlan (G : Source → Space) (D : Plan α) :=
  ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ) [NeZero N], width N < r → ∀ s,
    Misses D.atMark N s → ∀ P, Generic P → Finer (G ∘ sampleAt (N:=N) s) P → Faithful D s P

theorem regular_samples [NeZero N] (G : Source → Space) {ε : ℝ}
    (h : ∀ i : Index N, G (sampleAt s i) ∈ Metric.ball (G (loc i)) ε) :
    ∃ P : Index N → Space, Samples G ε P ∧ Finer (G ∘ sampleAt s) P := by
  let U := {P : Index N → Space | ∀ i, P i ∈ Metric.ball (G (loc i)) ε}
  have u : U ∈ 𝓝 (G ∘ sampleAt s) := by
    change ∀ᶠ P in 𝓝 (G ∘ sampleAt s), ∀ i, P i ∈ Metric.ball (G (loc i)) ε
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).continuousAt).eventually (Metric.isOpen_ball.eventually_mem (h i))
  obtain ⟨P,a,b,d⟩ := regularize _ u
  exact ⟨P,⟨b,a⟩,d⟩

theorem SamplesPlan.reads [Fintype α] (h : SamplesPlan G D) (p : Continuous G) :
    Reads G D.pair := by
  intro ε a
  obtain ⟨r,t,l⟩ := h
  obtain ⟨u,b,g⟩ := continuous_arc p a
  obtain ⟨y,d,z⟩ := room_exists D.atMark
  obtain ⟨k,w⟩ := fine_width (show 0 < min (min r u) (min 1 (y/2)) by positivity)
  refine ⟨k,fun N _ v j => ?_⟩
  obtain ⟨e,f⟩ := lt_min_iff.mp (w N v)
  obtain ⟨q,m⟩ := lt_min_iff.mp e
  obtain ⟨c,n⟩ := lt_min_iff.mp f
  obtain ⟨s,o,x⟩ := mesh_misses D.atMark N (width_pos N) c
  have g' (i : Index N) : G (sampleAt s i) ∈ Metric.ball (G (loc i)) ε := by
    rw [Metric.mem_ball,dist_comm]
    exact g _ _ ⟨s,⟨by linarith [o.1],o.2.le.trans m.le⟩,rfl⟩
  obtain ⟨P,hP,hF⟩ := regular_samples G g'
  exact ⟨P,hP,.basic (.inl ((l N q s x P hP.1 hF).together x (z.mono (by linarith)) o j hP.1))⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
