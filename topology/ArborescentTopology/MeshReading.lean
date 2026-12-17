import ArborescentTopology.MeshRound

/-!
# It suffices to realize a reading on arbitrarily fine meshes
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

variable {G : Source → Space} {ε : ℝ} {D : PairData}

omit [NeZero M] in
theorem Blocks.samples (h : Blocks f) (p : Generic P)
    (t : ∀ i, P (f i) ∈ Metric.ball (G (loc i)) ε) :
    ∃ Q, Samples G ε Q ∧ Refines h P Q := by
  let U := {Q : Index N → Space | ∀ i, Q i ∈ Metric.ball (G (loc i)) ε}
  have u : U ∈ 𝓝 (P ∘ f) := by
    change ∀ᶠ Q in 𝓝 (P ∘ f), ∀ i, Q i ∈ Metric.ball (G (loc i)) ε
    refine eventually_all.mpr fun i => ?_
    exact ((continuous_apply i).continuousAt).eventually (Metric.isOpen_ball.eventually_mem (t i))
  obtain ⟨Q,a,r⟩ := h.refine p u
  exact ⟨Q,⟨r.finish,a⟩,r⟩

omit [NeZero M] [NeZero N] in
theorem continuous_arc (h : Continuous G) (a : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, ∀ y ∈ arc x r, dist (G x) (G y) < ε := by
  let U := {w : Source × ℝ | dist (G w.1) (G (shift w.1 w.2)) < ε}
  have u : IsOpen U := isOpen_lt ((h.comp continuous_fst).dist
    (h.comp shift_continuous)) continuous_const
  obtain ⟨r,p,q⟩ := tube u (by
    intro w
    change dist (G w) (G (shift w 0)) < ε
    rwa [shift_zero,dist_self])
  exact ⟨r,p,by rintro x _ ⟨v,t,rfl⟩;exact q x v t⟩

def Admits (G : Source → Space) (D : PairData) :=
  ∀ ε > (0:ℝ), ∀ m : ℕ, ∃ (M : ℕ) (_ : NeZero M), m ≤ M ∧ ∃ (v : 1 < M)
    (P : Index M → Space) (p : Samples G ε P), LocalChange D (diagram v p.1)

omit [NeZero M] [NeZero N] in
theorem admits_iff (h : Continuous G) : Admits G D ↔ Reads G D := by
  constructor
  · intro l ε t
    have a : 0 < ε/2 := by linarith
    obtain ⟨r,b,c⟩ := continuous_arc h a
    obtain ⟨m,e⟩ := fine_width b
    obtain ⟨M,_,u,v,P,p,d⟩ := l (ε/2) a m
    refine ⟨M,fun N _ w _ => ?_⟩
    have g (i : Index N) : P (roundTo M i) ∈ Metric.ball (G (loc i)) ε := by
      have j := c _ _ (inside_arc _ _ (arc_nest _ (e M u) (round_near M i)))
      exact Metric.mem_ball.mpr ((dist_triangle _ (G (loc (roundTo M i))) _).trans_lt
        (by linarith [Metric.mem_ball.mp (p.2 (roundTo M i))]))
    obtain ⟨Q,q,y⟩ := (round_blocks v w).samples p.1 g
    exact ⟨Q,q,.trans d (.basic (.inl y.together))⟩
  intro l ε t m
  obtain ⟨j,a⟩ := l ε t
  let M := j+m+2
  have v : 1 < M := by unfold M;omega
  have z : NeZero M := ⟨by omega⟩
  exact ⟨M,z,by unfold M;omega,v,a M (by unfold M;omega) v⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
