import ArborescentTopology.GridChains

/-!
# Uniform approximation by embedded polygons connected by supported replacements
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

variable [NeZero N] {n : ℕ} {ε r : ℝ} {F : I → Source → Space}

theorem piece_near (i : Index N) (t : I) (a : width N ≤ r) (j : Index N)
    (w : j = i ∨ j = succ i) : loc j ∈ arc (piece i t) r := by
  have b := width_pos N
  have c := mul_le_mul_of_nonneg_right t.prop.2 b.le
  have x := mul_nonneg t.prop.1 b.le
  rcases w with rfl|rfl
  · exact ⟨-((t:ℝ)*width N),⟨by linarith,by linarith⟩,by simp [piece,shift_twice,shift_zero]⟩
  refine ⟨(1-(t:ℝ))*width N,⟨by linarith,by linarith⟩,?_⟩
  rw [piece,shift_twice,← piece_one,piece]
  simp [sub_mul]

theorem Embedded.accuracy (h : Embedded F) (a : 0 < ε) :
    ∃ m : ℕ, ∀ (N : ℕ) [NeZero N], m ≤ N → ∀ t (P : Index N → Space),
      Samples (F t) (ε/2) P → ∀ d, Spacing P d → Close (F t) (polygon P d) ε := by
  obtain ⟨b,w,k⟩ := h.forward (show 0 < ε/2 by linarith)
  obtain ⟨m,u⟩ := fine_width w
  refine ⟨max 2 m,?_⟩
  intro N _ e t P p d l z
  have g : 1 < N := (le_max_left ..).trans e
  have q := (u N ((le_max_right ..).trans e)).le
  obtain ⟨i,s,rfl⟩ := piece_surjective N z
  rw [polygon_piece g l,dist_comm,← Metric.mem_ball]
  have v (j) (y : j = i ∨ j = succ i) : P j ∈ Metric.ball (F t (piece i s)) ε := by
    have r := k t _ _ (piece_near i s q j y)
    rw [Metric.mem_ball]
    exact (dist_triangle _ (F t (loc j)) _).trans_lt
      (by linarith [Metric.mem_ball.mp (p.2 j),dist_comm (F t (loc j)) (F t (piece i s))])
  exact box_ball (v i (.inl rfl)) (v (succ i) (.inr rfl)) (route_box l i s)

omit [NeZero N] in
theorem Samples.weaken {G : Source → Space} (h : Samples G r P) (w : r ≤ ε) : Samples G ε P :=
  ⟨h.1,fun i => Metric.ball_subset_ball w (h.2 i)⟩

theorem Embedded.polygons (h : Embedded F) (a : 0 < ε) (n) :
    ∃ m : ℕ, ∀ (N : ℕ) [NeZero N], m ≤ N →
      ∃ (P Q : Index N → Space) (d : ℝ), Generic P ∧ Generic Q ∧ Spacing P d ∧ Spacing Q d ∧
        Close (F 0) (polygon P d) ε ∧ Close (F 1) (polygon Q d) ε ∧
        Steps n P Q ∧ Chain N n (polygon P d) (polygon Q d) := by
  obtain ⟨m,u⟩ := h.accuracy a
  obtain ⟨r,l,p,q⟩ := h.approximate n
  refine ⟨max 2 (max m l),?_⟩
  intro N _ b
  have e := lt_min p (show 0 < ε/2 by linarith)
  obtain ⟨P,j⟩ := samples_exist (F 0) e N
  obtain ⟨Q,k⟩ := samples_exist (F 1) e N
  have v := q N (by omega) P Q (j.weaken (min_le_left ..)) (k.weaken (min_le_left ..))
  obtain ⟨d,w,x⟩ := v.chain (by omega)
  obtain ⟨s,t,f⟩ := x d ⟨w,le_rfl⟩
  exact ⟨P,Q,d,j.1,k.1,s,t,u N (by omega) 0 _ (j.weaken (min_le_right ..)) d s,
    u N (by omega) 1 _ (k.weaken (min_le_right ..)) d t,v,f⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
