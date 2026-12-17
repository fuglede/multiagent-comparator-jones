import ArborescentTopology.MotionShells

/-!
# Rectangular routing in three-space within the common nested neighborhoods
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

theorem ordered_distance {x y z c : ℝ} (t : dist x c < r) (u : dist y c < r)
    (v : z ∈ uIcc x y) : dist z c < r := by
  rw [Real.dist_eq,abs_lt] at t u ⊢
  rcases mem_uIcc.mp v with ⟨a,b⟩|⟨a,b⟩ <;> constructor <;> linarith

theorem box_ball {x y c : Space} (t : x ∈ Metric.ball c r) (u : y ∈ Metric.ball c r) :
    uIcc x y ⊆ Metric.ball c r := by
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at t u
  intro z h
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨⟨ordered_distance t.1.1 u.1.1 ⟨h.1.1.1,h.2.1.1⟩,
    ordered_distance t.1.2 u.1.2 ⟨h.1.1.2,h.2.1.2⟩⟩,
    ordered_distance t.2 u.2 ⟨h.1.2,h.2.2⟩⟩

theorem fine_width (p : 0 < s) : ∃ m : ℕ, ∀ N ≥ m, width N < s := by
  obtain ⟨m,t⟩ := exists_nat_gt (2/s)
  refine ⟨m,fun N v => ?_⟩
  have b := t.trans_le (Nat.cast_le.mpr v)
  have w := (div_pos (by norm_num) p).trans b
  rw [width,div_lt_iff₀ w,mul_comm]
  exact (div_lt_iff₀ p).mp b

variable {F : I → Source → X} {ρ ε δ : ℝ}

theorem Embedded.control (h : Embedded F) (p : 0 < ρ) :
    ∃ (δ ε : ℝ) (m : ℕ), 0 < δ ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N], m ≤ N →
      ∀ (t u : I), dist t u ≤ δ → ∀ (i : Index N) (k : ℤ), -1 ≤ k → k ≤ 1 →
        tubeAt F u ε (add i k) ⊆ tubeAt F t ρ i := by
  obtain ⟨δ,o,v⟩ := h.time (show 0 < ρ/3 by linarith)
  obtain ⟨s,a,b⟩ := h.forward (show 0 < ρ/3 by linarith)
  obtain ⟨m,w⟩ := fine_width a
  refine ⟨δ,ρ/3,m,o,by linarith,?_⟩
  intro N _ e t u c i k l d x g
  have q : loc (add i k) ∈ arc (loc i) s := by
    refine ⟨_,?_,(loc_add _ _).symm⟩
    have y : -(1:ℝ) ≤ k := by exact_mod_cast l
    have z : (k : ℝ) ≤ 1 := by exact_mod_cast d
    constructor <;> linarith [w N e,mul_le_mul_of_nonneg_right y (width_pos N).le,
      mul_le_mul_of_nonneg_right z (width_pos N).le]
  have z := Metric.mem_ball.mp g
  rw [tubeAt,Metric.mem_ball,dist_comm]
  exact (dist_triangle _ (F u (loc i)) _).trans_lt (by
    linarith [v t u c (loc i),b u (loc i) _ q,
      dist_triangle (F u (loc i)) (F u (loc (add i k))) x,dist_comm x (F u (loc (add i k)))])

def Controlled (F : I → Source → Space) (n : ℕ) (r δ ε ρ : ℝ) (N : ℕ) :=
  ∀ (t : I) (i : Index N),
    Shells (tubeAt F t ρ) i (F t (loc i)) ρ n r (1/2) ∧
    ∀ (u v : I), dist t u ≤ δ → dist t v ≤ δ →
      ∀ (j : Index N) (k l : ℤ), -1 ≤ k → k ≤ 1 → -1 ≤ l → l ≤ 1 →
      ∀ x ∈ tubeAt F u ε (add j k), ∀ y ∈ tubeAt F v ε (add j l),
        uIcc x y ⊆ tubeAt F t ρ j

theorem Embedded.grid {F : I → Source → Space} (h : Embedded F) (p : 0 < r) (n) :
    ∃ (δ ε ρ : ℝ) (m : ℕ), 0 < δ ∧ 0 < ε ∧ 0 < ρ ∧
      ∀ (N : ℕ) [NeZero N], m ≤ N → Controlled F n r δ ε ρ N := by
  obtain ⟨l,b,u,w,v⟩ := h.stages p (show (0:ℝ) < 1/2 by norm_num) n
  obtain ⟨ρ,q,j⟩ := v.shells le_rfl u.le w
  obtain ⟨δ,ε,m,o,t,a⟩ := h.control q.1
  obtain ⟨m',e⟩ := fine_width (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨δ,ε,ρ,max m m',o,t,q.1,fun N _ d z i =>
    ⟨j N (e N ((le_max_right ..).trans d)) z i,?_⟩⟩
  intro t u f g y k l k₁ k₂ l₁ l₂ x h w j'
  have c := a N ((le_max_left ..).trans d) z
  exact box_ball (c t f y k k₁ k₂ h) (c u g y l l₁ l₂ j')

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
