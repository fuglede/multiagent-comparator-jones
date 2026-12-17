import ArborescentTopology.GridSteps

/-!
# Controlled steps between arbitrary fine samples of the ends of an isotopy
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

variable {P Q R : Index N → Space} {F : I → Source → Space} {δ ε ρ : ℝ} {n : ℕ}

theorem Controlled.path (h : Controlled F n 1 δ ε ρ N) (a : 0 < δ) (b : 0 < ε) (w : 0 < ρ)
    (p : Samples (F 0) ε P) (q : Samples (F 1) ε Q) : Steps n P Q := by
  choose D e using fun t => samples_exist (F t) b N
  refine .append (h.steps b w ((dist_self _).trans_le a.le) p (e 0))
    (.append ?_ (h.steps b w ((dist_self _).trans_le a.le) (e 1) q))
  refine isPreconnected_univ.induction₂ (fun t u => Steps n (D t) (D u)) ?_
    (fun _ _ _ _ _ _ s v => .append s v) (fun _ _ _ _ s => .flip s) (mem_univ _) (mem_univ _)
  intro t _
  rw [nhdsWithin_univ]
  exact Metric.eventually_nhds_iff.mpr ⟨δ,a,fun u d =>
    h.steps b w ((dist_comm _ _).trans_le d.le) (e t) (e u)⟩

def Approximable (G H : Source → Space) (n : ℕ) :=
  ∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ ∀ (N : ℕ) [NeZero N], m ≤ N →
    ∀ P Q : Index N → Space, Samples G ε P → Samples H ε Q → Steps n P Q

theorem Embedded.approximate (h : Embedded F) (n) : Approximable (F 0) (F 1) n := by
  obtain ⟨δ,ε,ρ,m,a,b,c,k⟩ := h.grid one_pos n
  exact ⟨ε,m,b,fun N _ p _ _ t u => (k N p).path a b c t u⟩

theorem ambient_approximate {K L : Set Space} {G : Source → Space} (h : Ambient K L)
    (v : Continuous G) (p : Function.Injective G) (g : range G = K) :
    ∃ H : Source → Space, Continuous H ∧ Function.Injective H ∧ range H = L ∧
      ∀ n, Approximable G H n := by
  obtain ⟨F,u,rfl,w⟩ := ambient_track h v p g
  exact ⟨F 1,u.1.comp (continuous_const.prodMk continuous_id),u.2 1,w,u.approximate⟩

open Bracket.Model

omit [NeZero N] in
theorem Steps.compare (h : Steps n P Q) (D : (Index N → Space) → PairData)
    (t : ∀ i P Q, StepAt n i P Q → Connects n (D P) (D Q)) :
    Connects n (D P) (D Q) := by
  induction h with
  | start => exact .localChange (fun _ _ => LocalChange.refl _)
  | change p => exact t _ _ _ p
  | flip _ ih => exact Compare.symm ih
  | append _ _ u v => exact Compare.trans u v

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
