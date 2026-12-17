import ArborescentTopology.GridRealize

/-!
# One common spacing and geometrically supported replacements along the whole chain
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

variable [NeZero N] {n : ℕ} {e : ℝ}

omit [NeZero N] in
theorem Spacing.shrink (w : Spacing P d) (a : e ∈ Ioc 0 d) : Spacing P e :=
  ⟨a.1,fun i j k => a.2.trans_lt (w.2 i j k)⟩

omit [NeZero N] in
theorem StepAt.fixed (h : StepAt n i P Q) (m : j ≠ i) (k : succ j ≠ i) (d t) :
    route P d j t = route Q d j t := by
  simp only [route,depth,row,column,h.2.2.2.1 _ m,h.2.2.2.1 _ k]

def Supported (N : ℕ) (n : ℕ) (G H : Source → Space) :=
  ∃ (i : Index N) (C : Index N → Space) (ρ : ℝ), 0 < ρ ∧
    Shells (fun j => Metric.ball (C j) ρ) i (C i) ρ n 1 (1/2) ∧
    (∀ j t, G (piece j t) ∈ Metric.ball (C j) ρ ∧ H (piece j t) ∈ Metric.ball (C j) ρ) ∧
    (∀ z, G z ≠ H z → G z ∈ Metric.ball (C i) ρ ∧ H z ∈ Metric.ball (C i) ρ)

theorem StepAt.supported (h : StepAt n i P Q) (v : 1 < N)
    (w : Spacing P d) (k : Spacing Q d) : Supported N n (polygon P d) (polygon Q d) := by
  obtain ⟨C,ρ,p,q,r,u⟩ := h.support w k
  refine ⟨i,C,ρ,p,q,?_,?_⟩
  · intro j t
    rw [polygon_piece v w,polygon_piece v k]
    exact r _ _
  intro z
  obtain ⟨j,t,rfl⟩ := piece_surjective N z
  rw [polygon_piece v w,polygon_piece v k]
  intro e
  apply u
  by_contra f
  exact e (h.fixed (not_or.mp f).1 (not_or.mp f).2 d t)

inductive Chain (N n : ℕ) : (Source → Space) → (Source → Space) → Prop
  | start {G} : IsClosedEmbedding G → Chain N n G G
  | step {G H} : IsClosedEmbedding G → IsClosedEmbedding H → Supported N n G H → Chain N n G H
  | flip {G H} : Chain N n G H → Chain N n H G
  | append {G H J} : Chain N n G H → Chain N n H J → Chain N n G J

theorem Steps.chain (h : Steps n P Q) (v : 1 < N) :
    ∃ b : ℝ, 0 < b ∧ ∀ d ∈ Ioc 0 b,
      Spacing P d ∧ Spacing Q d ∧ Chain N n (polygon P d) (polygon Q d) := by
  induction h with
  | start p =>
    obtain ⟨b,w⟩ := p.spacing
    exact ⟨b,w.1,fun d a => ⟨w.shrink a,w.shrink a,.start (polygon_embedded v p (w.shrink a))⟩⟩
  | change h =>
    obtain ⟨b,w⟩ := h.1.spacing
    obtain ⟨c,k⟩ := h.2.1.spacing
    refine ⟨min b c,lt_min w.1 k.1,?_⟩
    intro d a
    have r := w.shrink (show d ∈ Ioc 0 b from ⟨a.1,a.2.trans (min_le_left ..)⟩)
    have t := k.shrink (show d ∈ Ioc 0 c from ⟨a.1,a.2.trans (min_le_right ..)⟩)
    exact ⟨r,t,.step (polygon_embedded v h.1 r) (polygon_embedded v h.2.1 t) (h.supported v r t)⟩
  | flip _ ih =>
    obtain ⟨b,x,k⟩ := ih
    exact ⟨b,x,fun d a => ⟨(k d a).2.1,(k d a).1,.flip (k d a).2.2⟩⟩
  | append _ _ f g =>
    obtain ⟨b,x,k⟩ := f
    obtain ⟨c,y,l⟩ := g
    refine ⟨min b c,lt_min x y,?_⟩
    intro d a
    obtain ⟨r,_,t⟩ := k d ⟨a.1,a.2.trans (min_le_left ..)⟩
    obtain ⟨_,u,j⟩ := l d ⟨a.1,a.2.trans (min_le_right ..)⟩
    exact ⟨r,u,.append t j⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
