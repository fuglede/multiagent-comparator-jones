import ArborescentTopology.MeshPieces

/-!
# An embedded pair of polygonal circles realizing each generic list of samples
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

variable [NeZero N] {z : Source}

def address (N : ℕ) [NeZero N] (z : Source) : Index N × I :=
  (show ∃ a : Index N × I, piece a.1 a.2 = z by
    obtain ⟨i,t,e⟩ := piece_surjective N z
    exact ⟨(i,t),e⟩).choose

theorem address_eq (N : ℕ) [NeZero N] (z : Source) :
    piece (address N z).1 (address N z).2 = z :=
  (show ∃ a : Index N × I, piece a.1 a.2 = z by
    obtain ⟨i,t,e⟩ := piece_surjective N z
    exact ⟨(i,t),e⟩).choose_spec

def polygon (P : Index N → Space) (d : ℝ) (z : Source) :=
  route P d (address N z).1 (address N z).2

theorem polygon_piece (v : 1 < N) (w : Spacing P d) (i t) :
    polygon P d (piece i t) = route P d i t :=
  piece_map v w (address_eq _ _)

theorem polygon_loc (v : 1 < N) (w : Spacing P d) (i) :
    polygon P d (loc i) = P i := by
  rw [← piece_zero,polygon_piece v w,route_zero v w]

theorem polygon_continuous (v : 1 < N) (w : Spacing P d) :
    Continuous (polygon P d) := by
  let : TopologicalSpace (Index N) := ⊥
  have : DiscreteTopology (Index N) := ⟨rfl⟩
  let f (z : Index N × I) := piece z.1 z.2
  have h : IsQuotientMap f := IsQuotientMap.of_surjective_continuous
    (fun z => ⟨address N z,address_eq _ _⟩)
    (continuous_prod_of_discrete_left.mpr piece_continuous)
  rw [h.continuous_iff,continuous_prod_of_discrete_left]
  intro i
  simp only [Function.comp_apply,f,polygon_piece v w]
  exact route_continuous _ _ _

theorem polygon_injective (v : 1 < N) (p : Generic P) (w : Spacing P d) :
    Function.Injective (polygon P d) := by
  intro z y e
  have g := route_map (i := (address N z).1) (t := (address N z).2)
    (j := (address N y).1) (u := (address N y).2) v p w e
  rwa [address_eq,address_eq] at g

theorem polygon_embedded (v : 1 < N) (p : Generic P) (w : Spacing P d) :
    IsClosedEmbedding (polygon P d) :=
  (polygon_continuous v w).isClosedEmbedding (polygon_injective v p w)

omit [NeZero N] in
theorem covered.route {C : Index N → Space} {ρ : ℝ}
    (h : covered (fun j => Metric.ball (C j) ρ) P) (w : Spacing P d) (i t) :
    Sampling.route P d i t ∈ Metric.ball (C i) ρ :=
  box_ball (h.center i) (h i 1 (by decide) le_rfl) (route_box w i t)

omit [NeZero N] in
theorem StepAt.support {n} (h : StepAt n i P Q) {e} (w : Spacing P d) (k : Spacing Q e) :
    ∃ (C : Index N → Space) (ρ : ℝ), 0 < ρ ∧
      Shells (fun j => Metric.ball (C j) ρ) i (C i) ρ n 1 (1/2) ∧
      (∀ j t, route P d j t ∈ Metric.ball (C j) ρ ∧ route Q e j t ∈ Metric.ball (C j) ρ) ∧
      (∀ j, j = i ∨ succ j = i → ∀ t,
        route P d j t ∈ Metric.ball (C i) ρ ∧ route Q e j t ∈ Metric.ball (C i) ρ) := by
  obtain ⟨_,_,_,_,C,ρ,s,p,q,f⟩ := h
  refine ⟨C,ρ,s,f,fun j t => ⟨p.route w j t,q.route k j t⟩,?_⟩
  intro j u t
  rcases u with rfl|rfl
  · exact ⟨p.route w j t,q.route k j t⟩
  have x (R : Index N → Space) (l : covered (fun j => Metric.ball (C j) ρ) R) :
      R j ∈ Metric.ball (C (succ j)) ρ := by
    simpa only [show add (succ j) (-1) = j from pred_succ j] using l (succ j) (-1) le_rfl (by decide)
  exact ⟨box_ball (x _ p) (p.center _) (route_box w j t),
    box_ball (x _ q) (q.center _) (route_box k j t)⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
