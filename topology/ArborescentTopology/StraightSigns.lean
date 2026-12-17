import ArborescentTopology.StraightUniform

/-!
# Reading the two directions and the overpassing strand from a short crossing chart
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

variable {x y : Source} {u v w t : ℝ} {k : α}

structure Accurate (G : Source → Space) (D : Plan α) (k : α) (x y : Source) (t : ℝ) : Prop where
  row : withinLeg (G x).1.1 (G (shift x t)).1.1 (G y).1.1
  column : withinLeg (G (shift y (-t))).1.2 (G y).1.2 (G x).1.2
  east : D.east k = decide ((G x).1.1 < (G (shift x t)).1.1)
  north : D.north k = decide ((G (shift y (-t))).1.2 < (G y).1.2)
  diff : (G x).2 ≠ (G y).2
  over : D.over k = decide ((G y).2 < (G x).2)

theorem OnStep.ends (g : OnStep x d t) (p : t < r) :
    ∃ u v, u ∈ Ioo (-r) r ∧ v ∈ Ioo (-r) r ∧ u < 0 ∧ 0 < v ∧
      x = shift d u ∧ shift x t = shift d v := by
  obtain ⟨a,⟨b,c⟩,rfl⟩ := g
  refine ⟨-a,t-a,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith,?_,?_⟩
  · rw [shift_twice,add_neg_cancel,shift_zero]
  rw [shift_twice,add_sub_cancel]

theorem Straight.signs (g : Straight G D k r) (p : t < r) (h : Spans D k x y t) :
    Accurate G D k x y t := by
  obtain ⟨a,b,c,d,e,f,l,m⟩ := h.1.ends p
  obtain ⟨u,v,w,q,h₁,h₂,i,j⟩ := h.2.ends p
  rw [shift_twice,neg_add_cancel,shift_zero] at j
  have B := g.depth _ c _ q
  constructor
  · rw [m,l,j,g.column _ q]
    have t := g.east.inside c d e f
    rw [alongAxis_zero] at t
    exact t
  · rw [i,l,j,g.row _ c]
    have t := g.north.inside w q h₁ h₂
    rw [alongAxis_zero] at t
    exact t
  · rw [m,l]
    exact g.east.order c d (e.trans f)
  · rw [i,j]
    exact g.north.order w q (h₁.trans h₂)
  · rw [l,j]
    exact B.1
  rw [l,j]
  exact B.2

theorem Drawn.signs [Finite α] (p : Drawn G D) :
    ∃ r : ℝ, 0 < r ∧ ∀ t < r, ∀ k x y, Spans D k x y t → Accurate G D k x y t := by
  choose r b g using p.charts
  have l : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k, u < r k := eventually_all.mpr fun k =>
    (eventually_lt_nhds (b k)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,a,t⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin).and l).exists
  exact ⟨u,a,fun _ e k _ _ => (g k).signs (e.trans (t k))⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
