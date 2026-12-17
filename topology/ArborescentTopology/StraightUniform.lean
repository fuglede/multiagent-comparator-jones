import ArborescentTopology.StraightCapture

/-!
# A uniform scale for the crossing test over all pairs of source points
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

abbrev StepSpace := (Source × Source) × ℝ

theorem weak_closed (p : Continuous G) :
    IsClosed {z : StepSpace | WeakHit G z.1.1 z.1.2 z.2} := by
  have t {u v w : StepSpace → ℝ} (a : Continuous u) (b : Continuous v) (c : Continuous w) :
      IsClosed {x | u x ∈ uIcc (v x) (w x)} :=
    (isClosed_le (b.inf c) a).inter (isClosed_le a (b.sup c))
  have a : Continuous (fun z : StepSpace => G (shift z.1.1 z.2)) :=
    p.comp (shift_continuous.comp (continuous_fst.fst.prodMk continuous_snd))
  have b : Continuous (fun z : StepSpace => G (shift z.1.2 (-z.2))) :=
    p.comp (shift_continuous.comp (continuous_fst.snd.prodMk continuous_snd.neg))
  have u : Continuous (fun z : StepSpace => G z.1.1) := p.comp continuous_fst.fst
  have v : Continuous (fun z : StepSpace => G z.1.2) := p.comp continuous_fst.snd
  exact (t v.fst.fst u.fst.fst a.fst.fst).inter (t u.fst.snd b.fst.snd v.fst.snd)

theorem local_step (x y : Source) (a : 0 < r) :
    ∀ᶠ z : StepSpace in 𝓝 ((x,y),0), z.1.1 ∈ inside x r ∧ z.1.2 ∈ inside y r ∧ z.2 < r := by
  have t (w : Source) : inside w r ∈ 𝓝 w :=
    (inside_open w _).mem_nhds ⟨0,⟨by linarith,a⟩,shift_zero _⟩
  have l : ∀ᶠ z : StepSpace in 𝓝 ((x,y),0), z.1.1 ∈ inside x r :=
    continuous_fst.fst.continuousAt.preimage_mem_nhds (t x)
  have m : ∀ᶠ z : StepSpace in 𝓝 ((x,y),0), z.1.2 ∈ inside y r :=
    continuous_fst.snd.continuousAt.preimage_mem_nhds (t y)
  exact l.and (m.and (continuous_snd.continuousAt.eventually (eventually_lt_nhds a)))

theorem Drawn.test_near (p : Drawn G D) (x y : Source) :
    ∀ᶠ z : StepSpace in 𝓝 ((x,y),0), 0 < z.2 → StepTest G D z.1.1 z.1.2 z.2 := by
  by_cases e : (G x).1 = (G y).1
  · rcases p.fibers x y e with rfl|⟨k,u⟩
    · obtain ⟨r,t,h⟩ := p.regular.excludes x
      filter_upwards [local_step x x t] with z g d _ m w
      exact False.elim (m (h _ g.1 _ g.2.1 _ ⟨d,g.2.2⟩ w))
    obtain ⟨r,t,h⟩ := p.charts k
    filter_upwards [local_step x y (half_pos t)] with z g d
    rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.test g.1 g.2.1 ⟨d,g.2.2⟩
    exact fun a _ w => False.elim ((a _).2.2.1 (h.reversed g.1 g.2.1 ⟨d,g.2.2⟩ w))
  have a : ¬WeakHit G x y 0 := by
    intro w
    simp only [WeakHit,neg_zero,shift_zero,uIcc_self,mem_singleton_iff] at w
    exact e (Prod.ext w.1.symm w.2)
  exact ((weak_closed p.cont).isOpen_compl.eventually_mem
    (x:=((x,y),0)) a).mono (fun _ g _ _ _ w => (g w).elim)

theorem Drawn.uniform (p : Drawn G D) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, ∀ t ∈ Ioo (0:ℝ) r, StepTest G D x y t := by
  let U := {z : StepSpace | 0 < z.2 → StepTest G D z.1.1 z.1.2 z.2}
  obtain ⟨r,t,h⟩ := tube (isOpen_interior (s:=U))
    (fun z => mem_interior_iff_mem_nhds.mpr (p.test_near z.1 z.2))
  exact ⟨r,t,fun x y u v => interior_subset (h (x,y) u
    ⟨by linarith [v.1],v.2.le⟩) v.1⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
