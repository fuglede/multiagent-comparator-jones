import ArborescentTopology.TrailGate

/-!
# A simple route through the open region between two prescribed gates
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

structure Passage (U : Set Plane) (x y v w : Plane) : Prop where
  region : IsOpen U
  start : Gate U x v
  finish : Gate U y (-w)
  first : v.1 + v.2 ≠ 0
  last : w.1 + w.2 ≠ 0
  middle : ∃ V ⊆ U, IsPreconnected V ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), x + t • v ∈ V) ∧ (∀ᶠ t in 𝓝[>] (0:ℝ), y + t • (-w) ∈ V)

theorem Passage.cross (p : Passage U x y v w) : Reaches U x y := by
  obtain ⟨V,b,c,e,g⟩ := p.middle
  obtain ⟨s,a,i⟩ := (e.and (p.start.entry p.first)).exists
  have n : (-w).1 + (-w).2 ≠ 0 := by
    simp only [Prod.fst_neg,Prod.snd_neg,← neg_add,neg_ne_zero]
    exact p.last
  obtain ⟨t,l,j⟩ := (g.and (p.finish.entry n)).exists
  obtain ⟨_,u,f,h⟩ := i.via
  have r := propagate p.region c b a l (f.reaches.step u h)
  obtain ⟨_,z,q,d⟩ := j.symm.via
  exact (r.step (b l) q).step z d

theorem Gate.direction (g : Gate U x v) (p : Route U f l) (k : 0 < l)
    (a : f 0 = x) (t : After f 0 w) : 0 < dot v w := by
  have c := p.cont.tendsto 0
  rw [a] at c
  obtain ⟨u,i,r,b⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 l from
    Ioo_mem_nhdsGT k).and (t.and ((c.eventually g).filter_mono nhdsWithin_le_nhds))).exists
  have h := b.mp (p.inside i)
  rw [zero_add,a] at r
  rw [r,add_sub_cancel_left,dot_scale] at h
  exact pos_of_mul_pos_right h i.1.le

theorem Gate.approach (g : Gate U y (-v)) (p : Route U f l) (k : 0 < l)
    (a : f l = y) (t : Before f l w) : 0 < dot v w := by
  have c : Tendsto (fun u => f (l+u)) (𝓝 0) (𝓝 y) := by
    have d : Continuous (fun u => f (l+u)) := p.cont.comp (continuous_const.add continuous_id)
    simpa [a] using d.tendsto 0
  obtain ⟨u,i,r,b⟩ := ((show ∀ᶠ u in 𝓝[<] (0:ℝ), u ∈ Ioo (-l) 0 from
    Ioo_mem_nhdsLT (neg_lt_zero.mpr k)).and
      (t.and ((c.eventually g).filter_mono nhdsWithin_le_nhds))).exists
  have h := b.mp (p.inside (x:=l+u) ⟨by linarith [i.1],by linarith [i.2]⟩)
  rw [r,a,add_sub_cancel_left,dot_scale,show dot (-v) w = -dot v w by simp [dot,add_comm]] at h
  rw [mul_neg,← neg_mul] at h
  exact pos_of_mul_pos_right h (neg_nonneg.mpr i.2.le)

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
