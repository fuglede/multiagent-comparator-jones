import ArborescentTopology.TrailSpeed

/-!
# Small collars on which a marked linear germ remains linear
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

variable {q : Angle}

open Sampling Sampling.Cabling Sampling.Cabling.Collar

def anchors (m : Visit n → Angle) (q : Angle) := Insert.insert q (range m)

theorem direction (p : Based F m o q) {z} (h : z ∈ anchors m q) :
    ∃ v, LinearAt F z v ∧ v.1 + v.2 ≠ 0 := by
  rcases h with rfl|⟨⟨i,b⟩,rfl⟩
  · exact ⟨_,p.base,by norm_num⟩
  exact ⟨_,p.axes i b,by cases b <;> norm_num [unitAxis,Sense.line]⟩

theorem near_linear (p : LinearAt F (phase a) v) :
    ∀ᶠ u in 𝓝 (0:ℝ), LinearAt F (phase (a+u)) v := by
  filter_upwards [p,p.eventually_nhds] with u k h
  have g : Tendsto (fun r : ℝ => u+r) (𝓝 0) (𝓝 u) := by
    simpa using (show Continuous (fun r : ℝ => u+r) by fun_prop).tendsto 0
  filter_upwards [g.eventually h] with r j
  change (F (phase a + phase u + phase r)).1 = (F (phase a + phase u)).1 + r • v
  rw [k,add_assoc,show phase u + phase r = phase (u+r) from rfl,j,add_smul,add_assoc]

theorem collar (p : LinearAt F (phase a) v) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ t, |t-a| ≤ d → LinearAt F (phase t) v := by
  obtain ⟨r,k,l⟩ := Metric.eventually_nhds_iff.mp (near_linear p)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds k)]
    with d g t h
  simpa only [add_sub_cancel] using l (y:=t-a) (by rw [Real.dist_0_eq_abs];exact h.trans_lt g)

structure Advance (F G : Angle → Space) (m : Visit n → Angle) (o : Fin n → Bool)
    (q : Angle) : Prop where
  based : Based G m o q
  ambient : Ambient (knot F) (knot G)
  retain : ∀ z, Active F z → Active G z

theorem Advance.trans {H : Angle → Space} (p : Advance F G m o q) (h : Advance G H m o q) :
    Advance F H m o q :=
  ⟨h.based,p.ambient.trans h.ambient,fun z t => h.retain _ (p.retain z t)⟩

theorem stay (p : Based F m o q) (h : Marked G m o)
    (l : ∀ z ∈ anchors m q, Unchanged F G z) :
    Based G m o q := by
  refine ⟨h,p.free,(l _ (mem_insert _ _)).linear p.base,fun i b => ?_⟩
  exact (l _ (mem_insert_of_mem q ⟨(i,b),rfl⟩)).linear (p.axes i b)

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
