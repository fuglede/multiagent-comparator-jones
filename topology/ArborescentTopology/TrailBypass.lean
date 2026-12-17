import ArborescentTopology.TrailFence

/-!
# A simple compatible replacement that avoids the rest of the projection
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

theorem Gate.restrict (h : Gate U x v) (k : V ∈ 𝓝 x) : Gate (U ∩ V) x v := by
  filter_upwards [h,k] with y j l
  exact ⟨fun a => j.mp a.1,fun a => ⟨j.mpr a,l⟩⟩

theorem Edge.passage (p : Edge F m o a b v w) :
    ∃ U ⊆ room F a b, Passage U (trace F a) (trace F b) v w := by
  obtain ⟨L,h,k,t,g⟩ := p.fence ⟨le_rfl,p.length.le⟩ p.distinct p.left
  obtain ⟨R,j,l,u,f⟩ := p.fence ⟨p.length.le,le_rfl⟩ p.distinct.symm p.right
  refine ⟨(room F a b ∩ L) ∩ R,fun _ e => e.1.1,
    ((room_open p.marked.cont _ _).inter h).inter j,g.restrict (j.mem_nhds l),
    by rw [inter_right_comm];exact f.restrict (h.mem_nhds k),p.first,p.last,?_⟩
  refine ⟨trace F '' Ioo a b,fun _ e => ⟨⟨p.inside e,t e⟩,u e⟩,
    isPreconnected_Ioo.image _ (trace_cont p.marked.cont).continuousOn,?_,?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr p.length),
      (show ∀ᶠ r in 𝓝[>] (0:ℝ), trace F (a+r) = trace F a + r • v from
        p.start.filter_mono nhdsWithin_le_nhds)] with r h e
    exact ⟨_,⟨lt_add_of_pos_right _ h.1,by linarith [h.2]⟩,e⟩
  have q : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by
    simpa using continuous_neg.continuousWithinAt.tendsto (x:= (0:ℝ)) (s:=Ioi 0)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr p.length),q.eventually p.finish] with r h e
  rw [smul_neg,← neg_smul]
  exact ⟨b + -r,⟨by linarith [h.2],by linarith [h.1]⟩,e⟩

theorem Edge.bypass (p : Edge F m o a b v w) :
    ∃ f, Bridge (room F a b) (trace F a) (trace F b) v w a b f := by
  obtain ⟨U,h,t⟩ := p.passage
  obtain ⟨f,g⟩ := t.bridge p.length p.distinct
  exact ⟨f,g.cont,g.simple,g.inside.mono_right h,g.start,g.finish,g.first,g.last,g.corners⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
