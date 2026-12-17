import ArborescentTopology.PlanePeriod

/-!
# A continuous longitude in an arbitrarily narrow angular band
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open Winding

variable {F G : Angle → ℝ} {w : Torus → Angle} {r : ℝ}

def traceLoop (F G : Angle → ℝ) (z : Angle) : Torus :=
  (z+phase (F z),phase (G z))

theorem trace_cont (p : Continuous F) (q : Continuous G) : Continuous (traceLoop F G) :=
  (continuous_id.add (phase_quotient.continuous.comp p)).prodMk
    (phase_quotient.continuous.comp q)

theorem factor_lap {f : I → ℝ} (p : Continuous f) (t : f 0 = f 1) :
    ∃ F, Continuous F ∧ ∀ i, F (lap i) = f i :=
  Graph.factor (lap_cont.isClosedMap.isQuotientMap lap_cont lap_onto) p
    (fun _ _ h => lap_factor t h)

theorem bridge_loop {U : Set Plane} {x} (h : JoinedIn U x (across x)) :
    ∃ F G, Continuous F ∧ Continuous G ∧
      ∀ z, ∃ y ∈ U, traceLoop F G z = wrap y := by
  let l := h.somePath
  obtain ⟨F,u,p⟩ := factor_lap (l.continuous.fst.sub (continuous_const.mul
    (show Continuous (fun t : I => (t:ℝ)) from continuous_subtype_val)) :
      Continuous (fun t => (l t).1 - 2*t.val)) (by simp; simp [across])
  obtain ⟨G,v,q⟩ := factor_lap l.continuous.snd (by simp; simp [across])
  refine ⟨F,G,u,v,fun z => ?_⟩
  obtain ⟨i,rfl⟩ := lap_onto z
  refine ⟨l i,h.somePath_mem _,?_⟩
  rw [traceLoop,p,q]
  refine Prod.ext ?_ rfl
  change phase (2*i.val + ((l i).1-2*i.val)) = phase (l i).1
  rw [add_sub_cancel]

def DegreeOne (w : Torus → Angle) :=
  ∃ u : Torus → ℝ, Continuous u ∧ ∀ z, w z = z.2 + phase (u z)

theorem DegreeOne.near (h : DegreeOne w) {S : Set Angle} (p : S ∈ 𝓝 0) :
    ∃ F G, Continuous F ∧ Continuous G ∧ ∀ z, w (traceLoop F G z) ∈ S := by
  obtain ⟨u,j,t⟩ := h
  obtain ⟨r,k,l⟩ := Metric.mem_nhds_iff.mp
    (phase_quotient.continuous.continuousAt (x:=(0:ℝ)) p)
  obtain ⟨_,v⟩ := periodic_strip k j
  obtain ⟨F,G,a,b,g⟩ := bridge_loop v
  refine ⟨F,G,a,b,fun z => ?_⟩
  obtain ⟨y,d,e⟩ := g z
  rw [e,t]
  exact l (show y.2 + u (wrap y) ∈ Metric.ball (0:ℝ) r by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact d)

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
