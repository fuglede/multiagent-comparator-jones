import ArborescentTopology.BendCaps

/-!
# Short disjoint intervals about the visits to a planar point
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

structure Windows (z : α → Angle) (m : Visit n → Angle) (d : ℝ) : Prop where
  pos : 0 < d
  short : d < 1
  split : ∀ i j u v, |u| ≤ d → |v| ≤ d →
    z i + phase u = z j + phase v → i = j
  clear : ∀ i k u, |u| ≤ d → z i + phase u = m k → z i = m k

theorem small_pair {p q : Angle} (e : p ≠ q) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ u v, |u| ≤ d → |v| ≤ d → p + phase u ≠ q + phase v := by
  have c : Continuous (fun x : ℝ × ℝ => p + phase x.1) :=
    continuous_const.add (phase_quotient.continuous.comp continuous_fst)
  have f : Continuous (fun x : ℝ × ℝ => q + phase x.2) :=
    continuous_const.add (phase_quotient.continuous.comp continuous_snd)
  have t : ∀ᶠ x in 𝓝 ((0:ℝ),(0:ℝ)), p + phase x.1 ≠ q + phase x.2 :=
    (isClosed_eq c f).isOpen_compl.eventually_mem
      (by simpa [show phase 0 = 0 from rfl])
  obtain ⟨l,h,g⟩ := Metric.eventually_nhds_iff.mp t
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h)]
    with d k u v b a
  exact g (y:=(u,v)) (by rw [Prod.dist_eq,Real.dist_0_eq_abs,Real.dist_0_eq_abs]
                         exact (max_le b a).trans_lt k)

theorem windows [Finite α] (p : Function.Injective z) (m : Visit n → Angle) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), Windows z m d := by
  have k : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j u v, |u| ≤ d → |v| ≤ d →
      z i + phase u = z j + phase v → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ _ _ _ _ => h
    filter_upwards [small_pair (p.ne h)] with d l u v a b g
    exact (l u v a b g).elim
  have t : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i k u, |u| ≤ d → z i + phase u = m k → z i = m k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : z i = m j
    · exact Eventually.of_forall fun _ _ _ _ => h
    filter_upwards [small_pair h] with d l u a g
    exact (l u 0 a (by simpa using (abs_nonneg _).trans a)
      (by simpa [show phase 0 = 0 from rfl])).elim
  filter_upwards [k,t,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with d b l a h
  exact ⟨a,h,b,l⟩

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
