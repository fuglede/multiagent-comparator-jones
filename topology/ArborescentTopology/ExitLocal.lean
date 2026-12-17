import ArborescentTopology.ExitSheet

/-!
# Positive local coordinates detected by comparing all small surrounding circles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {F G : Angle → Plane} {l : Pairs → ℝ}

variable {H : Angle → Plane} {m n : ℤ}

open Flatten

def Positive (Q : Plane → Plane) (x : Plane) :=
  Continuous Q ∧ Q x = 0 ∧ (∃ U ∈ 𝓝 x, InjOn Q U) ∧
  ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ l, Compared (Q ∘ Sense.around x r) (Winding.ray r) l

theorem homeo_degree (e : Plane ≃ₜ Plane) : Sense.Degree e (parity (Sense.reverses e)) := by
  cases h : Sense.reverses e
  · exact (Sense.preserved e).mp h
  exact (Sense.reversed e).mp h

theorem translated (x : Plane) (h : 0 < r) :
    Degree (Winding.ray r) (Sense.around x r) 1 :=
  Degree.translate (ray_cont.comp (continuous_const.prodMk continuous_id)) (ray_inj h) x

theorem around_small (x : Plane) {P : Plane → Prop} (k : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ u, P (Sense.around x r u) := by
  apply eventually_nhdsWithin_of_eventually_nhds
  apply Bracket.Model.Ribbon.uniform_test
  intro u
  have t : Continuous (fun p : Angle × ℝ => Sense.around x p.2 p.1) :=
    continuous_const.add (continuous_snd.smul (vector_cont.comp continuous_fst))
  exact (t.tendsto (u,0)).eventually (by simpa [Sense.around] using k)

theorem compatible (k : axial x ≠ 0) :
    ∀ᶠ y in 𝓝 x, 0 < axial x * axial y ∧ (axial x < 0 → stable x y) := by
  have w : Continuous (fun y => axial x * axial y) := by unfold axial;fun_prop
  refine ((w.tendsto x).eventually (lt_mem_nhds (mul_self_pos.mpr k))).and ?_
  by_cases h : axial x < 0
  · have t : x ≠ 0 := by intro e;rw [e] at h;norm_num [axial] at h
    exact (stable_near t).mono (fun _ g _ => g)
  exact Eventually.of_forall fun _ q => (h q).elim

theorem calibrated {p : Plane} {e : Plane ≃ₜ Plane} (k : axial x ≠ 0)
    (j : e (read p x) = 0) (o : Sense.reverses e = decide (axial x < 0)) :
    Positive (e ∘ read p) x := by
  refine ⟨e.continuous.comp (read_cont _),j,?_,?_⟩
  · have c : Continuous (fun y => axial x * axial y) := by unfold axial;fun_prop
    refine ⟨_,(c.tendsto x) (lt_mem_nhds (mul_self_pos.mpr k)),?_⟩
    intro y a z b h
    apply read_inj p _ (e.injective h)
    change 0 < axial x * axial y at a
    change 0 < axial x * axial z at b
    exact (pos_of_mul_pos_right (show 0 < axial x ^ 2 * (axial y * axial z) by
      convert mul_pos a b using 1;ring) (sq_nonneg _))
  filter_upwards [self_mem_nhdsWithin,around_small x (compatible k)] with r h a
  have v := translated x h
  have b := v.chain (read_degree p v.cont v.inj k (fun z => (a z).1) (fun d z => (a z).2 d))
  have g := b.chain (Degree.coordinates (homeo_degree e) b.cont b.inj)
  have l (d : Bool) : parity d * (parity d * 1) = 1 := by cases d <;> norm_num [parity]
  rw [o,l] at g
  exact g.compare (ray_cont.comp (continuous_const.prodMk continuous_id)) (ray_inj h)

theorem Positive.sweeps {Q : Plane → Plane} (h : Positive Q x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ k : Angle → I → Angle,
      (∀ u, Continuous (k u)) ∧
      (∀ u, k u 0 = arg (Q (Sense.around x r u)) ∧ k u 1 = u) ∧
      ∀ u v, Clear (Q ∘ Sense.around x r) u → Clear (Q ∘ Sense.around x r) v →
        u ≠ v → ∀ t, k u t ≠ k v t := by
  filter_upwards [h.2.2.2,self_mem_nhdsWithin] with r b l
  obtain ⟨g,p⟩ := b
  refine ⟨sweep (Q ∘ Sense.around x r) (Winding.ray r) g,fun u => continuous_const.add (phase_quotient.continuous.comp
    (continuous_subtype_val.mul continuous_const)),fun u => ?_,fun u v c d e =>
      p.separate c (ray_clear l u) d (ray_clear l v) e⟩
  exact ⟨(p.ends u).1,(p.ends u).2.trans (arg_ray l _)⟩

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
