import ArborescentTopology.TrailJoins

/-!
# A coordinate increasing on two adjacent linear germs has a uniform local lower speed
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

def rate (a b t : ℝ) := t * (if t < 0 then a else b)

theorem rate_bound (j : 0 < u) (l : s ≤ a) (k : s ≤ b) :
    s*u ≤ rate a b (t+u) - rate a b t := by
  unfold rate
  split_ifs with h g
  · nlinarith
  · linarith
  · have m := mul_le_mul_of_nonneg_left k (le_of_not_gt h)
    have n := mul_le_mul_of_nonpos_left l (show t ≤ 0 by linarith)
    linarith
  nlinarith

theorem from_pair {P : Angle × ℝ → Prop}
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), P (q + phase p.1,p.2)) :
    ∀ᶠ p : Angle × ℝ in 𝓝 (q,0), P p := by
  let f := Prod.map (fun x => q + phase x) (id : ℝ → ℝ)
  have o : IsOpenMap f := ((Homeomorph.addLeft q).isOpenMap.comp
    phase_quotient.isOpenMap).prodMap IsOpenMap.id
  have c : Continuous f :=
    (continuous_const.add phase_quotient.continuous).prodMap continuous_id
  have v : f (0,0) = (q,0) := by simp [f,show phase 0 = 0 from rfl]
  rw [← v,← o.map_nhds_eq c.continuousAt,eventually_map]
  exact h

def Rate (u : Angle → ℝ) (q : Angle) (a b : ℝ) :=
  ∀ᶠ h : ℝ in 𝓝 0, u (q + phase h) = u q + rate a b h

variable {j : Angle → ℝ}

theorem Rate.rise (h : Rate j q a b) (p : 0 < a) (k : 0 < b) : Rise j q := by
  refine ⟨min a b,lt_min p k,from_pair ?_⟩
  have c : Continuous (fun z : ℝ × ℝ => z.1+z.2) := continuous_fst.add continuous_snd
  have d := c.tendsto (0,0)
  rw [zero_add] at d
  filter_upwards [d.eventually h,(continuous_fst.tendsto ((0:ℝ),(0:ℝ))).eventually h]
    with z l m e
  rw [add_assoc,show phase z.1 + phase z.2 = phase (z.1+z.2) from rfl,l,m,add_sub_add_left_eq_sub]
  exact rate_bound e (min_le_left _ _) (min_le_right _ _)

theorem Rate.fast (h : Rate j q a b) (p : 0 < a*b) : Fast j q := by
  rcases mul_pos_iff.mp p with ⟨l,r⟩|⟨l,r⟩
  · exact .inl (h.rise l r)
  apply Or.inr
  apply Rate.rise _ (neg_pos.mpr l) (neg_pos.mpr r)
  filter_upwards [h] with t g
  simp only [Pi.neg_apply,g,rate]
  split <;> ring

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
