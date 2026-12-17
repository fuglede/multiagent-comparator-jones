import ArborescentTopology.TrailCross

/-!
# An injective diagonal path has a monotone coordinate at each corner
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

def Common (v w : Plane) := 0 < v.1 * w.1 ∨ 0 < v.2 * w.2

theorem Common.symm (p : Common v w) : Common w v := by simpa [Common,mul_comm] using p

theorem Common.of_dot (h : 0 < dot v w) : Common v w := by
  unfold dot at h
  by_cases k : 0 < v.1*w.1
  · exact Or.inl k
  exact Or.inr (by linarith)

theorem opposed (h : Slant v) (k : v ≠ 0) (p : Slant w) (q : w ≠ 0)
    (j : ¬Common v w) : ∃ c : ℝ, c < 0 ∧ w = c • v := by
  obtain ⟨a,b⟩ := not_or.mp j
  have l := h.first k
  have d : w.1*v.1 < 0 := by
    rw [mul_comm]
    exact lt_of_le_of_ne (le_of_not_gt a) (mul_ne_zero l (p.first q))
  refine ⟨w.1/v.1,div_neg_iff.mpr (mul_neg_iff.mp d),Prod.ext (div_mul_cancel₀ _ l).symm ?_⟩
  change w.2 = w.1 / v.1 * v.2
  rcases h with t|t <;> rcases p with r|r <;>
    rw [t,r] at b ⊢ <;> simp [div_mul_cancel₀ _ l]
  all_goals exfalso;apply b;nlinarith

theorem no_reverse (p : Route U f l) (h : t ∈ Ioo 0 l)
    (a : Before f t v) (b : After f t w) (k : s < 0) (e : w = s • v) : False := by
  have u : Tendsto (fun r : ℝ => r*s) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s:=Ioi (0:ℝ)) (tendsto_id (x:=𝓝 (0:ℝ)))).mul_const s
    filter_upwards [self_mem_nhdsWithin] with r (j : 0 < r)
    exact mul_neg_of_pos_of_neg j k
  have m : ∀ᶠ r in 𝓝[<] (0:ℝ), r ∈ Ioo (-t) 0 :=
    Ioo_mem_nhdsLT (neg_lt_zero.mpr h.1)
  have n : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (l-t) := Ioo_mem_nhdsGT (sub_pos.mpr h.2)
  obtain ⟨r,⟨c,d⟩,y,z⟩ := ((u.eventually (a.and m)).and (b.and n)).exists
  have j : f (t+r*s) = f (t+r) := by rw [c,y,e,smul_smul]
  have g := p.simple ⟨by linarith [d.1],by linarith [d.2,h.2]⟩
    ⟨by linarith [h.1,z.1],by linarith [z.2]⟩ j
  linarith [d.2,z.1]

def Corner (f : ℝ → Plane) (t : ℝ) :=
  ∃ v w, Before f t v ∧ After f t w ∧ Common v w

theorem Route.corner (p : Route U f l) (h : t ∈ Ioo 0 l) : Corner f t := by
  obtain ⟨v,a,b,c⟩ := p.left _ ⟨h.1,h.2.le⟩
  obtain ⟨w,k,y,g⟩ := p.right _ ⟨h.1.le,h.2⟩
  refine ⟨v,w,c,g,?_⟩
  by_contra l
  obtain ⟨_,i,j⟩ := opposed a b k y l
  exact no_reverse p h c g i j

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
