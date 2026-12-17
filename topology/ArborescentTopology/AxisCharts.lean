import ArborescentTopology.AxisSense

/-!
# Independence of the local crossing chart for a traversal
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Periods
open scoped Classical

namespace Sense

variable {F G : Plane ≃ₜ Plane} {m n : ℤ} {X : Type} [TopologicalSpace X]

open LocalCrossing

variable {K : Set RoundThree} {k : ℕ} {u : Angle ≃ₜ K} {D : Crossings K k} {i : Fin k}

def RunsOn (u : Angle ≃ₜ K) (x : K) (F : Plane ≃ₜ Plane) (b : Bool) :=
  ∃ f : I → K, Ordered u f ∧ f Patch.half = x ∧
    ∀ t, (view (f t).val).1 = F (LocalCrossing.axis b t)

def Chart (u : Angle ≃ₜ K) (D : Crossings K k) (i : Fin k) (F : Plane ≃ₜ Plane) :=
  ∀ b, RunsOn u (D.atVisit (i,b)) F b

theorem coord_side {t : I} :
    (LocalCrossing.coord t < 0 ↔ t < Patch.half) ∧ (0 < LocalCrossing.coord t ↔ Patch.half < t) := by
  change (2*t.val-1 < 0 ↔ t.val < (1:ℝ)/2) ∧ (0 < 2*t.val-1 ↔ (1:ℝ)/2 < t.val)
  constructor <;> constructor <;> intro h <;> linarith

theorem coord_compare {t s : I} (a : t < Patch.half ↔ s < Patch.half) (b : Patch.half < t ↔ Patch.half < s)
    (h : LocalCrossing.coord t ≠ 0) : 0 < LocalCrossing.coord t * LocalCrossing.coord s := by
  rcases lt_or_gt_of_ne h with v|v
  · exact mul_pos_of_neg_of_neg v (coord_side.1.mpr (a.mp (coord_side.1.mp v)))
  exact mul_pos v (coord_side.2.mpr (b.mp (coord_side.2.mp v)))

theorem coord_image {p : I → Prop} (h : ∀ᶠ t in 𝓝 Patch.half, p t) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∃ t, LocalCrossing.coord t = x ∧ p t := by
  let f (z : ℝ) : I := Set.projIcc (0:ℝ) 1 zero_le_one ((z+1)/2)
  have c : Continuous f := by unfold f;fun_prop
  have v : f 0 = Patch.half := by ext;norm_num [f,projIcc,Patch.half]
  have k : Tendsto f (𝓝 0) (𝓝 Patch.half) := v ▸ c.continuousAt (x := 0)
  filter_upwards [k.eventually h,Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) zero_lt_one] with x a m
  have q : (x+1)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [m.1],by linarith [m.2]⟩
  refine ⟨f x,?_,a⟩
  unfold LocalCrossing.coord f
  rw [projIcc_of_mem _ q]
  dsimp only
  ring

theorem same_direction {f g : I → K} (a : Ordered u f) (b : Ordered u g) (j : f Patch.half = g Patch.half) :
    ∀ᶠ t in 𝓝 Patch.half, ∃ s, f t = g s ∧ (t < Patch.half ↔ s < Patch.half) ∧ (Patch.half < t ↔ Patch.half < s) := by
  obtain ⟨l,c,d,p⟩ := a
  obtain ⟨r,h,e,w⟩ := b
  let v (t) := l t - l Patch.half + r Patch.half
  have q : Continuous v := (c.sub continuous_const).add continuous_const
  have z : v Patch.half = r Patch.half := by simp [v]
  have x : phase (l Patch.half) = phase (r Patch.half) := u.injective ((p _).trans (j.trans (w _).symm))
  have y : Icc (r 0) (r 1) ∈ 𝓝 (v Patch.half) := by
    rw [z]
    exact Icc_mem_nhds (e Bracket.half_inside.1) (e Bracket.half_inside.2)
  filter_upwards [q.continuousAt y] with t k
  obtain ⟨s,a⟩ := intermediate_value_univ 0 1 h k
  refine ⟨s,?_,?_,?_⟩
  · rw [← p,← w,a]
    change u (phase (l t)) = u (phase (l t) - phase (l Patch.half) + phase (r Patch.half))
    rw [x,sub_add_cancel]
  · rw [← d.lt_iff_lt,← e.lt_iff_lt,a]
    unfold v
    constructor <;> intro m <;> linarith
  rw [← d.lt_iff_lt,← e.lt_iff_lt,a]
  unfold v
  constructor <;> intro m <;> linarith

theorem Chart.aligned (a : Chart u D i F) (b : Chart u D i G) : Aligned (F.trans G.symm) := by
  have q (z) : ∀ᶠ t in 𝓝 Patch.half, ∃ s,
      (F.trans G.symm) (LocalCrossing.axis z t) = LocalCrossing.axis z s ∧
      (LocalCrossing.coord t ≠ 0 → 0 < LocalCrossing.coord t * LocalCrossing.coord s) := by
    obtain ⟨f,c,h,p⟩ := a z
    obtain ⟨g,d,k,r⟩ := b z
    filter_upwards [same_direction c d (h.trans k.symm)] with t l
    obtain ⟨s,v,x,y⟩ := l
    exact ⟨s,by rw [Homeomorph.trans_apply,← p,v,r,G.symm_apply_apply],coord_compare x y⟩
  constructor
  · obtain ⟨f,_,h,p⟩ := a false
    obtain ⟨g,_,k,r⟩ := b false
    rw [Homeomorph.trans_apply,← axis_half false,← p,h,← k,r,G.symm_apply_apply]
  intro z
  filter_upwards [coord_image (q z)] with x k
  obtain ⟨t,rfl,s,l,r⟩ := k
  exact ⟨LocalCrossing.coord s,l,r⟩

theorem Chart.unique (a : Chart u D i F) (b : Chart u D i G) : reverses F = reverses G := by
  have t := preserves (a.aligned b) (b.aligned a)
  rw [product,inverse] at t
  cases h : reverses F <;> cases j : reverses G <;> simp [h,j] at t ⊢

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
