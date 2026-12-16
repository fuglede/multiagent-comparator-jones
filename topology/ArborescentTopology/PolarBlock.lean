import ArborescentTopology.MatchColors

/-!
# Polar coordinates about the fixed axis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

theorem theta_opposite (b i : Bool) (r : I) :
    theta b i r + phase 1 = theta (!b) (!i) r := by
  have n (v : ℝ) : -phase v = phase (-v) := rfl
  have a (v w : ℝ) : phase v + phase w = phase (v+w) := rfl
  cases b <;> cases i <;> simp only [theta,turnAngle,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_true,ite_false,n,a,SumBall.position] <;> apply phase_iff.mpr
  · exact ⟨0,by push_cast;ring⟩
  · exact ⟨0,by push_cast;ring⟩
  · exact ⟨1,by push_cast;ring⟩
  · exact ⟨1,by push_cast;ring⟩

theorem rim_opposite (a : Angle) : rim (a + phase 1) = oppositeDisk (rim a) := by
  obtain ⟨b,i,r,rfl⟩ := theta_onto a
  rw [theta_opposite,rim_apply,rim_apply]
  apply Subtype.ext
  cases b <;> cases i <;> simp [meridian,sign,bit,oppositeDisk] <;> ring

abbrev Cylinder := (I × I) × Angle

def polar (z : Cylinder) : Block := (contract z.1.1 (rim z.2),z.1.2)

theorem polar_continuous : Continuous polar :=
  (contract_continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (rim_continuous.comp continuous_snd))).prodMk (continuous_snd.comp continuous_fst)

theorem polar_flip (z : Cylinder) :
    polar (z.1,z.2 + phase 1) = Charts.flip (polar z) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [polar,rim_opposite,Charts.flip,oppositeDisk,contract]

theorem polar_radius (z : Cylinder) : SumBall.norm (polar z).1.val = z.1.1.val := by
  rw [polar,SumBall.norm_contract,(rim_boundary _).mpr ⟨z.2,rfl⟩,mul_one]

theorem polar_unique {x y : Cylinder} (t : 0 < y.1.1) (e : polar x = polar y) : x = y := by
  have a : x.1.1 = y.1.1 := Subtype.ext (by rw [← polar_radius,e,polar_radius])
  have b : contract x.1.1 (rim x.2) = contract y.1.1 (rim y.2) := congrArg Prod.fst e
  rw [a] at b
  exact Prod.ext (Prod.ext a (congrArg (fun z : Block => z.2) e))
    (rim_injective (contract_injective (coe_pos.mpr t).ne' b))

theorem polar_onto : Function.Surjective polar := by
  rintro ⟨x,s⟩
  let r := SumBall.norm x.val
  have a : 0 ≤ r := (SumBall.norm_bounds _).1
  rcases a.eq_or_lt with h|h
  · refine ⟨((0,s),0),Prod.ext (Subtype.ext ?_) rfl⟩
    simp [polar,contract,SumBall.norm_zero h.symm]
  have e : |x.val.1 / r| + 2 * |x.val.2 / r| = 2 := by
    rw [abs_div,abs_div,abs_of_pos h,← mul_div_assoc,← add_div,div_eq_iff h.ne']
    unfold r SumBall.norm
    ring
  let d : Diamond := ⟨(x.val.1/r,x.val.2/r),e.le⟩
  have v : SumBall.norm d.val = 1 := by norm_num [SumBall.norm,d,e]
  obtain ⟨w,j⟩ := (rim_boundary _).mp v
  refine ⟨((⟨r,a,(SumBall.norm_bounds _).2⟩,s),w),Prod.ext (Subtype.ext ?_) rfl⟩
  simp [polar,j,contract,d,mul_div_cancel₀ _ h.ne']

theorem polar_nhds {y : Cylinder} (t : 0 < y.1.1) :
    map polar (𝓝 y) = 𝓝 (polar y) := by
  refine le_antisymm polar_continuous.continuousAt ?_
  intro U k
  have a : ∀ x, polar x = polar y → ∀ᶠ u in 𝓝 x, polar u ∈ U :=
    fun x e => polar_unique t e ▸ (show ∀ᶠ u in 𝓝 y, polar u ∈ U from k)
  filter_upwards [nearby polar_continuous.isClosedMap a] with z d
  obtain ⟨x,rfl⟩ := polar_onto z
  exact d x rfl

end Jones.Arborescent.Pillow.Geometry.Comparison
