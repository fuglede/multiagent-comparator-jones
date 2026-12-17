import ArborescentTopology.SharpMinimum

/-!
# Straightening a crossing-free spherical projection by a homogeneous shear
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

variable {K : Set RoundThree}

def radialHeight (g : Space → ℝ) (p : Space) :=
  gauge p * g (times (gauge p)⁻¹ p)

theorem radialHeight_scale (g : Space → ℝ) (p : Space) {t : ℝ} (h : 0 ≤ t) :
    radialHeight g (times t p) = t * radialHeight g p := by
  rcases h.eq_or_lt with rfl|a
  · simp [radialHeight,gauge_times _ le_rfl]
  rw [radialHeight,gauge_times _ h,radialHeight]
  simp only [times,mul_inv_rev,inv_mul_cancel_left₀ a.ne',mul_assoc]

theorem radialHeight_cont {g : Space → ℝ} (d : Continuous g) {m : ℝ} (v : ∀ p, |g p| ≤ m) :
    Continuous (radialHeight g) := by
  have t : Continuous gauge := by unfold gauge;fun_prop
  rw [continuous_iff_continuousAt]
  intro p
  by_cases a : gauge p = 0
  · rw [ContinuousAt,show radialHeight g p = 0 by rw [radialHeight,a,zero_mul]]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have e : Tendsto (fun q => gauge q * m) (𝓝 p) (𝓝 0) := by
      simpa only [Pi.mul_apply,a,zero_mul] using! (t.mul (continuous_const (y := m))).tendsto p
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ e
    filter_upwards with q
    rw [sub_zero,Real.norm_eq_abs,radialHeight,abs_mul,abs_of_nonneg (gauge_nonneg q)]
    exact mul_le_mul_of_nonneg_left (v _) (gauge_nonneg q)
  have f : ContinuousAt (fun q => times (gauge q)⁻¹ q) p := by
    have b := t.continuousAt.inv₀ a
    unfold times
    fun_prop
  exact t.continuousAt.mul (d.continuousAt.comp f)

theorem Projection.injective (h : Projection K 0) : Set.InjOn view K := by
  have e := h.count
  rw [Nat.cast_zero,Set.encard_eq_zero] at e
  intro x a y b t
  by_contra v
  have l : view y ∈ doubles view K := ⟨x,a,y,b,v,t,rfl⟩
  rw [e] at l
  exact l

theorem Projection.height (h : Projection K 0) (c : IsCompact K) :
    ∃ g : Space → ℝ, Continuous g ∧ (∃ m, ∀ p, |g p| ≤ m) ∧
      ∀ x ∈ K, radialHeight g (dropHeight x.val) = x.val.1.2 := by
  have := isCompact_iff_compactSpace.mp c
  let z (x : K) := gauge (dropHeight x.val.val)
  have t : Continuous z := by unfold z gauge dropHeight;fun_prop
  have n (x : K) : z x ≠ 0 := (h.poles _ x.prop).ne'
  let j : K → Space := fun x => view x.val
  have v : Continuous j := by
    change Continuous (fun x : K => times (z x)⁻¹ (dropHeight x.val.val))
    have := t.inv₀ n
    unfold times dropHeight
    fun_prop
  have a : IsClosedEmbedding j :=
    v.isClosedEmbedding (fun x y e => Subtype.ext (h.injective x.prop y.prop e))
  let f : C(K,ℝ) := ⟨fun x => x.val.val.1.2 / z x,
    Continuous.div (by fun_prop) t n⟩
  obtain ⟨m,k⟩ := (isCompact_range f.continuous).bddAbove_image continuous_abs.continuousOn
  have w (x : K) : f x ∈ Set.Icc (-(|m|)) |m| :=
    abs_le.mp ((k ⟨_,Set.mem_range_self x,rfl⟩).trans (le_abs_self _))
  obtain ⟨g,b,u⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding w
    ⟨0,neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩ a
  refine ⟨g,g.continuous,⟨_,fun p => abs_le.mpr (b p)⟩,fun x e => ?_⟩
  change z ⟨x,e⟩ * (g ∘ j) ⟨x,e⟩ = _
  rw [u]
  exact mul_div_cancel₀ _ (n ⟨x,e⟩)

def lowerHeight (g : Space → ℝ) (c : Continuous g) : Four ≃ₜ Four where
  toFun x := (dropHeight x,x.1.2 - g (dropHeight x))
  invFun x := ((x.1.1,x.2 + g x.1),x.1.2)
  left_inv x := Prod.ext (Prod.ext rfl (sub_add_cancel _ _)) rfl
  right_inv x := Prod.ext rfl (add_sub_cancel_right _ _)
  continuous_toFun := by unfold dropHeight;fun_prop
  continuous_invFun := by fun_prop

theorem lower_scale (g : Space → ℝ) (c : Continuous (radialHeight g)) :
    Homogeneous (lowerHeight _ c) := by
  intro t h x
  refine Prod.ext rfl ?_
  change t*x.1.2 - radialHeight g (times t (dropHeight x)) =
    t * (x.1.2 - radialHeight g (dropHeight x))
  rw [radialHeight_scale _ _ h,mul_sub]

theorem Projection.flatten (h : Projection K 0) (c : IsCompact K) :
    ∃ e : RoundThree ≃ₜ RoundThree, ∀ y ∈ e '' K, Comparison.signedHeight y = 0 := by
  obtain ⟨g,b,⟨_,v⟩,f⟩ := h.height c
  let d := radialHeight_cont b v
  let a := euclidean.transport poly _ (lower_scale g d)
  refine ⟨a.trans Three.round,?_⟩
  rintro _ ⟨x,u,rfl⟩
  change -(Three.round.symm (Three.round (a x))).val.2 = 0
  rw [Homeomorph.symm_apply_apply]
  change -((poly.length (lowerHeight _ d x.val))⁻¹ *
    (x.val.1.2 - radialHeight g (dropHeight x.val))) = 0
  rw [f x u,sub_self,mul_zero,neg_zero]

end Jones.Arborescent.Pillow.Geometry.Screen
