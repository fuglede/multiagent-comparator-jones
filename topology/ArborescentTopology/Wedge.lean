import ArborescentTopology.EndDisks

/-!
# A double cone model for the tangle ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

instance : CompactSpace Diamond := polygon_onto.compactSpace polygon_continuous

theorem norm_nonneg (x : Plane) : 0 ≤ norm x := by
  unfold norm
  positivity

theorem norm_zero {x : Plane} (h : norm x = 0) : x = (0, 0) := by
  unfold norm at h
  exact Prod.ext (abs_eq_zero.mp (by linarith [abs_nonneg x.1, abs_nonneg x.2]))
    (abs_eq_zero.mp (by linarith [abs_nonneg x.1, abs_nonneg x.2]))

theorem norm_continuous : Continuous norm := by unfold norm; fun_prop

theorem norm_contract (r : I) (d : Diamond) :
    norm (contract r d).val = (r : ℝ) * norm d.val := by
  simp only [norm, contract, abs_mul, abs_of_nonneg r.prop.1]
  ring

abbrev Wedge := {p : ℝ × Plane // |p.1| + norm p.2 ≤ 1}

private theorem length (i : Bool) (r : I) (d : Diamond) :
    |sign i * ((r : ℝ) - r * norm d.val)| + norm (contract r d).val = r := by
  have b := mul_le_of_le_one_right r.prop.1 (norm_bounds d).2
  rw [norm_contract, abs_mul, abs_of_nonneg (sub_nonneg.mpr b)]
  cases i <;> simp [sign]

abbrev Params := Bool × I × Diamond

def wedgePoint (z : Params) : Wedge :=
  ⟨(sign z.1 * ((z.2.1 : ℝ) - z.2.1 * norm z.2.2.val), (contract z.2.1 z.2.2).val),
   (length ..).le.trans z.2.1.prop.2⟩

def conePoint (z : Params) := Ball.pt z.2.1 (disk z.1 z.2.2)

theorem conePoint_onto : Function.Surjective conePoint := by
  intro x
  obtain ⟨⟨r, p⟩, rfl⟩ := Ball.pt_onto x
  obtain ⟨i, d, rfl⟩ := disk_onto p
  exact ⟨(i, r, d), rfl⟩

theorem wedgePoint_onto : Function.Surjective wedgePoint := by
  rintro ⟨⟨x, y⟩, h⟩
  change |x| + norm y ≤ 1 at h
  let r : I := ⟨|x| + norm y, add_nonneg (abs_nonneg _) (norm_nonneg _), h⟩
  have e : (r : ℝ) = |x| + norm y := rfl
  rcases r.prop.1.eq_or_lt with z | z
  · have a := abs_eq_zero.mp (show |x| = 0 by linarith [abs_nonneg x, norm_nonneg y])
    have b := norm_zero (show norm y = 0 by linarith [abs_nonneg x, norm_nonneg y])
    exact ⟨(true, 0, endpoint true), Subtype.ext (by simp [wedgePoint, a, b, contract])⟩
  let d : Diamond := ⟨(y.1 / r, y.2 / r), by
    simp only [abs_div, abs_of_pos z, ← mul_div_assoc, ← add_div]
    rw [div_le_iff₀ z]
    unfold norm at e
    linarith [abs_nonneg x]⟩
  have k : (contract r d).val = y :=
    Prod.ext (mul_div_cancel₀ _ z.ne') (mul_div_cancel₀ _ z.ne')
  have b : (r : ℝ) - r * norm d.val = |x| := by rw [← norm_contract, k, e]; ring
  obtain ⟨i, a⟩ : ∃ i, sign i * |x| = x := by
    rcases le_total 0 x with l | l
    · exact ⟨true, by simp [sign, abs_of_nonneg l]⟩
    · exact ⟨false, by simp [sign, abs_of_nonpos l]⟩
  exact ⟨(i, r, d), Subtype.ext (Prod.ext (by change sign i * _ = x; rw [b, a]) k)⟩

private theorem signed {i j : Bool} {r u : ℝ} (h : r ≠ 0) :
    sign i * (r - r * u) = sign j * (r - r * u) ↔ i = j ∨ u = 1 := by
  have k : r - r * u = 0 ↔ u = 1 := by
    rw [← mul_one_sub, mul_eq_zero, or_iff_right h, sub_eq_zero, eq_comm]
  cases i <;> cases j <;> simp [sign] <;> grind

theorem fibers (a b : Params) : wedgePoint a = wedgePoint b ↔ conePoint a = conePoint b := by
  obtain ⟨i, r, d⟩ := a
  obtain ⟨j, s, q⟩ := b
  simp only [conePoint, Ball.pt_eq, disk_eq]
  constructor
  · intro h
    have e : r = s := Subtype.ext (by
      have m := congrArg (fun w : Wedge => |w.val.1| + norm w.val.2) h
      simpa only [wedgePoint, length] using m)
    subst s
    refine ⟨rfl, ?_⟩
    by_cases z : r = 0
    · exact Or.inl z
    have n := unitInterval.coe_ne_zero.mpr z
    obtain ⟨p, k⟩ := Prod.mk.inj (congrArg Subtype.val h)
    have f : d = q := contract_injective n (Subtype.ext k)
    subst q
    exact Or.inr ⟨rfl, (signed n).mp p⟩
  · rintro ⟨rfl, rfl | ⟨rfl, h⟩⟩
    · exact Subtype.ext (by simp [wedgePoint, contract])
    rcases h with rfl | h
    · rfl
    exact Subtype.ext (by simp [wedgePoint, h])

attribute [local irreducible] Ball.pt disk

theorem wedge_homeo : ∃ e : Wedge ≃ₜ Ball, ∀ z, e (wedgePoint z) = conePoint z := by
  refine common_quotient (.of_surjective_continuous wedgePoint_onto ?_)
    (.of_surjective_continuous conePoint_onto ?_) fibers
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    apply Continuous.subtype_mk
    unfold norm contract
    fun_prop
  · apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun z : I × Diamond => Ball.pt z.1 (disk i z.2))
    let f : I × Diamond → I × Boundary := fun z => (z.1, disk i z.2)
    have h : Continuous f := continuous_fst.prodMk ((disk_continuous i).comp continuous_snd)
    have k := Ball.pt_continuous.comp h
    exact k

def wedge : Wedge ≃ₜ Ball := wedge_homeo.choose

theorem wedge_point (i : Bool) (r : I) (d : Diamond) :
    wedge (wedgePoint (i, r, d)) = Ball.pt r (disk i d) :=
  wedge_homeo.choose_spec _

end Jones.Arborescent.Pillow.Geometry.SumBall
