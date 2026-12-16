import ArborescentTopology.Sphere
import ArborescentTopology.AngleImports
import ArborescentTopology.Drawing

/-!
# The round three-ball with the marked boundary

The closed unit ball lies in real three-space. Radial coordinates are
a quotient map, identifying just the radius-zero directions. Continuous
families of changes of the angular variable descend over the apex.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

abbrev Ball := {p : Space // squares p ≤ 1}

namespace Ball

def times (t : ℝ) (p : Space) : Space := ((t * p.1.1, t * p.1.2), t * p.2)

theorem squares_times (t : ℝ) (p : Space) : squares (times t p) = t ^ 2 * squares p := by
  simp only [squares, times]
  ring

def pt (r : I) (p : Boundary) : Ball :=
  ⟨times r (sphere p).val, by
    rw [squares_times, (sphere p).prop, mul_one, sq]
    exact (mul_le_of_le_one_left r.prop.1 r.prop.2).trans r.prop.2⟩

theorem pt_continuous : Continuous (fun z : I × Boundary => pt z.1 z.2) := by
  apply Continuous.subtype_mk
  unfold times
  fun_prop

theorem pt_radius (r : I) (p : Boundary) : radius (pt r p).val = (r : ℝ) := by
  simp only [pt, radius, squares_times, (sphere p).prop, mul_one, Real.sqrt_sq r.prop.1]

theorem pt_eq {r s : I} {p q : Boundary} :
    pt r p = pt s q ↔ r = s ∧ (r = 0 ∨ p = q) := by
  constructor
  · intro h
    have e : r = s := Subtype.ext (by rw [← pt_radius r p, h, pt_radius])
    subst s
    refine ⟨rfl, ?_⟩
    by_cases z : r = 0
    · exact Or.inl z
    have n := unitInterval.coe_ne_zero.mpr z
    have a := congrArg Subtype.val h
    simp only [pt, times, Prod.mk.injEq] at a
    exact Or.inr (sphere.injective (Subtype.ext (Prod.ext (Prod.ext
      (mul_left_cancel₀ n a.1.1) (mul_left_cancel₀ n a.1.2)) (mul_left_cancel₀ n a.2))))
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Subtype.ext (by simp [pt, times])
    · rfl

theorem pt_onto : Function.Surjective (fun z : I × Boundary => pt z.1 z.2) := by
  intro x
  have n := squares_nonneg x.val
  have s : radius x.val ^ 2 = squares x.val := Real.sq_sqrt n
  by_cases z : squares x.val = 0
  · have a : x.val.1.1 ^ 2 = 0 := by
      unfold squares at z
      linarith [sq_nonneg x.val.1.1, sq_nonneg x.val.1.2, sq_nonneg x.val.2]
    have b : x.val.1.2 ^ 2 = 0 := by
      unfold squares at z
      linarith [sq_nonneg x.val.1.1, sq_nonneg x.val.1.2, sq_nonneg x.val.2]
    have c : x.val.2 ^ 2 = 0 := by
      unfold squares at z
      linarith [sq_nonneg x.val.1.1, sq_nonneg x.val.1.2, sq_nonneg x.val.2]
    refine ⟨(0, mark (false, false)), Subtype.ext ?_⟩
    exact Prod.ext (Prod.ext (by simp [pt, times, sq_eq_zero_iff.mp a])
      (by simp [pt, times, sq_eq_zero_iff.mp b])) (by simp [pt, times, sq_eq_zero_iff.mp c])
  have d : 0 < radius x.val := Real.sqrt_pos.mpr (lt_of_le_of_ne n (Ne.symm z))
  have b : radius x.val ≤ 1 := by
    by_contra! h
    have := mul_lt_mul_of_pos_left h d
    linarith [x.prop]
  let r : I := ⟨radius x.val, d.le, b⟩
  let y : Round := ⟨scale x.val r, by
    rw [squares_scale, show (r : ℝ) ^ 2 = squares x.val from s, div_self z]⟩
  refine ⟨(r, sphere.symm y), Subtype.ext ?_⟩
  change times r (sphere (sphere.symm y)).val = _
  rw [Homeomorph.apply_symm_apply]
  exact Prod.ext (Prod.ext (mul_div_cancel₀ _ d.ne') (mul_div_cancel₀ _ d.ne'))
    (mul_div_cancel₀ _ d.ne')

theorem pt_quotient : IsQuotientMap (fun z : I × Boundary => pt z.1 z.2) :=
  .of_surjective_continuous pt_onto pt_continuous

instance : CompactSpace Ball := pt_onto.compactSpace pt_continuous

theorem boundary (x : Ball) : squares x.val = 1 ↔ ∃ p, pt 1 p = x := by
  constructor
  · intro h
    let y : Round := ⟨x.val, h⟩
    refine ⟨sphere.symm y, Subtype.ext ?_⟩
    change times 1 (sphere (sphere.symm y)).val = _
    rw [Homeomorph.apply_symm_apply]
    simp [times, y]
  · rintro ⟨p, rfl⟩
    simp [pt, squares_times, (sphere p).prop]

private def coords (x : Ball) := Function.surjInv pt_onto x

def act (f : I → Boundary → Boundary) (x : Ball) :=
  pt (coords x).1 (f (coords x).1 (coords x).2)

theorem act_pt (f : I → Boundary → Boundary) (r : I) (p : Boundary) :
    act f (pt r p) = pt r (f r p) := by
  obtain ⟨e, h⟩ := pt_eq.mp (show pt (coords (pt r p)).1 (coords (pt r p)).2 = pt r p
    from Function.rightInverse_surjInv pt_onto _)
  rw [act, e, pt_eq]
  exact ⟨rfl, h.imp (fun k => e ▸ k) (fun k => by rw [k])⟩

attribute [local irreducible] act pt

theorem act_continuous (f : I → I → Boundary → Boundary)
    (h : Continuous (fun z : I × I × Boundary => f z.1 z.2.1 z.2.2)) :
    Continuous (fun z : I × Ball => act (f z.1) z.2) := by
  apply pt_quotient.continuous_lift_prod_right
  simp only [act_pt]
  exact pt_continuous.comp (continuous_snd.fst.prodMk h)

theorem act_slice (f : I → Boundary → Boundary)
    (h : Continuous (fun z : I × Boundary => f z.1 z.2)) : Continuous (act f) := by
  apply pt_quotient.continuous_iff.mpr
  simp only [Function.comp_def, act_pt]
  exact pt_continuous.comp (continuous_fst.prodMk h)

def extend (H : Isotopy Boundary) (τ : I → I → I)
    (h : Continuous (fun z : I × I => τ z.1 z.2)) : Isotopy Ball where
  atTime t := {
    toFun := act (fun r => H.atTime (τ t r))
    invFun := act (fun r => (H.atTime (τ t r)).symm)
    left_inv := by
      intro x
      obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
      rw [act_pt, act_pt, Homeomorph.symm_apply_apply]
    right_inv := by
      intro x
      obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
      rw [act_pt, act_pt, Homeomorph.apply_symm_apply]
    continuous_toFun := act_slice _ (H.forward.comp
      ((h.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd))
    continuous_invFun := act_slice _ (H.backward.comp
      ((h.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)) }
  forward := act_continuous (fun t r => H.atTime (τ t r)) (H.forward.comp
    ((h.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))
  backward := act_continuous (fun t r => (H.atTime (τ t r)).symm) (H.backward.comp
    ((h.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))

end Ball

end Jones.Arborescent.Pillow.Geometry
