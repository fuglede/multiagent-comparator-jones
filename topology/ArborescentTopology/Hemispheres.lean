import ArborescentTopology.ThreeSphere

/-!
# The gluing of two balls is the three-sphere

Both hemispheres are embedded round three-balls. Their only common
points are on the marked sphere, with matching charts. The sum of
the two inclusions is a quotient map.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval

def direction (p : Boundary) : Pyramid := double_square.choose p

theorem direction_continuous : Continuous direction := double_square.choose.continuous

theorem direction_face (z : Sheets) : direction (face z) = roof z :=
  double_square.choose_spec z

def cone (i : Bool) (r : I) (p : Boundary) : Model :=
  ⟨(Ball.times r (direction p).val, if i then - (1 - (r : ℝ)) else 1 - (r : ℝ)), by
    change gauge (Ball.times r (direction p).val) + |_| = 1
    rw [gauge_times _ r.prop.1, (direction p).prop, mul_one]
    split <;> simp only [abs_neg, abs_of_nonneg (sub_nonneg.mpr r.prop.2)] <;> ring⟩

theorem cone_continuous (i : Bool) : Continuous (fun z : I × Boundary => cone i z.1 z.2) := by
  apply Continuous.subtype_mk
  have := direction_continuous
  cases i <;> simp only [Ball.times, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

theorem cone_radius (i : Bool) (r : I) (p : Boundary) :
    gauge (cone i r p).val.1 = (r : ℝ) := by simp [cone, gauge_times _ r.prop.1, (direction p).prop]

theorem cone_eq {i j : Bool} {r s : I} {p q : Boundary} :
    cone i r p = cone j s q ↔ r = s ∧ (r = 0 ∨ p = q) ∧ (i = j ∨ r = 1) := by
  constructor
  · intro h
    have e : r = s := Subtype.ext (by rw [← cone_radius i r p, h, cone_radius])
    subst s
    have g := congrArg Subtype.val h
    simp only [cone, Ball.times, Prod.mk.injEq] at g
    refine ⟨rfl, ?_, ?_⟩
    · by_cases z : r = 0
      · exact Or.inl z
      have n := unitInterval.coe_ne_zero.mpr z
      exact Or.inr (double_square.choose.injective (Subtype.ext
        (Prod.ext (Prod.ext (mul_left_cancel₀ n g.1.1.1)
          (mul_left_cancel₀ n g.1.1.2)) (mul_left_cancel₀ n g.1.2))))
    · cases i <;> cases j <;> first | exact Or.inl rfl | right
      all_goals
        apply Subtype.ext
        have k := g.2
        simp only [Bool.false_eq_true, ite_false, ite_true] at k
        change (r : ℝ) = 1
        linarith
  · rintro ⟨rfl, rfl | rfl, rfl | h⟩
    · exact Subtype.ext (by simp [cone, Ball.times])
    · exact False.elim (zero_ne_one h)
    · rfl
    · subst r; exact Subtype.ext (by simp [cone])

theorem cone_onto (x : Model) : ∃ i r p, cone i r p = x := by
  have e : gauge x.val.1 + |x.val.2| = 1 := x.prop
  obtain ⟨i, hi⟩ : ∃ i : Bool, (if i then -(1 - gauge x.val.1) else 1 - gauge x.val.1) =
      x.val.2 := by
    rcases le_total 0 x.val.2 with a | a
    · rw [abs_of_nonneg a] at e
      exact ⟨false, by simp; linarith⟩
    · rw [abs_of_nonpos a] at e
      exact ⟨true, by simp; linarith⟩
  let r : I := ⟨gauge x.val.1, gauge_nonneg _, by linarith [abs_nonneg x.val.2]⟩
  by_cases z : gauge x.val.1 = 0
  · refine ⟨i, r, mark (false, false), Subtype.ext (Prod.ext ?_ hi)⟩
    change Ball.times (gauge x.val.1) _ = _
    rw [z, gauge_zero z]
    simp [Ball.times]
  have h := lt_of_le_of_ne (gauge_nonneg x.val.1) (Ne.symm z)
  let y : Pyramid := ⟨Ball.times (gauge x.val.1)⁻¹ x.val.1, by
    rw [gauge_times _ (inv_pos.mpr h).le, inv_mul_cancel₀ z]⟩
  refine ⟨i, r, double_square.choose.symm y, Subtype.ext (Prod.ext ?_ hi)⟩
  change Ball.times r (double_square.choose (double_square.choose.symm y)).val = _
  rw [Homeomorph.apply_symm_apply]
  simp [Ball.times, r, y, z]

private def polarBall (x : Ball) := Function.surjInv Ball.pt_onto x

def hem (i : Bool) (x : Ball) := cone i (polarBall x).1 (polarBall x).2

theorem hem_pt (i : Bool) (r : I) (p : Boundary) :
    hem i (Ball.pt r p) = cone i r p := by
  have h := Ball.pt_eq.mp (show Ball.pt (polarBall (Ball.pt r p)).1
      (polarBall (Ball.pt r p)).2 = Ball.pt r p from Function.rightInverse_surjInv Ball.pt_onto _)
  exact cone_eq.mpr ⟨h.1, h.2, Or.inl rfl⟩

attribute [local irreducible] Ball.pt hem

theorem hem_continuous (i : Bool) : Continuous (hem i) := by
  apply Ball.pt_quotient.continuous_iff.mpr
  simp only [Function.comp_def, hem_pt]
  exact cone_continuous i

theorem hem_eq {i j : Bool} {x y : Ball} :
    hem i x = hem j y ↔ x = y ∧ (i = j ∨ ∃ p, Ball.pt 1 p = x) := by
  obtain ⟨⟨r, p⟩, rfl⟩ := Ball.pt_onto x
  obtain ⟨⟨s, q⟩, rfl⟩ := Ball.pt_onto y
  rw [hem_pt, hem_pt, cone_eq, Ball.pt_eq]
  have k : (∃ z, Ball.pt 1 z = Ball.pt r p) ↔ r = 1 :=
    ⟨by rintro ⟨z, h⟩; exact (Ball.pt_eq.mp h).1.symm, by rintro rfl; exact ⟨p, rfl⟩⟩
  rw [k, and_assoc]

theorem hem_embedding (i : Bool) : IsEmbedding (hem i) :=
  ((hem_continuous i).isClosedEmbedding (fun _ _ h => (hem_eq.mp h).1)).isEmbedding

def stitch (z : Bool × Ball) : Model := hem z.1 z.2

theorem stitch_onto : Function.Surjective stitch := by
  intro x
  obtain ⟨i, r, p, rfl⟩ := cone_onto x
  exact ⟨(i, Ball.pt r p), hem_pt _ _ _⟩

theorem stitch_quotient : IsQuotientMap stitch :=
  .of_surjective_continuous stitch_onto (continuous_prod_of_discrete_left.mpr hem_continuous)

instance : CompactSpace Model := stitch_onto.compactSpace stitch_quotient.continuous

end Jones.Arborescent.Pillow.Geometry.Three
