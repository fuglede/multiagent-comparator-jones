import ArborescentTopology.Transfer

/-!
# Swapping the two balls

In the polyhedral model interchange the hemispheres while reflecting
the first coordinate. A half rotation in the first and fourth
coordinates is a product of six shears. The resulting ambient
isotopy exchanges the numerator factors with exactly the J charts.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open unitInterval

private def xSlide (s : ℝ) (x : Four) : Four :=
  (((x.1.1.1 + s * x.2, x.1.1.2), x.1.2), x.2)

private def tSlide (s : ℝ) (x : Four) : Four := (x.1, x.2 - s * x.1.1.1)

private def X : Isotopy Four where
  atTime t := {
    toFun := xSlide t
    invFun := xSlide (-(t : ℝ))
    left_inv x := by simp [xSlide]
    right_inv x := by simp [xSlide]
    continuous_toFun := by unfold xSlide; fun_prop
    continuous_invFun := by unfold xSlide; fun_prop }
  forward := by
    change Continuous (fun z : I × Four => xSlide z.1 z.2)
    unfold xSlide
    fun_prop
  backward := by
    change Continuous (fun z : I × Four => xSlide (-(z.1 : ℝ)) z.2)
    unfold xSlide
    fun_prop

private def T : Isotopy Four where
  atTime t := {
    toFun := tSlide t
    invFun := tSlide (-(t : ℝ))
    left_inv x := by simp [tSlide]
    right_inv x := by simp [tSlide]
    continuous_toFun := by unfold tSlide; fun_prop
    continuous_invFun := by unfold tSlide; fun_prop }
  forward := by
    change Continuous (fun z : I × Four => tSlide z.1 z.2)
    unfold tSlide
    fun_prop
  backward := by
    change Continuous (fun z : I × Four => tSlide (-(z.1 : ℝ)) z.2)
    unfold tSlide
    fun_prop

private def quarterXT := X.compose (T.compose X)
private def halfXT := quarterXT.compose quarterXT

private theorem homogeneous (s : I) : Homogeneous (halfXT.atTime s) := by
  have a : Homogeneous (quarterXT.atTime s) := by
    intro t _ x
    change xSlide s (tSlide s (xSlide s (dilate t x))) = dilate t (xSlide s (tSlide s (xSlide s x)))
    simp only [xSlide, tSlide, dilate, Ball.times, mul_add, mul_sub, mul_left_comm (s : ℝ) t]
  intro t h x
  exact (congrArg (quarterXT.atTime s) (a t h x)).trans (a t h _)

private def changeSigns (x : Four) : Four := (((-x.1.1.1, x.1.1.2), x.1.2), -x.2)

private theorem half_end (x : Four) : halfXT.atTime 1 x = changeSigns x := by
  have a (p : Four) : quarterXT.atTime 1 p =
      (((p.2, p.1.1.2), p.1.2), -p.1.1.1) := by
    change xSlide 1 (tSlide 1 (xSlide 1 p)) = _
    simp only [xSlide, tSlide, Prod.mk.injEq]
    constructor
    · exact ⟨⟨by ring, trivial⟩, trivial⟩
    · ring
  change quarterXT.atTime 1 (quarterXT.atTime 1 x) = _
  rw [a, a]
  rfl

def exchange : Isotopy Model := poly.lift halfXT homogeneous

theorem exchange_start (x : Model) : exchange.atTime 0 x = x := by
  have a : halfXT.atTime 0 x.val = x.val := by
    have e (y : Four) : quarterXT.atTime 0 y = y := by
      change xSlide 0 (tSlide 0 (xSlide 0 y)) = _
      simp [xSlide, tSlide]
    exact (e _).trans (e _)
  apply Subtype.ext
  change dilate (poly.length (halfXT.atTime 0 x.val))⁻¹ (halfXT.atTime 0 x.val) = _
  rw [a, x.prop, inv_one, dilate_one]

private theorem exchange_end (x : Model) : (exchange.atTime 1 x).val = changeSigns x.val := by
  have a : poly.length (changeSigns x.val) = 1 := by
    simpa only [poly, changeSigns, gauge, abs_neg] using x.prop
  change dilate (poly.length (halfXT.atTime 1 x.val))⁻¹ (halfXT.atTime 1 x.val) = _
  rw [half_end, a, inv_one, dilate_one]

private theorem reflect_face (b : Bool) (u v : I) :
    reflect (face (b, u, v)) = face (b, σ u, v) := by
  cases b
  · exact reflection_proj ((u : ℝ), (v : ℝ))
  · change onSphere reflection (proj (-(u : ℝ), (v : ℝ))) = proj (-((σ u : I) : ℝ), (v : ℝ))
    rw [reflection_proj]
    refine proj_eq.mpr ⟨⟨1, 0⟩, Or.inl ?_⟩
    simp [period, Pillow.J, coe_symm_eq]
    ring

private theorem reflect_direction (p : Boundary) :
    (direction (reflect p)).val =
      ((-(direction p).val.1.1, (direction p).val.1.2), (direction p).val.2) := by
  obtain ⟨⟨i, u, v⟩, rfl⟩ := face_onto p
  have a : coord (σ u) = -coord u := by rw [coord, coord, coe_symm_eq]; ring
  rw [reflect_face, direction_face, direction_face]
  simp [roof, height, a]

theorem exchange_hem (i : Bool) (x : Ball) :
    exchange.atTime 1 (hem i x) = hem (!i) (Ball.coneMap reflect x) := by
  obtain ⟨⟨r, p⟩, rfl⟩ := Ball.pt_onto x
  rw [Ball.coneMap_pt, hem_pt, hem_pt]
  apply Subtype.ext
  rw [exchange_end]
  cases i <;> simp [changeSigns, cone, Ball.times, reflect_direction]

theorem numerator_swap (A B : Set Ball) : Ambient (numerator A B) (numerator B A) := by
  have e (x : Ball) : Ball.coneMap reflect (Ball.coneMap reflect x) = x := by
    obtain ⟨⟨r, p⟩, rfl⟩ := Ball.pt_onto x
    rw [Ball.coneMap_pt, Ball.coneMap_pt]
    exact congrArg (Ball.pt r) (reflection_twice p)
  refine ⟨exchange, exchange_start, ?_⟩
  simp only [numerator, link, Set.image_union, Set.image_image, exchange_hem, e, Bool.not_false,
    Bool.not_true, Set.union_comm]

end Jones.Arborescent.Pillow.Geometry.Three
