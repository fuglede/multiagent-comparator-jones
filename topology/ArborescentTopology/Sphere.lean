import ArborescentTopology.Double

/-!
# The four-pointed round sphere

Radial normalization identifies the square bipyramid with the usual
unit sphere x²+y²+z²=1 in real three-space with its product topology.
The coordinate formulas carry the four marked points to the four
corners of the inscribed square in the equator.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open unitInterval

def squares (p : Space) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2 + p.2 ^ 2
abbrev Round := {p : Space // squares p = 1}

def scale (p : Space) (r : ℝ) : Space := ((p.1.1 / r, p.1.2 / r), p.2 / r)
def radius (p : Space) : ℝ := Real.sqrt (squares p)

private theorem squares_nonneg (p : Space) : 0 ≤ squares p :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private theorem squares_pos (p : Pyramid) : 0 < squares p.val := by
  by_contra! h
  unfold squares at h
  have a : p.val.1.1 ^ 2 = 0 := by
    linarith [sq_nonneg p.val.1.1, sq_nonneg p.val.1.2, sq_nonneg p.val.2]
  have b : p.val.1.2 ^ 2 = 0 := by
    linarith [sq_nonneg p.val.1.1, sq_nonneg p.val.1.2, sq_nonneg p.val.2]
  have c : p.val.2 ^ 2 = 0 := by
    linarith [sq_nonneg p.val.1.1, sq_nonneg p.val.1.2, sq_nonneg p.val.2]
  have f := p.prop
  simp [gauge, sq_eq_zero_iff.mp a, sq_eq_zero_iff.mp b, sq_eq_zero_iff.mp c] at f

private theorem radius_pos (p : Pyramid) : 0 < radius p.val :=
  Real.sqrt_pos.mpr (squares_pos p)

private theorem gauge_pos (p : Round) : 0 < gauge p.val := by
  by_contra! h
  unfold gauge at h
  have hx := le_max_left |p.val.1.1| |p.val.1.2|
  have hy := le_max_right |p.val.1.1| |p.val.1.2|
  have a : |p.val.1.1| = 0 := by linarith [abs_nonneg p.val.1.1, abs_nonneg p.val.2]
  have b : |p.val.1.2| = 0 := by linarith [abs_nonneg p.val.1.2, abs_nonneg p.val.2]
  have c : |p.val.2| = 0 := by linarith [abs_nonneg p.val.1.1, abs_nonneg p.val.2]
  have f := p.prop
  simp [squares, abs_eq_zero.mp a, abs_eq_zero.mp b, abs_eq_zero.mp c] at f

private theorem gauge_scale (p : Space) {r : ℝ} (h : 0 < r) :
    gauge (scale p r) = gauge p / r := by
  simp only [scale, gauge, abs_div, abs_of_pos h, max_div_div_right h.le, add_div]

private theorem squares_scale (p : Space) (r : ℝ) :
    squares (scale p r) = squares p / r ^ 2 := by
  simp only [scale, squares, div_pow, add_div]

private theorem cancel (p : Space) {r : ℝ} (h : 0 < r) :
    scale (scale p r) (1 / r) = p := by
  simp [scale, h.ne']

def toRound (p : Pyramid) : Round :=
  ⟨scale p.val (radius p.val), by
    rw [squares_scale, radius, Real.sq_sqrt (squares_nonneg _), div_self (squares_pos p).ne']⟩

def toPyramid (p : Round) : Pyramid :=
  ⟨scale p.val (gauge p.val), by rw [gauge_scale _ (gauge_pos p), div_self (gauge_pos p).ne']⟩

private theorem continuous_scale {X : Type} [TopologicalSpace X] {p : X → Space} {r : X → ℝ}
    (c : Continuous p) (d : Continuous r) (h : ∀ x, 0 < r x) :
    Continuous (fun x => scale (p x) (r x)) :=
  ((c.fst.fst.div d (fun x => (h x).ne')).prodMk
    (c.fst.snd.div d (fun x => (h x).ne'))).prodMk (c.snd.div d (fun x => (h x).ne'))

def radial : Pyramid ≃ₜ Round where
  toFun := toRound
  invFun := toPyramid
  left_inv p := by
    apply Subtype.ext
    change scale (scale p.val _) (gauge (scale p.val (radius p.val))) = p.val
    rw [gauge_scale _ (radius_pos p), p.prop, cancel _ (radius_pos p)]
  right_inv p := by
    apply Subtype.ext
    change scale (scale p.val _) (radius (scale p.val (gauge p.val))) = p.val
    rw [radius, squares_scale, Real.sqrt_div (squares_nonneg _), Real.sqrt_sq (gauge_pos p).le,
      p.prop, Real.sqrt_one, cancel _ (gauge_pos p)]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_scale continuous_subtype_val (by unfold radius squares; fun_prop) radius_pos
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_scale continuous_subtype_val (by unfold gauge; fun_prop) gauge_pos

def sphere : Boundary ≃ₜ Round := double_square.choose.trans radial

theorem sphere_face (z : Sheets) : sphere (face z) = toRound (roof z) := by
  change radial (double_square.choose (face z)) = _
  rw [double_square.choose_spec]
  rfl

def bit (i : Bool) : I := if i then 1 else 0
def mark (z : Bool × Bool) : Boundary := face (false, bit z.1, bit z.2)

private theorem bit_injective : Function.Injective bit := by
  intro i j h
  cases i <;> cases j <;> simp_all [bit]

theorem mark_injective : Function.Injective mark := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  obtain ⟨e, f⟩ := face_coords (i := false) (j := false) (u := bit a) (v := bit b)
    (s := bit c) (t := bit d) h
  exact Prod.ext (bit_injective e) (bit_injective f)

theorem marked_iff (p : Boundary) : Path.Corner p ↔ p ∈ Set.range mark := by
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨(false, false), rfl⟩
    · exact ⟨(false, true), rfl⟩
    · exact ⟨(true, false), rfl⟩
    · exact ⟨(true, true), rfl⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨bit a, bit b, by cases a <;> simp [bit], by cases b <;> simp [bit], rfl⟩

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sphere_mark (a b : Bool) :
    (sphere (mark (a, b))).val = ((sign a / Real.sqrt 2, sign b / Real.sqrt 2), 0) := by
  rw [mark, sphere_face]
  cases a <;> cases b <;>
    norm_num [toRound, roof, scale, radius, squares, height, coord, sign, bit]

end Jones.Arborescent.Pillow.Geometry
