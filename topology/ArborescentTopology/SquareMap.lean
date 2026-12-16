import ArborescentTopology.ProjectionCount

/-!
# An explicit change of planar coordinates between square and diamond
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

def clamp (x y : ℝ) := max (-|y|) (min x |y|)

theorem clamp_signed (i j : Bool) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    clamp (sign i * x) (sign j * y) = sign i * min x y := by
  have e : |sign j * y| = y := by cases j <;> simp [sign, abs_of_nonneg b]
  rw [clamp, e]
  cases i <;> simp [sign, min_def, max_def] <;> grind

def pinch (p : Plane) :=
  (p.1 - clamp p.1 p.2 / 2, p.2 - clamp p.2 p.1 / 2)

def widen (p : Plane) :=
  (p.1 + clamp p.1 p.2, p.2 + clamp p.2 p.1)

theorem pinch_signed (i j : Bool) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    pinch (sign i * x, sign j * y) =
      (sign i * planar x y, sign j * planar y x) := by
  simp only [pinch, clamp_signed i j a b, clamp_signed j i b a, planar]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

theorem widen_signed (i j : Bool) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    widen (sign i * x, sign j * y) =
      (sign i * (x + min x y), sign j * (y + min x y)) := by
  simp only [widen, clamp_signed i j a b, clamp_signed j i b a, min_comm y x, mul_add]

theorem signed_abs (x : ℝ) : ∃ i : Bool, sign i * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨true, by simp [sign, abs_of_nonneg h]⟩
  · exact ⟨false, by simp [sign, abs_of_nonpos h]⟩

theorem signed_plane (p : Plane) :
    ∃ (i j : Bool) (x y : ℝ), 0 ≤ x ∧ 0 ≤ y ∧ p = (sign i * x, sign j * y) := by
  obtain ⟨i, a⟩ := signed_abs p.1
  obtain ⟨j, b⟩ := signed_abs p.2
  exact ⟨i, j, _, _, abs_nonneg _, abs_nonneg _, Prod.ext a.symm b.symm⟩

theorem planar_nonneg {x : ℝ} (a : 0 ≤ x) (y : ℝ) : 0 ≤ planar x y := by
  unfold planar
  linarith [min_le_left x y]

def squareMap : Plane ≃ₜ Plane where
  toFun := pinch
  invFun := widen
  left_inv p := by
    obtain ⟨i,j,x,y,a,b,rfl⟩ := signed_plane p
    rw [pinch_signed i j a b, widen_signed i j (planar_nonneg a _) (planar_nonneg b _)]
    have e : min (planar x y) (planar y x) = min x y / 2 := by
      simp only [planar, min_def]
      grind
    rw [e, planar, planar, min_comm y x]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  right_inv p := by
    obtain ⟨i,j,x,y,a,b,rfl⟩ := signed_plane p
    have d := le_min a b
    rw [widen_signed i j a b, pinch_signed i j (add_nonneg a d) (add_nonneg b d)]
    have e (x y : ℝ) : planar (x + min x y) (y + min x y) = x := by
      simp only [planar, min_def]
      grind
    rw [e, min_comm x y, e]
  continuous_toFun := by unfold pinch clamp; fun_prop
  continuous_invFun := by unfold widen clamp; fun_prop

theorem square_radius (p : Plane) :
    |(squareMap p).1| + |(squareMap p).2| = max |p.1| |p.2| := by
  obtain ⟨i,j,x,y,a,b,rfl⟩ := signed_plane p
  have e (i : Bool) : |sign i| = 1 := by cases i <;> simp [sign]
  change |(pinch _).1| + |(pinch _).2| = _
  rw [pinch_signed i j a b]
  simp only [abs_mul, e, one_mul, abs_of_nonneg a, abs_of_nonneg b,
    abs_of_nonneg (planar_nonneg a y), abs_of_nonneg (planar_nonneg b x)]
  rw [planar, planar, min_comm y x]
  linarith [min_add_max x y]

theorem square_times (s : ℝ) (a : 0 ≤ s) (p : Plane) :
    squareMap (s*p.1, s*p.2) = (s*(squareMap p).1, s*(squareMap p).2) := by
  have e (x y : ℝ) : clamp (s*x) (s*y) = s * clamp x y := by
    simp only [clamp, abs_mul, abs_of_nonneg a, mul_max_of_nonneg _ _ a,
      mul_min_of_nonneg _ _ a, mul_neg]
  change pinch _ = (s*(pinch p).1, s*(pinch p).2)
  simp only [pinch, e, Prod.mk.injEq]
  constructor <;> ring

end Jones.Arborescent.Pillow.Geometry.Screen
