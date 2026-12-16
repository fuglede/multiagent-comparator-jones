import ArborescentTopology.Faces

/-!
# Realizing the doubled square as a square bipyramid

The surface max(|x|, |y|) + |z| = 1 has two square charts, each closed.
The two chart maps to the surface and to the pillowcase have exactly
the same fibres. Compactness makes both maps quotient maps.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

/-- Two quotient maps with the same fibres identify their targets. -/
theorem common_quotient {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : X → Z}
    (a : IsQuotientMap f) (b : IsQuotientMap g)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  let u := g ∘ Function.surjInv a.surjective
  let v := f ∘ Function.surjInv b.surjective
  have p (x) : u (f x) = g x :=
    (h _ _).mp (Function.rightInverse_surjInv a.surjective (f x))
  have q (x) : v (g x) = f x :=
    (h _ _).mpr (Function.rightInverse_surjInv b.surjective (g x))
  have ui : Function.LeftInverse v u := by
    intro y
    obtain ⟨x, rfl⟩ := a.surjective y
    rw [p, q]
  have vi : Function.RightInverse v u := by
    intro z
    obtain ⟨x, rfl⟩ := b.surjective z
    rw [q, p]
  have uc : Continuous u := a.continuous_iff.mpr (by rw [show u ∘ f = g from funext p]; exact b.continuous)
  have vc : Continuous v := b.continuous_iff.mpr (by rw [show v ∘ g = f from funext q]; exact a.continuous)
  exact ⟨⟨⟨u, v, ui, vi⟩, uc, vc⟩, p⟩

abbrev Space := Plane × ℝ

def gauge (p : Space) := max |p.1.1| |p.1.2| + |p.2|

abbrev Pyramid := {p : Space // gauge p = 1}

def coord (t : I) := 2 * (t : ℝ) - 1
def height (u v : I) := 1 - max |coord u| |coord v|

private theorem coord_bound (t : I) : |coord t| ≤ 1 := by
  unfold coord
  exact abs_le.mpr ⟨by linarith [t.prop.1], by linarith [t.prop.2]⟩

private theorem coord_eq {u v : I} (h : coord u = coord v) : u = v := by
  unfold coord at h
  exact Subtype.ext (by linarith)

theorem height_nonneg (u v : I) : 0 ≤ height u v :=
  sub_nonneg.mpr (max_le (coord_bound u) (coord_bound v))

private theorem abs_coord_eq (u : I) : |coord u| = 1 ↔ (u : ℝ) = 0 ∨ (u : ℝ) = 1 := by
  unfold coord
  rw [abs_eq (by exact zero_le_one : (0 : ℝ) ≤ 1)]
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith

theorem height_zero (u v : I) : height u v = 0 ↔ Rim u v := by
  rw [height, sub_eq_zero, eq_comm]
  have h : max |coord u| |coord v| = 1 ↔ |coord u| = 1 ∨ |coord v| = 1 := by
    constructor
    · intro e
      rcases le_total |coord u| |coord v| with a | a
      · exact Or.inr ((max_eq_right a).symm.trans e)
      · exact Or.inl ((max_eq_left a).symm.trans e)
    · rintro (e | e)
      · rw [e, max_eq_left (coord_bound v)]
      · rw [e, max_eq_right (coord_bound u)]
  rw [h, abs_coord_eq, abs_coord_eq, or_assoc]
  rfl

def roof (z : Sheets) : Pyramid :=
  ⟨((coord z.2.1, coord z.2.2),
    if z.1 then -height z.2.1 z.2.2 else height z.2.1 z.2.2), by
    simp only [gauge]
    split <;> simp only [abs_neg, abs_of_nonneg (height_nonneg _ _)]
      <;> unfold height <;> ring⟩

theorem roof_continuous : Continuous roof := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  cases i <;> apply Continuous.subtype_mk <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, height, coord] <;> fun_prop

theorem roof_onto : Function.Surjective roof := by
  rintro ⟨⟨⟨x, y⟩, z⟩, h⟩
  change max |x| |y| + |z| = 1 at h
  have a : max |x| |y| ≤ 1 := by linarith [abs_nonneg z]
  obtain ⟨x₀, x₁⟩ := abs_le.mp (max_le_iff.mp a).1
  obtain ⟨y₀, y₁⟩ := abs_le.mp (max_le_iff.mp a).2
  let u : I := ⟨(x + 1) / 2, by constructor <;> linarith⟩
  let v : I := ⟨(y + 1) / 2, by constructor <;> linarith⟩
  have p : coord u = x := by simp only [coord, u]; ring
  have q : coord v = y := by simp only [coord, v]; ring
  have r : height u v = |z| := by rw [height, p, q]; linarith
  rcases le_total 0 z with w | w
  · exact ⟨(false, u, v), Subtype.ext (by simp [roof, p, q, r, abs_of_nonneg w])⟩
  · exact ⟨(true, u, v), Subtype.ext (by simp [roof, p, q, r, abs_of_nonpos w])⟩

theorem roof_eq {i j : Bool} {u v s t : I} :
    roof (i, u, v) = roof (j, s, t) ↔ u = s ∧ v = t ∧ (i = j ∨ Rim u v) := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, c⟩ := (show (coord u = coord s ∧ coord v = coord t) ∧
        (if i then -height u v else height u v) = (if j then -height s t else height s t) by
      simpa only [roof, Prod.mk.injEq] using congrArg Subtype.val h)
    obtain rfl := coord_eq a
    obtain rfl := coord_eq b
    refine ⟨rfl, rfl, ?_⟩
    cases i <;> cases j <;> first | exact Or.inl rfl | right
    all_goals apply (height_zero _ _).mp; simp only [Bool.false_eq_true, ite_false, ite_true] at c; linarith
  · rintro ⟨rfl, rfl, rfl | h⟩
    · rfl
    exact Subtype.ext (by simp [roof, (height_zero _ _).mpr h])

theorem double_square : ∃ e : Boundary ≃ₜ Pyramid, ∀ z, e (face z) = roof z := by
  refine common_quotient face_quotient
    (IsQuotientMap.of_surjective_continuous roof_onto roof_continuous) ?_
  rintro ⟨i, u, v⟩ ⟨j, s, t⟩
  rw [face_eq, roof_eq]

end Jones.Arborescent.Pillow.Geometry
