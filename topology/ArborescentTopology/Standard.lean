import ArborescentTopology.Paste

/-!
# The standard closure in coordinates

Place the horizontal matching in the first ball and the vertical one
in the second. In the polyhedral three-sphere the resulting curve
lies in z=0. It has four arcs at height ±1/2 and four radial joins.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open unitInterval

def vertical (b : Bool) (t : I) := face (false, bit b, t)

theorem vertical_lines :
    lines ⟨0, 1⟩ = {p | ∃ b t, vertical b t = p} := by
  let g : M.Marking := ⟨M.turn, ⟨0, 1⟩⟩
  have d : g.linearPart.det = 1 := by decide
  have v : V.Projective (g.linearPart.act ⟨1, 0⟩) ⟨0, 1⟩ := Or.inr rfl
  have e (b : Bool) (t : I) : onSphere g (horizontal b t) = vertical b (σ t) :=
    (quarter (t : ℝ) (bit b : ℝ)).1
  rw [← lines_sign v, ← affine_lines g d, horizontal_lines]
  ext p
  constructor
  · rintro ⟨_, ⟨b, t, rfl⟩, rfl⟩
    exact ⟨b, σ t, (e b t).symm⟩
  · rintro ⟨b, t, rfl⟩
    exact ⟨_, ⟨b, σ t, rfl⟩, by rw [e, symm_symm]⟩

private theorem abs_bit (u : I) : |coord u| = 1 ↔ ∃ b, u = bit b := by
  rw [abs_coord_eq]
  constructor
  · rintro (e | e)
    · exact ⟨false, Subtype.ext e⟩
    · exact ⟨true, Subtype.ext e⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp [bit]

theorem horizontal_iff (p : Boundary) :
    p ∈ lines ⟨1, 0⟩ ↔ |(direction p).val.1.2| = 1 := by
  rw [horizontal_lines]
  constructor
  · rintro ⟨b, t, rfl⟩
    rw [horizontal, direction_face]
    exact (abs_bit (bit b)).mpr ⟨b, rfl⟩
  · obtain ⟨⟨i, u, v⟩, rfl⟩ := face_onto p
    rw [direction_face]
    intro h
    obtain ⟨b, rfl⟩ := (abs_bit v).mp h
    refine ⟨b, u, face_eq.mpr ⟨rfl, rfl, Or.inr ?_⟩⟩
    cases b <;> simp [Rim, bit]

theorem vertical_iff (p : Boundary) :
    p ∈ lines ⟨0, 1⟩ ↔ |(direction p).val.1.1| = 1 := by
  rw [vertical_lines]
  constructor
  · rintro ⟨b, t, rfl⟩
    rw [vertical, direction_face]
    exact (abs_bit (bit b)).mpr ⟨b, rfl⟩
  · obtain ⟨⟨i, u, v⟩, rfl⟩ := face_onto p
    rw [direction_face]
    intro h
    obtain ⟨b, rfl⟩ := (abs_bit u).mp h
    refine ⟨b, v, face_eq.mpr ⟨rfl, rfl, Or.inr ?_⟩⟩
    cases b <;> simp [Rim, bit]

theorem corner_iff (p : Boundary) : Path.Corner p ↔
    |(direction p).val.1.1| = 1 ∧ |(direction p).val.1.2| = 1 := by
  rw [marked_iff]
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    rw [mark, direction_face]
    exact ⟨(abs_bit (bit i)).mpr ⟨i, rfl⟩, (abs_bit (bit j)).mpr ⟨j, rfl⟩⟩
  · obtain ⟨⟨i, u, v⟩, rfl⟩ := face_onto p
    rw [direction_face]
    rintro ⟨a, b⟩
    obtain ⟨j, rfl⟩ := (abs_bit u).mp a
    obtain ⟨k, rfl⟩ := (abs_bit v).mp b
    refine ⟨(j, k), face_eq.mpr ⟨rfl, rfl, Or.inr ?_⟩⟩
    cases j <;> simp [Rim, bit]

theorem slope_pt (d : V) (r : I) (p : Boundary) :
    Ball.pt r p ∈ Ball.slope d ↔
      (r = Patch.half ∧ p ∈ lines d) ∨ (Patch.half ≤ r ∧ Path.Corner p) := by
  have n : Patch.half ≠ 0 := by
    intro e
    have := congrArg Subtype.val e
    norm_num [Patch.half] at this
  constructor
  · rintro (⟨q, h, e⟩ | ⟨s, hs, q, h, e⟩)
    · obtain ⟨k, u⟩ := Ball.pt_eq.mp e
      exact Or.inl ⟨k.symm, u.resolve_left n ▸ h⟩
    · obtain ⟨k, u⟩ := Ball.pt_eq.mp e
      have m : s ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne bot_le (Ne.symm n)) hs).ne'
      exact Or.inr ⟨k ▸ hs, u.resolve_left m ▸ h⟩
  · rintro (⟨rfl, h⟩ | ⟨a, h⟩)
    · exact Or.inl ⟨p, h, rfl⟩
    · exact Or.inr ⟨r, a, p, h, rfl⟩

theorem slope_boundary (d : V) (p : Boundary) : Ball.pt 1 p ∈ Ball.slope d ↔ Path.Corner p := by
  rw [slope_pt]
  have h : (1 : I) ≠ Patch.half := by
    intro e
    have := congrArg Subtype.val e
    norm_num [Patch.half] at this
  simp [h, show Patch.half ≤ 1 from le_top]

def reference : Set Model := link (Ball.slope ⟨1, 0⟩) (Ball.slope ⟨0, 1⟩)

theorem reference_hem (i : Bool) (x : Ball) :
    hem i x ∈ reference ↔ x ∈ Ball.slope (if i then ⟨0, 1⟩ else ⟨1, 0⟩) := by
  constructor
  · rintro (⟨y, h, e⟩ | ⟨y, h, e⟩) <;> obtain ⟨rfl, rfl | ⟨p, rfl⟩⟩ := hem_eq.mp e
    · exact h
    · rw [slope_boundary] at h ⊢; exact h
    · exact h
    · rw [slope_boundary] at h ⊢; exact h
  · intro h
    cases i
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x, h, rfl⟩

def Profile (u v t : ℝ) : Prop :=
  (u ≤ v ∧ t = v) ∨ (v ≤ u ∧ t = -u) ∨ (u = v ∧ |t| ≤ u)

def Standard (x : Four) : Prop := x.1.2 = 0 ∧ Profile |x.1.1.1| |x.1.1.2| x.2

private theorem profile_criterion {r u v a : ℝ}
    (hu : 0 ≤ u) (_hv : 0 ≤ v) (ha : 0 ≤ a) (h : max u v + a = r) (hr : r ≤ 1) :
    (a = 0 ∧ Profile u v (1 - r)) ↔
      (r = 1 / 2 ∧ v = r) ∨ (1 / 2 ≤ r ∧ u = r ∧ v = r) := by
  rw [Profile, abs_of_nonneg (sub_nonneg.mpr hr)]
  rw [max_def] at h
  grind

private theorem profile_swap (u v t : ℝ) : Profile u v (-t) ↔ Profile v u t := by
  simp only [Profile, abs_neg]
  grind

theorem standard_iff (x : Model) : Standard x.val ↔ x ∈ reference := by
  obtain ⟨i, r, p, rfl⟩ := cone_onto x
  have e := cone_radius i r p
  let u := |(cone i r p).val.1.1.1|
  let v := |(cone i r p).val.1.1.2|
  have k : max u v + |(cone i r p).val.1.2| = (r : ℝ) := e
  have a : ∀ y : ℝ, 1 / 2 ≤ (r : ℝ) → (|(r : ℝ) * y| = r ↔ |y| = 1) := by
    intro y h
    rw [abs_mul, abs_of_nonneg r.prop.1]
    exact ⟨fun f => mul_left_cancel₀ (by linarith : (r : ℝ) ≠ 0) (f.trans (mul_one _).symm),
      fun f => by rw [f, mul_one]⟩
  have j : r = Patch.half ↔ (r : ℝ) = 1 / 2 := Subtype.ext_iff
  have d : Patch.half ≤ r ↔ 1 / 2 ≤ (r : ℝ) := Iff.rfl
  have hu : 0 ≤ u := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have g : 1 / 2 ≤ (r : ℝ) → (u = r ↔ |(direction p).val.1.1| = 1) := a _
  have f : 1 / 2 ≤ (r : ℝ) → (v = r ↔ |(direction p).val.1.2| = 1) := a _
  rw [Standard, ← abs_eq_zero, ← hem_pt i r p, reference_hem, slope_pt, j, d, corner_iff,
    hem_pt]
  cases i
  · simp only [Bool.false_eq_true, ite_false, horizontal_iff]
    change ( _ ∧ Profile u v (1 - (r : ℝ))) ↔ _
    rw [profile_criterion hu hv (abs_nonneg _) k r.prop.2]
    grind
  · simp only [ite_true, vertical_iff]
    change ( _ ∧ Profile u v (-(1 - (r : ℝ)))) ↔ _
    rw [profile_swap, profile_criterion hv hu (abs_nonneg _)
      (by rw [max_comm]; exact k) r.prop.2]
    grind

end Jones.Arborescent.Pillow.Geometry.Three
