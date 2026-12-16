import ArborescentTopology.Hemispheres
import ArborescentTopology.IntervalMove

/-!
# A suspension by the marked sphere, with a distinguished axial circle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval Collapse

def axis : Set Model := {x | x.val.1.1.2 = 0 ∧ x.val.1.2 = 0}

def latitude (x : Model) : I :=
  ⟨(1 - x.val.2)/2, by
    have e : gauge x.val.1 + |x.val.2| = 1 := x.prop
    constructor <;> linarith [gauge_nonneg x.val.1, le_abs_self x.val.2, neg_le_abs x.val.2]⟩

theorem latitude_continuous : Continuous latitude := by
  apply Continuous.subtype_mk
  fun_prop

def breadth (s : I) := 1 - |1 - 2 * (s : ℝ)|

theorem breadth_nonneg (s : I) : 0 ≤ breadth s := by
  rw [breadth, sub_nonneg, abs_le]
  constructor <;> linarith [s.prop.1, s.prop.2]

theorem breadth_zero (s : I) : breadth s = 0 ↔ s = 0 ∨ s = 1 := by
  have a : ((0 : I) : ℝ) = 0 := rfl
  have b : ((1 : I) : ℝ) = 1 := rfl
  simp only [breadth, abs_eq_max_neg, max_def, Subtype.ext_iff, a, b]
  grind

def spoke (s : I) (p : Boundary) : Model :=
  ⟨(Ball.times (breadth s) (direction p).val, 1 - 2 * (s : ℝ)), by
    change gauge (Ball.times (breadth s) _) + |_| = 1
    rw [gauge_times _ (breadth_nonneg s), (direction p).prop, mul_one, breadth]
    ring⟩

theorem spoke_continuous : Continuous (fun z : I × Boundary => spoke z.1 z.2) := by
  apply Continuous.subtype_mk
  have k := direction_continuous
  unfold Ball.times breadth
  fun_prop

theorem latitude_spoke (s : I) (p : Boundary) : latitude (spoke s p) = s :=
  Subtype.ext (by simp [latitude, spoke])

theorem spoke_top {r s : I} (h : 2 * (s : ℝ) = r) (p : Boundary) :
    spoke s p = cone false r p := by
  have e : breadth s = (r : ℝ) := by
    rw [breadth, h, abs_of_nonneg (sub_nonneg.mpr r.prop.2)]
    ring
  exact Subtype.ext (by simp [spoke, cone, h, e])

theorem spoke_bottom {r s : I} (h : 2 * (1 - (s : ℝ)) = r) (p : Boundary) :
    spoke s p = cone true r p := by
  have a : 1 - 2 * (s : ℝ) = -(1 - (r : ℝ)) := by linarith
  have e : breadth s = (r : ℝ) := by
    rw [breadth, a, abs_neg, abs_of_nonneg (sub_nonneg.mpr r.prop.2)]
    ring
  exact Subtype.ext (by simp [spoke, cone, a, e])

theorem spoke_onto : Function.Surjective (fun z : I × Boundary => spoke z.1 z.2) := by
  intro x
  obtain ⟨i, r, p, rfl⟩ := cone_onto x
  cases i
  · let s : I := ⟨(r : ℝ) / 2, by constructor <;> linarith [r.prop.1, r.prop.2]⟩
    exact ⟨(s, p), spoke_top (s := s) (by dsimp [s]; ring) _⟩
  let s : I := ⟨1 - (r : ℝ) / 2, by constructor <;> linarith [r.prop.1, r.prop.2]⟩
  exact ⟨(s, p), spoke_bottom (s := s) (by dsimp [s]; ring) _⟩

theorem spoke_eq {s t : I} {p q : Boundary} :
    spoke s p = spoke t q ↔ s = t ∧ (s = 0 ∨ s = 1 ∨ p = q) := by
  constructor
  · intro h
    have e : s = t := by rw [← latitude_spoke s p, h, latitude_spoke]
    subst t
    refine ⟨rfl, ?_⟩
    by_cases b : breadth s = 0
    · exact ((breadth_zero s).mp b).imp_right Or.inl
    have m := congrArg Subtype.val h
    simp only [spoke, Ball.times, Prod.mk.injEq] at m
    exact Or.inr (Or.inr (double_square.choose.injective (Subtype.ext
      (Prod.ext (Prod.ext (mul_left_cancel₀ b m.1.1.1) (mul_left_cancel₀ b m.1.1.2))
        (mul_left_cancel₀ b m.1.2)))))
  · rintro ⟨rfl, h⟩
    rcases (or_assoc.mpr h) with e | rfl
    · exact Subtype.ext (by simp [spoke, Ball.times, (breadth_zero s).mpr e])
    rfl

theorem spoke_axis (s : I) (p : Boundary) :
    spoke s p ∈ axis ↔ s = 0 ∨ s = 1 ∨
      (direction p).val.1.2 = 0 ∧ (direction p).val.2 = 0 := by
  simp only [axis, Set.mem_ofPred_eq, spoke, Ball.times, mul_eq_zero, breadth_zero]
  tauto

def north := spoke 1 (mark (false, false))
def south := spoke 0 (mark (false, false))

theorem latitude_north (x : Model) : latitude x = 1 ↔ x = north := by
  obtain ⟨⟨s, p⟩, rfl⟩ := spoke_onto x
  rw [latitude_spoke, north, spoke_eq]
  exact ⟨fun h => ⟨h, Or.inr (Or.inl h)⟩, And.left⟩

theorem latitude_south (x : Model) : latitude x = 0 ↔ x = south := by
  obtain ⟨⟨s, p⟩, rfl⟩ := spoke_onto x
  rw [latitude_spoke, south, spoke_eq]
  exact ⟨fun h => ⟨h, Or.inl h⟩, And.left⟩

end Jones.Arborescent.Pillow.Geometry.Three
