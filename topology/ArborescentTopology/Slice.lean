import ArborescentTopology.Wedge

/-!
# Ball coordinates by slices, with just the rim collapsed
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

def coord (s : I) (d : Diamond) : Wedge :=
  ⟨((2 * (s : ℝ) - 1) * (1 - norm d.val), d.val), by
    have a : |2 * (s : ℝ) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [s.prop.1], by linarith [s.prop.2]⟩
    have b := sub_nonneg.mpr (norm_bounds d).2
    rw [abs_mul, abs_of_nonneg b]
    linarith [mul_le_of_le_one_left b a]⟩

def slice (s : I) (d : Diamond) := wedge (coord s d)

attribute [local irreducible] Ball.pt wedge

theorem slice_end (i : Bool) (d : Diamond) :
    slice (bit i) d = Ball.pt 1 (disk i d) := by
  rw [slice, ← wedge_point]
  apply congrArg wedge
  apply Subtype.ext
  cases i <;> norm_num [bit, coord, wedgePoint, sign, contract_one]

theorem slice_eq {s t : I} {d e : Diamond} :
    slice s d = slice t e ↔ d = e ∧ (s = t ∨ norm d.val = 1) := by
  rw [slice, slice, wedge.injective.eq_iff]
  simp only [Subtype.ext_iff, coord, Prod.mk.injEq]
  constructor
  · rintro ⟨h, rfl'⟩
    rw [← rfl'] at h
    rcases mul_eq_mul_right_iff.mp h with k | k
    · exact ⟨rfl', Or.inl (by linarith)⟩
    · exact ⟨rfl', Or.inr (by linarith)⟩
  · rintro ⟨h, p | p⟩ <;> simp [← h, p]

theorem slice_continuous : Continuous (fun z : I × Diamond => slice z.1 z.2) := by
  apply wedge.continuous.comp
  apply Continuous.subtype_mk
  unfold norm
  fun_prop

theorem slice_onto : Function.Surjective (fun z : I × Diamond => slice z.1 z.2) := by
  intro b
  obtain ⟨⟨⟨x, y⟩, h⟩, rfl⟩ := wedge.surjective b
  change |x| + norm y ≤ 1 at h
  have a : norm y ≤ 1 := by linarith [abs_nonneg x]
  let d : Diamond := ⟨y, by unfold norm at a; linarith⟩
  suffices ∃ s : I, (2 * (s : ℝ) - 1) * (1 - norm y) = x by
    obtain ⟨s, e⟩ := this
    exact ⟨(s, d), congrArg wedge (Subtype.ext (Prod.ext e rfl))⟩
  rcases a.eq_or_lt with k | k
  · have z := abs_eq_zero.mp (show |x| = 0 by linarith [abs_nonneg x])
    exact ⟨0, by simp [z, k]⟩
  have u := sub_pos.mpr k
  have m : |x / (1 - norm y)| ≤ 1 := by
    rw [abs_div, abs_of_pos u, div_le_iff₀ u]
    linarith
  obtain ⟨l, r⟩ := abs_le.mp m
  refine ⟨⟨(x / (1 - norm y) + 1) / 2, by constructor <;> linarith⟩, ?_⟩
  dsimp only
  rw [show 2 * ((x / (1 - norm y) + 1) / 2) - 1 = x / (1 - norm y) by ring]
  exact div_mul_cancel₀ _ u.ne'

theorem slice_quotient : IsQuotientMap (fun z : I × Diamond => slice z.1 z.2) :=
  .of_surjective_continuous slice_onto slice_continuous

theorem slice_boundary {s : I} {d : Diamond} :
    (∃ p, Ball.pt 1 p = slice s d) ↔ s = 0 ∨ s = 1 ∨ norm d.val = 1 := by
  constructor
  · rintro ⟨p, h⟩
    obtain ⟨i, e, rfl⟩ := disk_onto p
    rw [← slice_end, slice_eq] at h
    obtain ⟨rfl, h | h⟩ := h
    · cases i <;> simp [← h, bit]
    exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | h)
    · exact ⟨_, (slice_end false d).symm⟩
    · exact ⟨_, (slice_end true d).symm⟩
    exact ⟨_, (slice_end false d).symm.trans (slice_eq.mpr ⟨rfl, Or.inr h⟩)⟩

def flip (z : Wedge) : Wedge := ⟨(-z.val.1, z.val.2), by simpa using z.prop⟩

theorem reflect_wedge (z : Wedge) : Ball.coneMap reflect (wedge z) = wedge (flip z) := by
  obtain ⟨⟨i, r, d⟩, rfl⟩ := wedgePoint_onto z
  rw [wedge_point, Ball.coneMap_pt, reflect_disk, ← wedge_point]
  apply congrArg wedge
  exact Subtype.ext (by cases i <;> simp [flip, wedgePoint, sign])

theorem reflect_slice (s : I) (d : Diamond) :
    Ball.coneMap reflect (slice s d) = slice (σ s) d := by
  rw [slice, slice, reflect_wedge]
  apply congrArg wedge
  exact Subtype.ext (Prod.ext (by simp only [flip, coord, coe_symm_eq]; ring) rfl)

end Jones.Arborescent.Pillow.Geometry.SumBall
