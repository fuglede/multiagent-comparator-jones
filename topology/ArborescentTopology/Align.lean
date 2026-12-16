import ArborescentTopology.Squeeze
import ArborescentTopology.RationalClosure

/-!
# Moving any point of the round unknot to the pole at infinity
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval Collapse

def orient (x y : ℝ) (h : x^2 + y^2 = 1) : Four ≃ₜ Four where
  toFun p := (((x * p.1.1.2 - y * p.1.1.1, p.2), p.1.2), -(x * p.1.1.1 + y * p.1.1.2))
  invFun p := (((-(y * p.1.1.1 + x * p.2), x * p.1.1.1 - y * p.2), p.1.2), p.1.1.2)
  left_inv p := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) rfl) rfl
    all_goals dsimp; linarith [congrArg (fun t => t * p.1.1.1) h, congrArg (fun t => t * p.1.1.2) h]
  right_inv p := by
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) ?_
    all_goals dsimp; linarith [congrArg (fun t => t * p.1.1.1) h, congrArg (fun t => t * p.2) h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem orient_homogeneous (x y : ℝ) (h : x^2 + y^2 = 1) :
    Homogeneous (orient x y h) := by
  intro t _ p
  simp [orient, dilate, Ball.times]
  constructor <;> ring

theorem align (p : RoundThree) (h : p ∈ Equator) :
    ∃ e : RoundThree ≃ₜ Model, e p = north ∧ ∀ z, e z ∈ axis ↔ z ∈ Equator := by
  let x := p.val.1.1.1
  let y := p.val.1.1.2
  obtain ⟨a, b⟩ := h
  have k : x^2 + y^2 = 1 := by
    have e := (round_iff _).mp p.prop
    simpa [squares, x, y, a, b] using e
  let g := orient x y k
  have d := orient_homogeneous x y k
  let e := Measure.transport euclidean poly g d
  refine ⟨e, ?_, ?_⟩
  · have m : g p.val = ((0, 0), -1) := by
      change (((x*y - y*x, p.val.2), p.val.1.2), -(x*x + y*y)) = _
      rw [a, b, ← sq, ← sq y, k, mul_comm x y, sub_self]
      rfl
    apply Subtype.ext
    change dilate (poly.length (g p.val))⁻¹ (g p.val) = _
    rw [m]
    norm_num [poly, gauge, dilate, Ball.times, north, spoke, breadth]
  intro z
  have t := (inv_pos.mpr (poly.positive (g z.val)
    (fun l => Measure.nonzero z (g.injective (l.trans d.zero.symm))))).ne'
  let c := (poly.length (g z.val))⁻¹
  change (c * z.val.2 = 0 ∧ c * z.val.1.2 = 0) ↔ z.val.1.2 = 0 ∧ z.val.2 = 0
  have u : c ≠ 0 := t
  simp only [mul_eq_zero, u, false_or, and_comm]

theorem axial_model {K : Set Model} {p : Model} (a : p ∈ K) (h : Unknotted (round '' K)) :
    ∃ e : Model ≃ₜ Model, e p = north ∧ ∀ z, e z ∈ axis ↔ z ∈ K := by
  obtain ⟨H, _, b⟩ := h
  let f := round.trans (H.atTime 1)
  have k (z) : f z ∈ Equator ↔ z ∈ K := by
    have m : f '' K = Equator := (Set.image_image (H.atTime 1) round K).symm.trans b
    rw [← m]
    exact ⟨by rintro ⟨x, d, j⟩; exact f.injective j ▸ d, fun d => ⟨_, d, rfl⟩⟩
  obtain ⟨e, g, j⟩ := align (f p) ((k p).mpr a)
  exact ⟨f.trans e, g, fun z => (j _).trans (k z)⟩

end Jones.Arborescent.Pillow.Geometry.Three
