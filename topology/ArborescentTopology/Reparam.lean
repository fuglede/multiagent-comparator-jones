import ArborescentTopology.Collared
import ArborescentTopology.Alexander

/-!
# Compressing one ball to leave room for a horizontal summand
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

attribute [local irreducible] Ball.pt slice embed

theorem retime (f : I → I) (k : Continuous f) (j : Function.Injective f)
    (a : f 0 = 0) (b : f 1 = 1) :
    ∃ H : Ball ≃ₜ Ball, Fixed H ∧ ∀ s d, H (slice s d) = slice (f s) d := by
  let g (z : I × Diamond) := slice (f z.1) z.2
  have q : IsQuotientMap g := by
    refine .of_surjective_continuous ?_ (slice_continuous.comp
      ((k.comp continuous_fst).prodMk continuous_snd))
    intro x
    obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
    obtain ⟨t, rfl⟩ := interval_surjective f k a b s
    exact ⟨(t, d), rfl⟩
  obtain ⟨H, e⟩ := common_quotient slice_quotient q
    (by intro x y; simp only [g, slice_eq, j.eq_iff])
  have u (s d) : H (slice s d) = slice (f s) d := e (s, d)
  refine ⟨H, ?_, u⟩
  intro p
  obtain ⟨i, d, rfl⟩ := disk_onto p
  rw [← slice_end, u]
  cases i
  · exact congrArg (fun t => slice t d) a
  exact congrArg (fun t => slice t d) b

theorem make_room (c : I) (h : c < 1) :
    ∃ (H : Ball ≃ₜ Ball) (f : I → I), Fixed H ∧
      (∀ s d, H (slice s d) = slice (f s) d) ∧
      (∀ s, s ≤ c → f s = scale false s) ∧ ∀ s, scale false s ≤ f s := by
  have p := sub_pos.mpr (show (c : ℝ) < 1 from h)
  let r (s : I) := max 0 (((s : ℝ) - c) / (1 - (c : ℝ)))
  have l (s) : 0 ≤ r s := le_max_left _ _
  have u (s) : r s ≤ 1 :=
    max_le zero_le_one ((div_le_one p).mpr (by linarith [s.prop.2]))
  let f (s : I) : I := ⟨((s : ℝ) + r s) / 2, by
    constructor <;> linarith [s.prop.1, s.prop.2, l s, u s]⟩
  have e (s) (a : s ≤ c) : f s = scale false s := by
    have z : r s = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) p.le)
    exact Subtype.ext (by simp [f, z, scale, bit])
  have i : StrictMono f := by
    intro s t g
    have m : r s ≤ r t := max_le_max le_rfl
      (div_le_div_of_nonneg_right (sub_le_sub (show (s : ℝ) ≤ t from g.le) le_rfl) p.le)
    exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le (show (s : ℝ) < t from g) m)
      (by norm_num : (0 : ℝ) < 2)
  have k : Continuous f := by
    apply Continuous.subtype_mk
    unfold r
    fun_prop
  have a : f 0 = 0 := (e _ c.prop.1).trans (Subtype.ext (by simp [scale, bit]))
  have b : f 1 = 1 := Subtype.ext (by norm_num [f, r, div_self p.ne'])
  obtain ⟨H, d, w⟩ := retime f k i.injective a b
  refine ⟨H, f, d, w, e, ?_⟩
  intro s
  change (0 + (s : ℝ)) / 2 ≤ ((s : ℝ) + r s) / 2
  linarith [l s]

end Jones.Arborescent.Pillow.Geometry.SumBall
