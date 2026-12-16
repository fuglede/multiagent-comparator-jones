import ArborescentTopology.Collared

/-!
# Taking an isotopy of the marked sphere into an empty radial collar
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

private theorem cutoff (c : I) (h : c < 1) :
    ∃ r : I → I, Continuous r ∧ r 1 = 1 ∧ ∀ t, t ≤ c → r t = 0 := by
  have p := sub_pos.mpr (show (c : ℝ) < 1 from h)
  let r (t : I) : I := ⟨max 0 (((t : ℝ) - c) / (1 - (c : ℝ))),
    le_max_left _ _, max_le zero_le_one ((div_le_one p).mpr (by linarith [t.prop.2]))⟩
  refine ⟨r, ?_, Subtype.ext (by norm_num [r, div_self p.ne']), fun t k => ?_⟩
  · apply Continuous.subtype_mk
    fun_prop
  exact Subtype.ext (max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) p.le))

attribute [local irreducible] pt act

theorem flat_outer {r : I} (h : half < r) {p : Boundary} (m : pt r p ∈ flat) :
    Path.Corner p := by
  rcases m with ⟨q, _, e⟩ | ⟨s, _, q, k, e⟩
  · exact False.elim (h.ne (pt_eq.mp e).1)
  obtain ⟨rfl, a | rfl⟩ := pt_eq.mp e
  · exact False.elim (h.not_ge (a.le.trans half.prop.1))
  exact k

/-- The extension follows the initial map on the whole tangle and
the final map on the boundary. -/
theorem Collared.extend {A : Set Ball} (a : Collared A) (H : Isotopy Boundary)
    (h : ∀ p : Boundary, Path.Corner p → ∀ t, H.atTime t p = H.atTime 0 p) :
    ∃ f : Ball ≃ₜ Ball, f '' A = applyMap (H.atTime 0) A ∧
      ∀ p, f (pt 1 p) = pt 1 (H.atTime 1 p) := by
  obtain ⟨c, m, k⟩ := a.shell
  have l : half < 1 := show (1 : ℝ) / 2 < 1 by norm_num
  obtain ⟨s, g, w, u⟩ := cutoff (max c half) (max_lt m l)
  let K := Ball.extend H (fun _ => s) (g.comp continuous_snd)
  have e (r p) : K.atTime 1 (pt r p) = pt r (H.atTime (s r) p) :=
    act_pt (fun t => H.atTime (s t)) _ _
  refine ⟨K.atTime 1, ?_, fun p => by rw [e, w]⟩
  apply Set.image_congr
  intro x b
  obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
  change pt r p ∈ A at b
  rw [e, act_pt]
  rcases le_or_gt r (max c half) with y | y
  · rw [u _ y]
  obtain ⟨d, j⟩ := max_lt_iff.mp y
  rw [h p (flat_outer j ((k r d p).mp b))]

end Jones.Arborescent.Pillow.Geometry.SumBall
