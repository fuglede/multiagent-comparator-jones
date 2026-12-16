import ArborescentTopology.Spokes

/-!
# Contracting the axial circle away from the pole at infinity
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval Collapse

attribute [local irreducible] spoke

theorem adjust_latitude (f : Change) :
    ∃ H : Model ≃ₜ Model, ∀ s p, H (spoke s p) = spoke (f.map s) p := by
  let g (z : I × Boundary) := spoke (f.map z.1) z.2
  have q : IsQuotientMap g := by
    refine .of_surjective_continuous ?_ (spoke_continuous.comp
      ((f.continuous.comp continuous_fst).prodMk continuous_snd))
    intro x
    obtain ⟨⟨s, p⟩, rfl⟩ := spoke_onto x
    obtain ⟨t, rfl⟩ := f.onto s
    exact ⟨(t, p), rfl⟩
  obtain ⟨H, e⟩ := common_quotient (.of_surjective_continuous spoke_onto spoke_continuous) q
    (by intro x y; simp only [g, spoke_eq, f.is_zero, f.is_one, f.strict.injective.eq_iff])
  exact ⟨H, fun s p => e (s, p)⟩

theorem short_of_north {K : Set Model} (a : IsCompact K) (h : north ∉ K) :
    ∃ w : I, w < 1 ∧ ∀ x ∈ K, latitude x ≤ w := by
  by_cases b : K.Nonempty
  · obtain ⟨x, e, m⟩ := a.exists_isMaxOn b latitude_continuous.continuousOn
    exact ⟨_, lt_of_le_of_ne (show latitude x ≤ 1 from (latitude x).prop.2)
      (fun r => h ((latitude_north _).mp r ▸ e)), fun _ k => m k⟩
  exact ⟨0, zero_lt_one, fun x k => False.elim (b ⟨x,k⟩)⟩

theorem near_south {W : Set Model} (o : IsOpen W) (a : south ∈ W) :
    ∃ v : I, 0 < v ∧ ∀ x, latitude x ≤ v → x ∈ W := by
  by_cases b : Wᶜ.Nonempty
  · obtain ⟨x, e, m⟩ := o.isClosed_compl.isCompact.exists_isMinOn b
      latitude_continuous.continuousOn
    have q : 0 < latitude x := lt_of_le_of_ne (latitude x).prop.1
      (fun r => e ((latitude_south _).mp r.symm ▸ a))
    obtain ⟨v, l, u⟩ := exists_between q
    refine ⟨v, l, fun y h => ?_⟩
    by_contra j
    exact u.not_ge ((m (show y ∈ Wᶜ from j)).trans h)
  exact ⟨1, zero_lt_one, fun x _ => by by_contra j; exact b ⟨x, j⟩⟩

theorem squeeze {K W : Set Model} (a : IsCompact K) (b : north ∉ K)
    (o : IsOpen W) (m : south ∈ W) :
    ∃ (H : Model ≃ₜ Model) (u : I), u < 1 ∧ H south = south ∧
      (∀ x, H x ∈ axis ↔ x ∈ axis) ∧ (∀ x, u ≤ latitude x → H x = x) ∧
      ∀ x ∈ K, H x ∈ W := by
  obtain ⟨w, d, j⟩ := short_of_north a b
  obtain ⟨v, t, l⟩ := near_south o m
  obtain ⟨f, u, r, k, e⟩ := Change.compress t d
  obtain ⟨H, g⟩ := adjust_latitude f
  refine ⟨H, u, r, ?_, ?_, ?_, ?_⟩
  · rw [south, g, f.zero]
  · intro x
    obtain ⟨⟨s, p⟩, rfl⟩ := spoke_onto x
    rw [g, spoke_axis, spoke_axis, f.is_zero, f.is_one]
  · intro x h
    obtain ⟨⟨s, p⟩, rfl⟩ := spoke_onto x
    rw [latitude_spoke] at h
    rw [g, e _ h]
  · intro x hx
    have y := j x hx
    obtain ⟨⟨s, p⟩, rfl⟩ := spoke_onto x
    rw [latitude_spoke] at y
    apply l
    rw [g, latitude_spoke]
    exact (f.strict.monotone y).trans k

end Jones.Arborescent.Pillow.Geometry.Three
