import ArborescentTopology.LiftArc

/-!
# From an unknotted radial closure to a relative isotopy of the proper arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval Collapse

open Ball SumBall

theorem south_ne_north : south ≠ north := by
  intro h
  have a : latitude south = 0 := (latitude_south _).mpr rfl
  have b : latitude south = 1 := (latitude_north _).mpr h
  exact zero_ne_one (a.symm.trans b)

theorem south_axis : south ∈ axis := (spoke_axis ..).mpr (Or.inl rfl)

theorem ArcModel.contracts {A : Set Ball} (g : ArcModel A) :
    ∃ w, w ∈ A ∧ level w < 1 ∧ Contracts A w := by
  obtain ⟨w, e⟩ := g.onto south
  have j : level w ≠ 1 := fun k => south_ne_north (e.symm.trans ((g.pole _).mpr k))
  refine ⟨w, (g.pair _ j).mp (e.symm ▸ south_axis),
    lt_of_le_of_ne (show level w ≤ 1 from (level w).prop.2) j, ?_⟩
  intro c d W o m
  have n : north ∉ g.map '' inner c := by
    rintro ⟨x, b, h⟩
    exact d.not_ge (((g.pole x).mp h).ge.trans b)
  have f : south ∈ (g.map '' Wᶜ)ᶜ := by
    rintro ⟨x, a, h⟩
    exact a (g.unique _ _ (e.trans h.symm) j ▸ m)
  obtain ⟨F, u, a, b, k, fixed, q⟩ := squeeze ((inner_compact c).image g.continuous) n
    (g.continuous.isClosedMap _ o.isClosed_compl).isOpen_compl f
  obtain ⟨H, v, t, l, z⟩ := g.lift_near F a fixed
  refine ⟨H, v, t, ?_, ?_, z, ?_⟩
  · exact (g.unique w (H w) (by rw [l, e, b]) j).symm
  · intro x
    by_cases h : level x = 1
    · rw [z x (t.le.trans h.ge)]
    have r : level (H x) ≠ 1 := by
      intro r
      exact h (by rwa [← H.injective (z _ (t.le.trans r.ge))])
    rw [← g.pair _ r, l, k, g.pair _ h]
  · intro x hx
    by_contra r
    exact q _ ⟨x, hx, rfl⟩ ⟨H x, r, l x⟩

theorem straight_arc {A : Set Ball} (a : StandardNear A poles)
    (h : Unknotted (round '' link A rays)) : Relative A rays := by
  obtain ⟨g⟩ := arc_model a h
  obtain ⟨w, b, t, k⟩ := g.contracts
  exact relative_rays a k t b

end Jones.Arborescent.Pillow.Geometry.Three
