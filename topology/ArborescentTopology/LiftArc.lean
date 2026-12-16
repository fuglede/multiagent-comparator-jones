import ArborescentTopology.ArcModel

/-!
# Lifting the contraction through the collapsed boundary

The closed graph includes the diagonal on a whole collar of the
boundary. Thus there is no choice of a lift at the point at infinity.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Topology unitInterval Collapse

open Ball SumBall

namespace ArcModel

variable {A : Set Ball} (g : ArcModel A)

theorem lift (F : Model ≃ₜ Model) {c : I} (a : c < 1)
    (b : ∀ x, c < level x → F (g.map x) = g.map x) :
    ∃ H : Ball ≃ₜ Ball, (∀ x, g.map (H x) = F (g.map x)) ∧ ∀ x, c < level x → H x = x := by
  let G : Set (Ball × Ball) :=
    {z | g.map z.2 = F (g.map z.1) ∧ (level z.1 ≤ c ∨ z.1 = z.2)}
  have k : IsClosed G :=
    (isClosed_eq (g.continuous.comp continuous_snd)
      (F.continuous.comp (g.continuous.comp continuous_fst))).inter
      ((isClosed_le (level_continuous.comp continuous_fst) continuous_const).union
        (isClosed_eq continuous_fst continuous_snd))
  let : CompactSpace G := isCompact_iff_compactSpace.mp k.isCompact
  let l (x : G) := x.val.1
  let r (x : G) := x.val.2
  have lu : Function.Surjective l := by
    intro x
    rcases le_or_gt (level x) c with u | u
    · obtain ⟨y, h⟩ := g.onto (F (g.map x))
      exact ⟨⟨(x, y), h, Or.inl u⟩, rfl⟩
    exact ⟨⟨(x, x), (b x u).symm, Or.inr rfl⟩, rfl⟩
  have ru : Function.Surjective r := by
    intro y
    rcases le_or_gt (level y) c with v | v
    · obtain ⟨z, e⟩ := F.surjective (g.map y)
      obtain ⟨x, h⟩ := g.onto z
      have j : g.map y = F (g.map x) := by rw [h, e]
      refine ⟨⟨(x, y), j, ?_⟩, rfl⟩
      rcases le_or_gt (level x) c with u | u
      · exact Or.inl u
      rw [b x u] at j
      exact Or.inr (g.unique _ _ j (v.trans_lt a).ne).symm
    exact ⟨⟨(y, y), (b y v).symm, Or.inr rfl⟩, rfl⟩
  have n : F north = north := by
    obtain ⟨x, h⟩ := g.onto north
    rw [← h]
    exact b _ (a.trans_eq ((g.pole x).mp h).symm)
  have e (x : G) : g.map (r x) = F (g.map (l x)) := x.prop.1
  have f (x : G) : level (r x) = 1 ↔ level (l x) = 1 := by
    rw [← g.pole, ← g.pole (l x), e, ← n, F.injective.eq_iff, n]
  have z (x : G) (h : level (l x) = 1) : l x = r x :=
    x.prop.2.resolve_left (a.trans_eq h.symm).not_ge
  have same (x y : G) : l x = l y ↔ r x = r y := by
    constructor
    · intro h
      by_cases j : level (l x) = 1
      · rw [← z x j, ← z y (h ▸ j), h]
      exact g.unique _ _ (by rw [e, e, h]) (mt (f x).mp j)
    intro h
    have d : g.map (l x) = g.map (l y) := F.injective (by rw [← e, ← e, h])
    by_cases j : level (l x) = 1
    · have u : level (l y) = 1 := (g.pole _).mp (d.symm.trans ((g.pole _).mpr j))
      rw [z x j, z y u, h]
    exact g.unique _ _ d j
  obtain ⟨H, u⟩ := common_quotient
    (.of_surjective_continuous lu continuous_subtype_val.fst)
    (.of_surjective_continuous ru continuous_subtype_val.snd) same
  refine ⟨H, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := lu x
    rw [u, e]
  · exact fun x h => u ⟨(x, x), (b x h).symm, Or.inr rfl⟩

theorem lift_near (F : Model ≃ₜ Model) {u : I} (a : u < 1)
    (b : ∀ x, u ≤ latitude x → F x = x) :
    ∃ (H : Ball ≃ₜ Ball) (v : I), v < 1 ∧ (∀ x, g.map (H x) = F (g.map x)) ∧
      ∀ x, v ≤ level x → H x = x := by
  have h : IsClosed {x | latitude (g.map x) ≤ u} :=
    isClosed_le (latitude_continuous.comp g.continuous) continuous_const
  have k (p : Boundary) : pt 1 p ∉ {x | latitude (g.map x) ≤ u} := by
    have n := (g.pole _).mpr (level_pt 1 p)
    exact (a.trans_eq ((latitude_north _).mpr n).symm).not_ge
  obtain ⟨c, d, e⟩ := avoids_shell h k
  obtain ⟨H, j, l⟩ := g.lift F d (by
    intro x z
    obtain ⟨⟨t, p⟩, rfl⟩ := pt_onto x
    rw [level_pt] at z
    exact b _ (lt_of_not_ge (e t z p)).le)
  obtain ⟨v, m, w⟩ := exists_between d
  exact ⟨H, v, w, j, fun x y => l _ (m.trans_le y)⟩

end ArcModel

end Jones.Arborescent.Pillow.Geometry.Three
