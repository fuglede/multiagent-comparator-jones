import ArborescentTopology.Base

/-!
# The boundary as a double of the square

The two faces meet exactly along their common perimeter. Coordinates
are recovered even on the seams. In particular there are four distinct
images of the marked corners.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

abbrev Sheets := Bool × I × I

def face (z : Sheets) : Boundary :=
  if z.1 then back z.2.1 z.2.2 else front z.2.1 z.2.2

theorem face_continuous : Continuous face := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  cases i
  · exact projection.continuous.comp (show Continuous
      (fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) by fun_prop)
  · exact projection.continuous.comp (show Continuous
      (fun p : I × I => (-(p.1 : ℝ), (p.2 : ℝ))) by fun_prop)

theorem face_onto : Function.Surjective face := by
  intro p
  obtain ⟨⟨u, v⟩, hu, rfl⟩ := Strip.onto periods p
  obtain ⟨k, a, b⟩ := periods v
  by_cases h : v - 2 * k ≤ 1
  · refine ⟨(false, ⟨u, hu⟩, ⟨v - 2 * k, a, h⟩), proj_eq.mpr
      ⟨⟨0, -k⟩, Or.inl ?_⟩⟩
    simp [period, sub_eq_add_neg]
  · refine ⟨(true, ⟨u, hu⟩, ⟨2 - (v - 2 * k), by constructor <;> linarith⟩),
      proj_eq.mpr ⟨⟨0, k + 1⟩, Or.inr ?_⟩⟩
    simp [period, neg]
    ring

theorem face_quotient : IsQuotientMap face :=
  .of_surjective_continuous face_onto face_continuous

instance boundaryCompact : CompactSpace Boundary :=
  face_onto.compactSpace face_continuous

private theorem x_unique {s t : I} {x y : ℝ}
    (h : proj ((s : ℝ), x) = proj ((t : ℝ), y)) : s = t :=
  Subtype.ext ((Strip.seams (x := ((s : ℝ), x)) (y := ((t : ℝ), y))
    s.prop t.prop).mp (proj_eq.mp h)).1

private theorem swap {u v s t : ℝ} (h : proj (u, v) = proj (s, t)) :
    proj (v, u) = proj (t, s) := by
  apply proj_eq.mpr
  rcases proj_eq.mp h with ⟨k, e | e⟩
  · exact ⟨⟨k.p, k.q⟩, Or.inl (congrArg Prod.swap e)⟩
  · exact ⟨⟨k.p, k.q⟩, Or.inr (congrArg Prod.swap e)⟩

theorem back_eq (u v : ℝ) : back u v = proj (u, -v) := by
  exact proj_eq.mpr ⟨⟨0, 0⟩, Or.inr (by simp [period, neg])⟩

theorem face_coords {i j : Bool} {u v s t : I} (h : face (i, u, v) = face (j, s, t)) :
    u = s ∧ v = t := by
  constructor
  · cases i <;> cases j <;> simp only [face, Bool.false_eq_true, ite_false, ite_true,
      back_eq, front] at h <;> exact x_unique h
  · cases i <;> cases j <;> exact x_unique (swap h)

def Rim (u v : I) := (u : ℝ) = 0 ∨ (u : ℝ) = 1 ∨ (v : ℝ) = 0 ∨ (v : ℝ) = 1

theorem front_back (u v : I) : front (u : ℝ) v = back (u : ℝ) v ↔ Rim u v := by
  rw [back_eq, front, proj_eq, Strip.seams (x := ((u : ℝ), (v : ℝ)))
    (y := ((u : ℝ), -(v : ℝ))) u.prop u.prop]
  constructor
  · rintro ⟨_, k, e | ⟨h, _⟩⟩
    · change (v : ℝ) = -v + 2 * (k : ℝ) at e
      have l : 0 ≤ k := by
        have : (0 : ℝ) ≤ k := by linarith [v.prop.1]
        exact_mod_cast this
      have b : k ≤ 1 := by
        have : (k : ℝ) ≤ 1 := by linarith [v.prop.2]
        exact_mod_cast this
      right
      right
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · left; simp at e; linarith
      · right; simp at e; linarith
    · exact h.imp_right Or.inl
  · rintro (e | e | e | e)
    · exact ⟨rfl, 0, Or.inr ⟨Or.inl e, by simp⟩⟩
    · exact ⟨rfl, 0, Or.inr ⟨Or.inr e, by simp⟩⟩
    · exact ⟨rfl, 0, Or.inl (by simp [e])⟩
    · exact ⟨rfl, 1, Or.inl (by simp [e]; ring)⟩

theorem face_eq {i j : Bool} {u v s t : I} :
    face (i, u, v) = face (j, s, t) ↔ u = s ∧ v = t ∧ (i = j ∨ Rim u v) := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := face_coords h
    refine ⟨rfl, rfl, ?_⟩
    cases i <;> cases j
    · exact Or.inl rfl
    · exact Or.inr ((front_back u v).mp h)
    · exact Or.inr ((front_back u v).mp h.symm)
    · exact Or.inl rfl
  · rintro ⟨rfl, rfl, rfl | h⟩
    · rfl
    cases i <;> cases j
    · rfl
    · exact (front_back u v).mpr h
    · exact ((front_back u v).mpr h).symm
    · rfl

end Jones.Arborescent.Pillow.Geometry
