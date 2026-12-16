import ArborescentTopology.ShrinkData

/-!
# The limit of the shrinking sequence

Off the collapsing fibre the maps are locally eventually constant.
On the fibre every sufficiently small patch maps into a prescribed
metric ball. The resulting quotient comparison fixes the boundary.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Collapse

open Topology Metric

open Classical

namespace Data

variable {X : Type} [MetricSpace X] (D : Data X)

theorem leaves {x : X} (h : D.q x ≠ D.q D.center) :
    ∃ n, small n < dist (D.q x) (D.q D.center) :=
  small_lt (dist_pos.mpr h)

def limit (x : X) :=
  if h : D.q x = D.q D.center then D.center else D.atStep (D.leaves h).choose x

theorem limit_core {x : X} (h : D.q x = D.q D.center) : D.limit x = D.center := by
  simp only [limit, dite_eq_left h]

theorem outside {n : ℕ} {x : X} (h : small n < dist (D.q x) (D.q D.center)) :
    x ∉ D.patch n := fun m => h.not_ge (mem_ball.mp m.1).le

theorem limit_stable {n : ℕ} {x : X} (h : x ∉ D.patch n) :
    D.limit x = D.atStep n x := by
  have k : D.q x ≠ D.q D.center := fun e => h (D.core_patch e n)
  rw [limit, dite_eq_right k]
  have a := D.outside (D.leaves k).choose_spec
  rcases le_total (D.leaves k).choose n with l | l
  · exact (D.stable l a).2.symm
  exact (D.stable l h).2

theorem coincidence {x y : X} (e : D.limit x = D.limit y) (a : D.q x ≠ D.q D.center) :
    x = y := by
  obtain ⟨i, h⟩ := D.leaves a
  by_cases b : D.q y = D.q D.center
  · rw [D.limit_core b, D.limit_stable (D.outside h)] at e
    have m : x = D.center := (D.atStep i).injective (e.trans (D.sequence i).fixed.symm)
    exact False.elim (a (congrArg D.q m))
  obtain ⟨j, k⟩ := D.leaves b
  rw [D.limit_stable (D.outside ((small_le (le_max_left i j)).trans_lt h)),
    D.limit_stable (D.outside ((small_le (le_max_right i j)).trans_lt k))] at e
  exact (D.atStep _).injective e

theorem fibers (x y : X) : D.limit x = D.limit y ↔ D.q x = D.q y := by
  by_cases a : D.q x = D.q D.center
  · constructor
    · intro e
      by_cases b : D.q y = D.q D.center
      · exact a.trans b.symm
      exact congrArg D.q (D.coincidence e.symm b).symm
    intro e
    exact (D.limit_core a).trans (D.limit_core (e.symm.trans a)).symm
  exact ⟨fun h => congrArg D.q (D.coincidence h a), fun e => congrArg D.limit (D.unique _ _ e a)⟩

theorem limit_marked {x : X} (a : D.q x ≠ D.q D.center) :
    D.limit x ∈ D.marked ↔ x ∈ D.marked := by
  obtain ⟨n, e⟩ := D.leaves a
  rw [D.limit_stable (D.outside e)]
  exact (D.sequence n).pair x

theorem onto : Function.Surjective D.limit := by
  intro y
  by_cases h : y = D.center
  · exact ⟨D.center, (D.limit_core rfl).trans h.symm⟩
  obtain ⟨n, a⟩ := small_lt (dist_pos.mpr h)
  obtain ⟨x, e⟩ := (D.atStep n).surjective y
  have k : x ∉ D.patch n := fun m =>
    a.not_ge ((show D.atStep n x ∈ ball D.center (small n) from m.2) |> mem_ball.mp
      |> fun b => (e ▸ b : dist y D.center < small n).le)
  exact ⟨x, (D.limit_stable k).trans e⟩

theorem patch_small {n : ℕ} {x : X} (h : x ∈ D.patch n) :
    D.limit x ∈ ball D.center (small n) := by
  by_contra b
  obtain ⟨y, e⟩ := (D.atStep n).surjective (D.limit x)
  have k : y ∉ D.patch n := fun m => b (e ▸ (show D.atStep n y ∈ ball _ _ from m.2))
  have g : D.limit y = D.limit x := (D.limit_stable k).trans e
  exact k ((D.coincidence g (fun q => k (D.core_patch q n))).symm ▸ h)

theorem limit_continuous : Continuous D.limit := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases b : D.q x = D.q D.center
  · apply Metric.continuousAt_iff.mpr
    intro ε h
    obtain ⟨n, k⟩ := small_lt h
    obtain ⟨δ, d, m⟩ := Metric.mem_nhds_iff.mp
      ((D.open_near n _).mem_nhds (D.core_patch b n))
    refine ⟨δ, d, ?_⟩
    intro y a
    rw [D.limit_core b]
    exact (mem_ball.mp (D.patch_small (m (mem_ball.mpr a)))).trans k
  obtain ⟨n, a⟩ := D.leaves b
  have o : IsOpen {y | small n < dist (D.q y) (D.q D.center)} :=
    isOpen_lt continuous_const (D.continuous.dist continuous_const)
  apply (D.atStep n).continuous.continuousAt.congr
  exact Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨_, o.mem_nhds a, fun _ h => (D.limit_stable (D.outside h)).symm⟩

theorem limit_image : D.limit '' D.marked = D.marked := by
  ext y
  constructor
  · rintro ⟨x, a, rfl⟩
    by_cases h : D.q x = D.q D.center
    · rw [D.limit_core h]
      exact D.inside
    exact (D.limit_marked h).mpr a
  intro b
  obtain ⟨x, rfl⟩ := D.onto y
  by_cases h : D.q x = D.q D.center
  · exact ⟨_, D.inside, (D.limit_core rfl).trans (D.limit_core h).symm⟩
  exact ⟨_, (D.limit_marked h).mp b, rfl⟩

theorem limit_edge {x : X} (h : x ∈ D.boundary) : D.limit x = x := by
  obtain ⟨n, e⟩ := D.leaves (D.separated _ h)
  exact (D.limit_stable (D.outside e)).trans ((D.sequence n).edge x h)

theorem straighten [CompactSpace X] (q : Function.Surjective D.q)
    (b : ∀ x ∈ D.boundary, D.q x = x) :
    ∃ H : X ≃ₜ X, (∀ x ∈ D.boundary, H x = x) ∧ H '' D.marked = D.q '' D.marked := by
  obtain ⟨H, e⟩ := common_quotient
    (.of_surjective_continuous D.onto D.limit_continuous)
    (.of_surjective_continuous q D.continuous) D.fibers
  refine ⟨H, fun x a => ?_, ?_⟩
  · exact (congrArg H (D.limit_edge a).symm).trans ((e x).trans (b x a))
  have k : H '' (D.limit '' D.marked) = D.q '' D.marked := by
    rw [Set.image_image]
    simp only [e]
  rwa [D.limit_image] at k

end Data

end Jones.Arborescent.Pillow.Geometry.Collapse
