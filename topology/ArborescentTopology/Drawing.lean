import ArborescentTopology.Base

/-!
# Isotopies of the marked boundary

The estimates in `ConwayContinuity` apply across the seams. Descend them
to the product with the quotient topology, both forwards and backwards,
and bundle the resulting family of homeomorphisms.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

private theorem close_iff (x y r : ℝ) : Strip.close x y r ↔ dist x y ≤ r := by
  rw [Real.dist_eq, abs_le]
  rfl

private theorem max_dist {x y : Plane} {r : ℝ} :
    dist x y ≤ r ↔ Strip.close x.1 y.1 r ∧ Strip.close x.2 y.2 r := by
  rw [Prod.dist_eq, max_le_iff, close_iff, close_iff]

/-- Every witnessing pair can be translated, and if necessary reflected,
to put the first lift at the specified centre. -/
theorem near_iff {x : Plane} {p : Boundary} {r : ℝ} :
    Path.Near (proj x) p r ↔ ∃ y : Plane, proj y = p ∧ dist x y ≤ r := by
  constructor
  · rintro ⟨a, b, e, rfl, u, v⟩
    rcases proj_eq.mp e.symm with ⟨k, rfl | rfl⟩
    · refine ⟨period b k, proj_eq.mpr ⟨k, Or.inl rfl⟩, max_dist.mpr ?_⟩
      simp only [period, Strip.close] at *
      constructor <;> constructor <;> linarith
    · refine ⟨period (neg b) k, proj_eq.mpr ⟨k, Or.inr rfl⟩, max_dist.mpr ?_⟩
      simp only [period, neg, Strip.close] at *
      constructor <;> constructor <;> linarith
  · rintro ⟨y, rfl, h⟩
    exact ⟨x, y, rfl, rfl, max_dist.mp h⟩

private theorem small (n : ℕ) {ε : ℝ} (h : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Path.bound n δ < ε := by
  induction n generalizing ε with
  | zero => exact ⟨ε / 2, by linarith, by rw [Path.bound]; linarith⟩
  | succ n ih =>
    obtain ⟨δ, d, b⟩ := ih (ε := ε / 5) (by linarith)
    exact ⟨δ, d, by rw [Path.bound]; linarith⟩

theorem continuous_of_estimate (f : I → Boundary → Boundary) (n : ℕ)
    (h : ∀ (t s : I) (p q : Boundary) (r : ℝ),
      Strip.close (t : ℝ) s r → Path.Near p q r →
      Path.Near (f t p) (f s q) (Path.bound n r)) :
    Continuous (fun z : I × Boundary => f z.1 z.2) := by
  have π : IsOpenQuotientMap (Prod.map (id : I → I) (proj (R := ℝ))) :=
    IsOpenQuotientMap.id.prodMap projection
  apply π.isQuotientMap.continuous_iff.mpr
  rw [continuous_def]
  intro U hU
  apply Metric.isOpen_iff.mpr
  rintro ⟨t, x⟩ hx
  change f t (proj x) ∈ U at hx
  obtain ⟨z, hz⟩ := projection.surjective (f t (proj x))
  obtain ⟨ε, e, inside⟩ := Metric.isOpen_iff.mp (hU.preimage projection.continuous)
    z (show proj z ∈ U from hz.symm ▸ hx)
  obtain ⟨δ, d, b⟩ := small n e
  refine ⟨δ, d, ?_⟩
  rintro ⟨s, y⟩ hy
  rw [Metric.mem_ball, dist_comm, Prod.dist_eq, max_lt_iff] at hy
  have a := h t s (proj x) (proj y) δ ((close_iff _ _ _).mpr hy.1.le)
    (near_iff.mpr ⟨y, rfl, hy.2.le⟩)
  rw [← hz] at a
  obtain ⟨w, hw, hw'⟩ := near_iff.mp a
  change f s (proj y) ∈ U
  rw [← hw]
  exact inside (Metric.mem_ball.mpr (by rw [dist_comm]; exact hw'.trans_lt b))

/-- Joint continuity, including the inverse, is explicit so that a
family can be evaluated at the varying depth of a gluing collar. -/
structure Isotopy (X : Type) [TopologicalSpace X] where
  atTime : I → X ≃ₜ X
  forward : Continuous (fun z : I × X => atTime z.1 z.2)
  backward : Continuous (fun z : I × X => (atTime z.1).symm z.2)

private theorem forward (d : M.Drawing) :
    Continuous (fun z : I × Boundary => Path.drawing periods z.1 d z.2) :=
  continuous_of_estimate (fun t => Path.drawing periods t d) d.word.cost
    (fun t s _ _ _ c h => (Path.joint periods d t.prop s.prop c h).1)

private theorem backward (d : M.Drawing) :
    Continuous (fun z : I × Boundary => Path.backwards periods z.1 d z.2) :=
  continuous_of_estimate (fun t => Path.backwards periods t d) d.word.cost
    (fun t s _ _ _ c h => (Path.joint periods d t.prop s.prop c h).2)

def drawing (d : M.Drawing) : Isotopy Boundary where
  atTime t := {
    toFun := Path.drawing periods t d
    invFun := Path.backwards periods t d
    left_inv := fun p => (Path.inverse_drawing periods t d p).1
    right_inv := fun p => (Path.inverse_drawing periods t d p).2
    continuous_toFun := (forward d).comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (backward d).comp (continuous_const.prodMk continuous_id) }
  forward := forward d
  backward := backward d

theorem drawing_marked (d : M.Drawing) {p : Boundary} (hp : Path.Corner p) (t : I) :
    (drawing d).atTime t p = (drawing d).atTime 0 p :=
  congrArg (onSphere ⟨M.one, M.translation d.halfTurn⟩)
    (Path.marked periods t d.word false hp).2

theorem starts_at {d : M.Drawing} {g : M.Marking}
    (h : M.Drawing.realizes Path.S Path.T d g) (p : Boundary) :
    (drawing d).atTime 0 p = onSphere g p :=
  congrFun (Path.realizes periods h).1 p

end Jones.Arborescent.Pillow.Geometry
