import ArborescentTopology.Slice

/-!
# Coordinates of the two straight strands, including the radial ends
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

theorem norm_endpoint (b : Bool) : norm (endpoint b).val = 1 / 2 := by
  cases b <;> norm_num [norm, endpoint, Disk.side]

private theorem stretch_value (i b : Bool) {u r : ℝ} (a : 0 ≤ u) (l : u ≤ 1)
    (h : r = 1 / 2 ∨ u = 0 ∧ 1 / 2 ≤ r ∧ r ≤ 1) :
    stretch (sign i * (r - r * ((1 + u) / 2))) 0 (r * Disk.side b (1 + u)) =
      Disk.side b 1 := by
  suffices q : stretch (sign i * (r - r * ((1 + u) / 2))) 0 (r * (1 + u)) = 1 by
    cases b
    · exact q
    · simp only [Disk.side, ite_true, mul_neg, stretch_neg, q]
  have k : |sign i| = 1 := by cases i <;> simp [sign]
  have n : 0 ≤ r := by rcases h with rfl | ⟨_, m, _⟩ <;> linarith
  have p : 0 ≤ r - r * ((1 + u) / 2) := by nlinarith
  have z : 0 ≤ width (sign i * (r - r * ((1 + u) / 2))) 0 := by
    rw [width, abs_zero, abs_mul, k, abs_of_nonneg p]
    rcases h with rfl | ⟨rfl, m, f⟩ <;> linarith
  rw [stretch_pos z (by positivity)]
  simp only [liftRay, width, abs_zero, abs_mul, k, one_mul, abs_of_nonneg p]
  rcases h with rfl | ⟨rfl, m, f⟩ <;> simp only [min_def] <;> grind

private def road (b : Bool) (u : I) := polygon ((b, false), u, 1)

private theorem road_val (b : Bool) (u : I) :
    (road b u).val = (Disk.side b (1 + (u : ℝ)), 0) := by
  simp [road, polygon, sector, Disk.point, Disk.forward, Disk.clip, u.prop.1, Disk.side]

private theorem road_norm (b : Bool) (u : I) : norm (road b u).val = (1 + (u : ℝ)) / 2 := by
  have p : 0 ≤ 1 + (u : ℝ) := by linarith [u.prop.1]
  have e : |Disk.side b (1 + (u : ℝ))| = 1 + (u : ℝ) := by
    cases b <;> simp only [Disk.side, Bool.false_eq_true, ite_false, ite_true, abs_neg, abs_of_nonneg p]
  simp [road_val, norm, e]

private theorem road_disk (i b : Bool) (u s : I) (h : (s : ℝ) = position i u) :
    disk i (road b u) = horizontal b s := by
  rw [road, disk_polygon, endProj]
  cases b <;> norm_num [horizontal, face, bit, front, h, sector, angle, Disk.twiceAngle, Disk.side]

attribute [local irreducible] Ball.pt wedge

theorem lane (i b : Bool) (r u s v : I) (h : (s : ℝ) = position i u)
    (k : 2 * (v : ℝ) - 1 = sign i * ((r : ℝ) - r * u))
    (p : (r : ℝ) = 1 / 2 ∨ (u : ℝ) = 0 ∧ 1 / 2 ≤ (r : ℝ)) :
    pt r (horizontal b s) = slice v (endpoint b) := by
  have t := stretch_value i b u.prop.1 u.prop.2
    (p.imp_right (fun a => ⟨a.1, a.2, r.prop.2⟩))
  rw [← road_disk i b u s h, ← wedge_point]
  change wedge _ = wedge (straighten.symm _)
  apply congrArg wedge
  apply straighten.eq_symm_apply.mpr
  rw [straighten_apply]
  apply Subtype.ext
  simp only [expand, wedgePoint, contract, road_norm, coord, norm_endpoint, k]
  rw [road_val]
  simp only [mul_zero, t, endpoint, Prod.mk.injEq, and_true]
  ring

theorem radial (i b : Bool) (r s : I) (a : half ≤ r)
    (h : 2 * (s : ℝ) - 1 = sign i * r) : pt r (mark (i, b)) = slice s (endpoint b) := by
  change pt r (horizontal b (bit i)) = _
  apply lane i b r 0 _ _ _ _ (Or.inr ⟨rfl, a⟩)
  · cases i <;> norm_num [position, bit]
  · simpa using h

theorem middle (b : Bool) (s v : I) (k : 2 * (v : ℝ) - 1 = (s : ℝ) - 1 / 2) :
    pt half (horizontal b s) = slice v (endpoint b) := by
  rcases le_total (2 * (s : ℝ)) 1 with h | h
  · apply lane false b half ⟨2 * s, by constructor <;> linarith [s.prop.1]⟩ _ _ _ _
      (Or.inl rfl)
    · simp [position]
    simp [half, sign, k]
  apply lane true b half ⟨2 * (1 - s : ℝ), by constructor <;> linarith [s.prop.2]⟩
    _ _ _ _ (Or.inl rfl)
  · simp [position]
  simp [half, sign, k]
  ring

theorem flat_iff (s : I) (d : Diamond) : slice s d ∈ flat ↔ ∃ b, endpoint b = d := by
  constructor
  · have k : ∀ b t, slice t (endpoint b) = slice s d → ∃ j, endpoint j = d :=
      fun b _ e => ⟨b, (slice_eq.mp e).1⟩
    rw [flat, horizontal_lines]
    rintro (⟨_, ⟨b, t, rfl⟩, e⟩ | ⟨r, hr, p, a, e⟩)
    · let u : I := ⟨((t : ℝ) + 1 / 2) / 2, by constructor <;> linarith [t.prop.1, t.prop.2]⟩
      exact k b u ((middle b t u (by dsimp [u]; ring)).symm.trans e)
    · obtain ⟨⟨i, b⟩, rfl⟩ := (marked_iff p).mp a
      let u : I := ⟨(1 + sign i * r) / 2, by
        cases i <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;>
          constructor <;> linarith [r.prop.1, r.prop.2]⟩
      exact k b u ((radial i b r u hr (by dsimp [u]; ring)).symm.trans e)
  rintro ⟨b, rfl⟩
  have k (i : Bool) (r : I) (h : half ≤ r) (e : 2 * (s : ℝ) - 1 = sign i * r) :
      slice s (endpoint b) ∈ flat :=
    Or.inr ⟨r, h, mark (i, b), (marked_iff _).mpr ⟨_, rfl⟩, radial i b r s h e⟩
  rcases le_total (4 * (s : ℝ)) 1 with a | a
  · exact k false ⟨1 - 2 * (s : ℝ), by constructor <;> linarith [s.prop.1]⟩
      (show (1 : ℝ) / 2 ≤ _ by dsimp; linarith) (by simp [sign])
  rcases le_total 3 (4 * (s : ℝ)) with c | c
  · exact k true ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.prop.2]⟩
      (show (1 : ℝ) / 2 ≤ _ by dsimp; linarith) (by simp [sign])
  let t : I := ⟨2 * (s : ℝ) - 1 / 2, by constructor <;> linarith⟩
  rw [flat, horizontal_lines]
  exact Or.inl ⟨_, ⟨b, t, rfl⟩, middle b t s (by dsimp [t]; ring)⟩

theorem flat_eq : flat = {x | ∃ b s, slice s (endpoint b) = x} := by
  ext x
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  rw [flat_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b, s, rfl⟩
  · rintro ⟨b, t, h⟩
    exact ⟨b, (slice_eq.mp h).1⟩

end Jones.Arborescent.Pillow.Geometry.SumBall
