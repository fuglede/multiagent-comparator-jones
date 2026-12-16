import ArborescentTopology.Double

/-!
# Shrinking a single exceptional fibre while preserving a marked subset

Let q collapse one closed set and be one-to-one elsewhere. Suppose the
fibre can be made arbitrarily small by homeomorphisms supported in
each of its neighborhoods. Track a fixed centre, a subset preserved
setwise and a boundary fixed pointwise.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Collapse

open Topology Metric

variable {X : Type} [MetricSpace X]

def small (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem small_pos (n : ℕ) : 0 < small n := by unfold small; positivity

theorem small_le {n m : ℕ} (a : n ≤ m) : small m ≤ small n :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right a 1)

theorem small_lt {r : ℝ} (a : 0 < r) : ∃ n, small n < r := exists_nat_one_div_lt a

structure Data (X : Type) [MetricSpace X] where
  q : X → X
  continuous : Continuous q
  center : X
  marked : Set X
  boundary : Set X
  inside : center ∈ marked
  separated : ∀ x ∈ boundary, q x ≠ q center
  unique : ∀ x y, q x = q y → q x ≠ q center → x = y
  shrink : ∀ U W : Set X, IsOpen U → (∀ x, q x = q center → x ∈ U) →
    IsOpen W → center ∈ W →
    ∃ f : X ≃ₜ X, f center = center ∧ (∀ x, f x ∈ marked ↔ x ∈ marked) ∧
      (∀ x ∈ boundary, f x = x) ∧ (∀ x ∉ U, f x = x) ∧
      ∀ x, q x = q center → f x ∈ W

namespace Data

variable (D : Data X)

def Near (n : ℕ) (f : X ≃ₜ X) : Set X :=
  (D.q ⁻¹' ball (D.q D.center) (small n)) ∩ (f ⁻¹' ball D.center (small n))

theorem open_near (n : ℕ) (f : X ≃ₜ X) : IsOpen (D.Near n f) :=
  (isOpen_ball.preimage D.continuous).inter (isOpen_ball.preimage f.continuous)

structure Stage (n : ℕ) where
  map : X ≃ₜ X
  fixed : map D.center = D.center
  pair : ∀ x, map x ∈ D.marked ↔ x ∈ D.marked
  edge : ∀ x ∈ D.boundary, map x = x
  core : ∀ x, D.q x = D.q D.center → map x ∈ ball D.center (small n)

variable {D}

theorem Stage.contains {n : ℕ} (s : D.Stage n) (x : X) (h : D.q x = D.q D.center) :
    x ∈ D.Near n s.map :=
  ⟨show D.q x ∈ ball (D.q D.center) _ from h.symm ▸ (mem_ball_self (small_pos n)
    (x := D.q D.center)), s.core x h⟩

theorem start (D : Data X) : Nonempty (D.Stage 0) := by
  obtain ⟨f, a, b, c, _, e⟩ := D.shrink Set.univ (ball D.center (small 0))
    isOpen_univ (fun _ _ => Set.mem_univ _) isOpen_ball (mem_ball_self (small_pos 0))
  exact ⟨⟨f, a, b, c, e⟩⟩

theorem advance {n : ℕ} (s : D.Stage n) :
    ∃ t : D.Stage (n+1), ∀ x ∉ D.Near n s.map, t.map x = s.map x := by
  obtain ⟨f, a, b, c, d, e⟩ := D.shrink (D.Near n s.map)
    (s.map ⁻¹' ball D.center (small (n+1))) (D.open_near ..) s.contains
    (isOpen_ball.preimage s.map.continuous)
    (by
      change s.map D.center ∈ ball D.center (small (n+1))
      rw [s.fixed]
      exact mem_ball_self (small_pos _))
  exact ⟨⟨f.trans s.map, (congrArg s.map a).trans s.fixed, fun x => (s.pair _).trans (b x),
    fun x h => (congrArg s.map (c x h)).trans (s.edge x h), e⟩,
    fun x h => congrArg s.map (d x h)⟩

def sequence (D : Data X) : (n : ℕ) → D.Stage n
  | 0 => Classical.choice D.start
  | n+1 => (advance (sequence D n)).choose

variable (D)

def atStep (n : ℕ) := (D.sequence n).map

def patch (n : ℕ) := D.Near n (D.atStep n)

theorem core_patch {x : X} (h : D.q x = D.q D.center) (n : ℕ) : x ∈ D.patch n :=
  (D.sequence n).contains _ h

theorem update {n : ℕ} {x : X} (h : x ∉ D.patch n) : D.atStep (n+1) x = D.atStep n x :=
  (advance (D.sequence n)).choose_spec x h

theorem nested (n : ℕ) : D.patch (n+1) ⊆ D.patch n := by
  intro x h
  by_contra e
  have a : D.atStep (n+1) x ∈ ball D.center (small (n+1)) := h.2
  rw [D.update e] at a
  exact e ⟨ball_subset_ball (small_le (Nat.le_succ n)) h.1,
    ball_subset_ball (small_le (Nat.le_succ n)) a⟩

theorem stable {n m : ℕ} (l : n ≤ m) {x : X} (h : x ∉ D.patch n) :
    x ∉ D.patch m ∧ D.atStep m x = D.atStep n x := by
  induction m, l using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ m _ ih => exact ⟨fun a => ih.1 (D.nested _ a), (D.update ih.1).trans ih.2⟩

end Data

end Jones.Arborescent.Pillow.Geometry.Collapse
