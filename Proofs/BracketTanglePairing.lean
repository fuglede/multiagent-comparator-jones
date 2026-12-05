import Statement

/-!
# The two-strand Temperley–Lieb closure pairing

The basis consists of two through strands and a cap with a cup. Stacking two
cap-cup diagrams introduces one internal circle. Closing the through diagram
gives two circles and closing the cap-cup diagram gives one, so the normalized
bracket trace takes the values `δ` and `1`. Here `δ = -A² - A⁻²`.
-/

namespace Jones.TL₂

open Lean.Grind

/-- Coordinates in the order (through strands, cap and cup). -/
@[ext]
structure Vector (R : Type u) where
  through : R
  capCup : R

section Ring

variable {R : Type u} [CommRing R]

def through : Vector R := ⟨1, 0⟩
def capCup : Vector R := ⟨0, 1⟩

/-- Stacking, with a circle valued at `δ`. -/
def stack (δ : R) (x y : Vector R) : Vector R :=
  ⟨x.through * y.through,
   x.through * y.capCup + x.capCup * y.through + δ * x.capCup * y.capCup⟩

def trace (δ : R) (x : Vector R) : R := δ * x.through + x.capCup

/-- The bracket of the closure of two stacked tangles. -/
def pairing (δ : R) (x y : Vector R) : R := trace δ (stack δ x y)

theorem stack_through (δ : R) (x : Vector R) : stack δ x through = x := by
  ext <;> simp [stack, through] <;> grind

theorem stack_capCup_capCup (δ : R) : stack δ capCup capCup = ⟨0, δ⟩ := by
  ext <;> simp [stack, capCup] <;> grind

theorem stack_assoc (δ : R) (x y z : Vector R) :
    stack δ (stack δ x y) z = stack δ x (stack δ y z) := by
  ext <;> simp [stack] <;> grind

theorem trace_through (δ : R) : trace δ through = δ := by
  simp [trace, through]
  grind

theorem trace_capCup (δ : R) : trace δ capCup = 1 := by
  simp [trace, capCup]
  grind

/-- The symmetric Gram matrix has rows `(δ, 1)` and `(1, δ)`. -/
theorem pairing_matrix (δ : R) (x y : Vector R) :
    pairing δ x y =
      (δ * x.through + x.capCup) * y.through +
        (x.through + δ * x.capCup) * y.capCup := by
  simp [pairing, trace, stack]
  grind

def determinant (δ : R) : R := δ * δ - 1

/-- The adjugate recovers the first coordinate up to the determinant. -/
theorem recover_through (δ : R) (x : Vector R) :
    δ * pairing δ x through - pairing δ x capCup = determinant δ * x.through := by
  simp [pairing_matrix, through, capCup, determinant]
  grind

/-- The adjugate recovers the second coordinate up to the determinant. -/
theorem recover_capCup (δ : R) (x : Vector R) :
    δ * pairing δ x capCup - pairing δ x through = determinant δ * x.capCup := by
  simp [pairing_matrix, through, capCup, determinant]
  grind

/-- Specializations retain separation whenever multiplication by the determinant is injective. -/
theorem eq_of_basis_pairing_eq (δ : R) (x y : Vector R)
    (regular : Function.Injective fun a : R => determinant δ * a)
    (hThrough : pairing δ x through = pairing δ y through)
    (hCapCup : pairing δ x capCup = pairing δ y capCup) : x = y := by
  ext
  · apply regular
    change determinant δ * x.through = determinant δ * y.through
    rw [← recover_through, ← recover_through, hThrough, hCapCup]
  · apply regular
    change determinant δ * x.capCup = determinant δ * y.capCup
    rw [← recover_capCup, ← recover_capCup, hThrough, hCapCup]

/-- The determinant of the two context probes in the through/cap-cup basis. -/
def contextDeterminant (δ : R) (a b : Vector R) : R :=
  pairing δ a through * pairing δ b capCup - pairing δ a capCup * pairing δ b through

theorem contextDeterminant_factor (δ : R) (a b : Vector R) :
    contextDeterminant δ a b =
      determinant δ * (a.through * b.capCup - a.capCup * b.through) := by
  simp [contextDeterminant, pairing_matrix, determinant, through, capCup]
  grind

/-- Two arbitrary closure contexts determine an open tangle bracket whenever their
matrix has regular determinant. -/
theorem eq_of_context_pairing_eq (δ : R) (a b x y : Vector R)
    (regular : Function.Injective fun r : R => contextDeterminant δ a b * r)
    (ha : pairing δ a x = pairing δ a y) (hb : pairing δ b x = pairing δ b y) : x = y := by
  have recoverT (z : Vector R) :
      pairing δ b capCup * pairing δ a z - pairing δ a capCup * pairing δ b z =
        contextDeterminant δ a b * z.through := by
    simp [pairing_matrix, contextDeterminant, through, capCup]
    grind
  have recoverC (z : Vector R) :
      pairing δ a through * pairing δ b z - pairing δ b through * pairing δ a z =
        contextDeterminant δ a b * z.capCup := by
    simp [pairing_matrix, contextDeterminant, through, capCup]
    grind
  apply Vector.ext
  · apply regular
    change contextDeterminant δ a b * x.through = contextDeterminant δ a b * y.through
    rw [← recoverT, ← recoverT, ha, hb]
  · apply regular
    change contextDeterminant δ a b * x.capCup = contextDeterminant δ a b * y.capCup
    rw [← recoverC, ← recoverC, ha, hb]

end Ring

section Coefficients

/-- Coefficientwise multiplication by `-A² - A⁻²`. -/
def mulDelta (p : Int → Int) (e : Int) : Int := -p (e - 2) - p (e + 2)

/-- The coefficient functions of the two basis closure evaluations. -/
def throughClosure (x : Vector (Int → Int)) (e : Int) : Int :=
  mulDelta x.through e + x.capCup e

def capCupClosure (x : Vector (Int → Int)) (e : Int) : Int :=
  x.through e + mulDelta x.capCup e

/-- This weakening of finite support suffices to cancel the Gram determinant. -/
def BoundedAbove (p : Int → Int) : Prop := ∃ bound : Int, ∀ e > bound, p e = 0

/-- Multiplication by the monic Laurent polynomial `A⁴ + 1 + A⁻⁴`. -/
def mulDeterminant (p : Int → Int) (e : Int) : Int := p (e - 4) + p e + p (e + 4)

private theorem eq_of_mulDeterminant_eq (p q : Int → Int)
    (hp : BoundedAbove p) (hq : BoundedAbove q)
    (h : mulDeterminant p = mulDeterminant q) : p = q := by
  obtain ⟨bp, hp⟩ := hp
  obtain ⟨bq, hq⟩ := hq
  let bound := max bp bq
  have above : ∀ e > bound, p e = q e := by
    intro e he
    rw [hp e (Int.lt_of_le_of_lt (Int.le_max_left ..) he),
        hq e (Int.lt_of_le_of_lt (Int.le_max_right ..) he)]
  have step : ∀ n : Nat, ∀ e : Int, bound - (n : Int) < e → p e = q e := by
    intro n
    induction n with
    | zero => simpa using above
    | succ n ih =>
      intro e he
      have hnext := ih (e + 4) (by omega)
      have hnext' := ih (e + 8) (by omega)
      have hcoef := congrFun h (e + 4)
      unfold mulDeterminant at hcoef
      rw [show e + 4 - 4 = e by omega, show e + 4 + 4 = e + 8 by omega,
        hnext, hnext'] at hcoef
      omega
  funext e
  exact step ((bound - e).toNat + 1) e (by omega)

theorem recover_through_coefficient (x : Vector (Int → Int)) (e : Int) :
    mulDelta (throughClosure x) e - capCupClosure x e = mulDeterminant x.through e := by
  simp [mulDelta, throughClosure, capCupClosure, mulDeterminant]
  rw [show e - 2 - 2 = e - 4 by omega, show e + 2 + 2 = e + 4 by omega]
  omega

theorem recover_capCup_coefficient (x : Vector (Int → Int)) (e : Int) :
    mulDelta (capCupClosure x) e - throughClosure x e = mulDeterminant x.capCup e := by
  simp [mulDelta, throughClosure, capCupClosure, mulDeterminant]
  rw [show e - 2 - 2 = e - 4 by omega, show e + 2 + 2 = e + 4 by omega]
  omega

/-- The two probes determine the bracket vector over `ℤ[A, A⁻¹]`. -/
theorem eq_of_basis_closure_eq (x y : Vector (Int → Int))
    (hxt : BoundedAbove x.through) (hxc : BoundedAbove x.capCup)
    (hyt : BoundedAbove y.through) (hyc : BoundedAbove y.capCup)
    (hThrough : throughClosure x = throughClosure y)
    (hCapCup : capCupClosure x = capCupClosure y) : x = y := by
  apply Vector.ext
  · apply eq_of_mulDeterminant_eq _ _ hxt hyt
    funext e
    rw [← recover_through_coefficient, ← recover_through_coefficient, hThrough, hCapCup]
  · apply eq_of_mulDeterminant_eq _ _ hxc hyc
    funext e
    rw [← recover_capCup_coefficient, ← recover_capCup_coefficient, hThrough, hCapCup]

/-- Writhe normalization, the coefficient action of `(-A³)^(-w)`. -/
def normalize (w : Int) (p : Int → Int) (e : Int) : Int :=
  (if w % 2 = 0 then 1 else -1) * p (e + 3 * w)

theorem normalize_injective (w : Int) : Function.Injective (normalize w) := by
  intro p q h
  funext e
  have h' := congrFun h (e - 3 * w)
  unfold normalize at h'
  rw [show e - 3 * w + 3 * w = e by omega] at h'
  split at h' <;> omega

/-- Framings add under successive writhe corrections. -/
theorem normalize_add (w v : Int) (p : Int → Int) :
    normalize (w + v) p = normalize w (normalize v p) := by
  funext e
  unfold normalize
  rw [show e + 3 * (w + v) = e + 3 * w + 3 * v by omega]
  have hw : w % 2 = 0 ∨ w % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hw with hw | hw <;> rcases hv with hv | hv <;>
    rw [Int.add_emod, hw, hv] <;> simp

/-- Recover the framed bracket comparison from normalized closures with different writhes. -/
theorem normalize_eq_iff (w v : Int) (p q : Int → Int) :
    normalize w p = normalize v q ↔ normalize (w - v) p = q := by
  rw [show w = v + (w - v) by omega, normalize_add]
  rw [show v + (w - v) - v = w - v by omega]
  exact ⟨fun h => normalize_injective v h, congrArg (normalize v)⟩

end Coefficients

end Jones.TL₂
