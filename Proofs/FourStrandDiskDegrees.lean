import Proofs.FourStrandProperPowers

/-!
# Top two coefficients for the two-puncture disk stabilizer

After division by the highest possible powers of y, work modulo
x² where x = 1/y. The normalized involution is rank one in this ring.
An internal nonzero power of the diagonal generator contributes a sign
and contributes to the next coefficient precisely when its magnitude
exceeds one.
-/

namespace Jones.TL₄.DiskDegrees
open Lean.Grind FirstJet
open BurauNormalForm (Matrix)

private def d : Jet := ⟨1,1⟩

def involutionJet : Matrix Jet := ⟨d,d,-d,-d⟩

/-- First two coefficients of diag(y^k,1) divided by y^max(k,0). -/
def diagonalJet (k : Int) : Matrix Jet :=
  let x : Jet := ⟨0,1⟩
  let a := if k = -1 then x else if k < -1 then (0 : Jet) else 1
  let b := if k = 1 then x else if 1 < k then (0 : Jet) else 1
  ⟨a,0,0,b⟩

def openWord : List Int → Matrix Jet
  | [] => involutionJet
  | k::l => involutionJet * diagonalJet k * openWord l

def cyclicTrace (l : List Int) (k : Int) : Jet :=
  Matrix.trace (openWord l * diagonalJet k)

def sign : List Int → Int
  | [] => 1
  | k::l => (if k < 0 then -1 else 1)*sign l

def excess : List Int → Int
  | [] => 0
  | k::l => (if k = 1 ∨ k = -1 then 0 else 1)+excess l

private def weight : List Int → Jet
  | [] => 1
  | k::l => (d*((diagonalJet k).a-(diagonalJet k).d))*weight l

theorem collapse (l : List Int) :
    openWord l = Matrix.scalar (weight l) * involutionJet := by
  induction l with
  | nil =>
    change involutionJet = (1 : Matrix Jet) * involutionJet
    rw [Matrix.one_mul]
  | cons k l ih =>
    rw [openWord, ih, weight]
    ext <;> simp only [Matrix.mul_eq, Matrix.product, Matrix.scalar,
      involutionJet, diagonalJet] <;> grind

private theorem single (k : Int) (nz : k ≠ 0) :
    d*((diagonalJet k).a-(diagonalJet k).d) =
      (⟨if k < 0 then -1 else 1,
        (if k < 0 then -1 else 1)*(if k = 1 ∨ k = -1 then 0 else 1)⟩ : Jet) := by
  by_cases a : k = -1
  · subst k; decide +kernel
  by_cases b : k = 1
  · subst k; decide +kernel
  by_cases c : k < 0
  · simp only [diagonalJet,a,b,c,show k < -1 by omega,show ¬ 1 < k by omega,
      ↓reduceIte,or_self]
    decide +kernel
  · simp only [diagonalJet,a,b,c,show ¬ k < -1 by omega,show 1 < k by omega,
      ↓reduceIte,or_self]
    decide +kernel

private theorem weight_eq (l : List Int) (nz : 0 ∉ l) :
    weight l = ⟨sign l,sign l*excess l⟩ := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [List.mem_cons,_root_.not_or] at nz
    rw [weight,single _ (Ne.symm nz.1),ih nz.2,sign,excess]
    let a : Int := if k < 0 then -1 else 1
    let b : Int := if k = 1 ∨ k = -1 then 0 else 1
    change (⟨a*sign l, a*(sign l*excess l)+(a*b)*sign l⟩ : Jet) =
      ⟨a*sign l, a*sign l*(b+excess l)⟩
    congr 1
    grind

theorem sign_unit (l : List Int) : sign l = 1 ∨ sign l = -1 := by
  induction l with
  | nil => exact .inl rfl
  | cons k l ih => rw [sign]; split <;> grind

/-- The maximal degree of an open word occurs in its bottom right
entry, with the opposite of the product sign. -/
theorem open_top (l : List Int) (nz : 0 ∉ l) :
    (openWord l).d.value = -sign l := by
  rw [collapse,weight_eq l nz]
  change 0 * 1 + sign l * (-1) = -sign l
  grind

/-- For a closed word the top coefficient is a sign, and the next
coefficient is that sign times the number of powers of magnitude > 1. -/
theorem top_two (l : List Int) (k : Int) (nz : 0 ∉ k::l) :
    cyclicTrace l k = ⟨sign (k::l), sign (k::l) * excess (k::l)⟩ := by
  rw [← weight_eq _ nz,cyclicTrace,collapse,Matrix.mul_assoc,Matrix.trace_scalar_mul,weight]
  simp only [Matrix.trace,Matrix.mul_eq,Matrix.product,involutionJet,diagonalJet]
  grind

theorem next_zero (l : List Int) (k : Int) (nz : 0 ∉ k::l)
    (zero : (cyclicTrace l k).slope = 0) :
    ∀ i ∈ k::l, i = 1 ∨ i = -1 := by
  rw [top_two l k nz] at zero
  change sign (k::l) * excess (k::l) = 0 at zero
  have h : excess (k::l) = 0 := by have := sign_unit (k::l); grind
  suffices all : ∀ s : List Int, 0 ≤ excess s ∧
      (excess s = 0 → ∀ i ∈ s, i = 1 ∨ i = -1) from (all _).2 h
  intro s
  induction s with
  | nil => simp [excess]
  | cons i s ih =>
    rw [excess]
    simp only [List.mem_cons]
    split <;> grind

end Jones.TL₄.DiskDegrees
