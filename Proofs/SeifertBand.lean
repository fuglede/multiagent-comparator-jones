/-!
# An integral congruence for a single crossing change

The symmetrized forms on Seifert surfaces from diagrams differing
at one crossing differ by ±2 times the square of a band functional.
We need only the integral duals of this one functional. The argument
works for every integer twist coefficient, in any rank.
-/

namespace Jones.Arborescent.Band
open Lean.Grind

abbrev Lattice (ι : Type) := ι → Int
abbrev Form (ι : Type) := Lattice ι → Lattice ι → Int
variable {ι : Type}

def axpy (x : Lattice ι) (n : Int) (y : Lattice ι) : Lattice ι :=
  fun i => x i + n*y i

/-- Symmetry, linearity and evenness of the symmetrized Seifert pairing. -/
structure Even (a : Form ι) : Prop where
  sym : ∀ x y, a x y = a y x
  lin : ∀ x n y z, a (axpy x n y) z = a x z + n*a y z
  even : ∀ x, ∃ k, a x x = 2*k

def Dual (a : Form ι) (p : Lattice ι → Int) (w : Lattice ι) :=
  ∀ x, a w x = p x

def Change (a b : Form ι) (p : Lattice ι → Int) (s : Int) :=
  ∀ x y, b x y = a x y + 2*s*p x*p y

private theorem unit (m n : Int) (h : m*n = 1) : m = 1 ∨ m = -1 := by
  by_cases a : n = 0
  · rw [a] at h; omega
  by_cases b : m = 0
  · rw [b] at h; omega
  by_cases c : 0 < n
  · by_cases d : 0 < m
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ n by omega) (show 0 ≤ m by omega)
      omega
    · have := Int.mul_pos (show 0 < -m by omega) c
      grind
  by_cases d : 0 < m
  · have := Int.mul_pos d (show 0 < -n by omega)
    grind
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -n by omega) (show 0 ≤ -m by omega)
  grind

/-- 1+2s p(w) has an explicit integer inverse and is 1 modulo 4. -/
theorem radical {a b : Form ι} {p : Lattice ι → Int} {s : Int} {w u : Lattice ι}
    (A : Even a) (h : Change a b p s) (wA : Dual a p w) (uB : Dual b p u) :
    s*p w = 0 := by
  have t := h u w
  rw [A.sym u w,wA,uB] at t
  have r := unit (1+2*s*p w) (1-2*s*p u) (by grind)
  obtain ⟨k,e⟩ := A.even w
  rw [wA] at e
  have z : 2*s*p w = 4*(s*k) := by grind
  have t' : 2*s*p w = 2*(s*p w) := by grind
  omega

def shear (w : Lattice ι) (s : Int) (p : Lattice ι → Int) (x : Lattice ι) :=
  axpy x (s*p x) w

/-- An invertible integral linear map, together with the actual
change-of-basis identity. -/
def Congruent (a b : Form ι) :=
  ∃ f g : Lattice ι → Lattice ι,
    (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) ∧
    (∀ x n y, f (axpy x n y) = axpy (f x) n (f y)) ∧
    ∀ x y, a (f x) (f y) = b x y

theorem congruent {a b : Form ι} {p : Lattice ι → Int} {s : Int}
    (A : Even a) (h : Change a b p s)
    (ua : ∃ w, Dual a p w) (ub : ∃ u, Dual b p u) : Congruent a b := by
  obtain ⟨w,wa⟩ := ua
  obtain ⟨u,ub⟩ := ub
  have z := radical A h wa ub
  have lin (x : Lattice ι) (n : Int) (y : Lattice ι) :
      p (axpy x n y) = p x + n*p y := by
    rw [← wa,A.sym,A.lin,A.sym x w,A.sym y w,wa,wa]
  have keep (x : Lattice ι) : p (shear w s p x) = p x ∧ p (shear w (-s) p x) = p x := by
    simp only [shear,lin]
    grind
  refine ⟨shear w s p,shear w (-s) p,?_,?_,?_,?_⟩
  · intro x
    change axpy _ _ _ = _
    rw [(keep x).1]
    funext j
    simp only [axpy,shear]; grind
  · intro x
    change axpy _ _ _ = _
    rw [(keep x).2]
    funext j
    simp only [axpy,shear]; grind
  · intro x n y
    funext j
    simp only [shear,lin,axpy]; grind
  · intro x y
    rw [h]
    have t := (keep y).1
    change a (axpy _ _ _) _ = _
    rw [A.lin,wa,t,A.sym x]
    unfold shear
    rw [A.lin,A.sym y x,wa]
    grind

end Jones.Arborescent.Band
