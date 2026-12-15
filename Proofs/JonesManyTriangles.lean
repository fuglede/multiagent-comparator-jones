import Init.Grind

/-!
# Many triangles in the graph on pairs

The integer bounds from (5) to (10) of notes/jones-many-triangles.md.
Counts, incidence bounds from graph contraction, and the formula for
the Jones coefficients are paper inputs.
-/

namespace Jones.ManyTriangles
open Lean.Grind

/-- Two copies of each binomial coefficient are expanded. -/
theorem corner (B d : Int) :
    24*B*d-12*B*(B-1)-12*d*(d-1) = 12*(B+d-(B-d)^2) ∧
    12*(B+d-(B-d)^2) ≤ 24*min B d := by
  constructor
  · grind
  · by_cases order : B ≤ d
    · rw [show min B d = B by omega]
      by_cases eq : B = d
      · subst d
        simp
        omega
      have := Int.mul_nonneg (show 0 ≤ d-B by omega) (show 0 ≤ d-B-1 by omega)
      grind
    · rw [show min B d = d by omega]
      have := Int.mul_nonneg (show 0 ≤ B-d by omega) (show 0 ≤ B-d-1 by omega)
      grind

/-- Four times the triangle term on the left of (6), with s the
sum of the three squared effective lengths and u the parity of k. -/
def contribution (b s k u w : Int) :=
  -324-(6+3*b)^2-s+6*(k^2-u)-24*(3*b-9)+48*w^2+4*(6*b-42)*w-24*w*(w-1)

def covered (w : Int) := if w = 0 then 0 else if w = 1 then 2 else 3

theorem triangle (b s k w : Int) (length : b = 1 ∨ 3 ≤ b)
    (squares : 3 ≤ s) (copies : 0 ≤ k) (kb : k ≤ b)
    (w0 : 0 ≤ w) (w3 : w ≤ 3) :
    contribution b s k (k%2) w ≤ 4*(-66-12*covered w) := by
  have base : contribution 1 3 0 0 w = 4*(-66-12*covered w) := by
    have cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases cases with h | h | h | h <;> subst w <;> decide
  rw [← base]
  unfold contribution
  rcases length with h | h
  · subst b
    have small : k = 0 ∨ k = 1 := by omega
    rcases small with hk | hk <;> subst k <;> simp only [Int.reduceMod] <;> grind
  · have := Int.mul_nonneg (show 0 ≤ b-k by omega) (show 0 ≤ b+k by omega)
    have := Int.mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ 3-w by omega)
    have := Int.mul_nonneg (show 0 ≤ b-3 by omega) (show 0 ≤ b+3 by omega)
    have : 0 ≤ k%2 := by omega
    grind

theorem incidence (t z p e a ε inside outside doubled L : Int)
    (i : inside ≤ z+t-a+ε) (o : outside ≤ a+t-p-ε)
    (de : doubled ≤ e) (dp : doubled ≤ p)
    (count : L ≤ inside+outside+doubled) :
    L ≤ z+2*t-p+min e p := by omega

def upper (t z L e R : Int) := -66*t-12*z+24*L-12*e+R

theorem bounds (t z p e L R : Int) (total : L ≤ 3*t)
    (inc : L ≤ z+2*t-p+min e p) :
    upper t z L e R ≤ -6*t-12*max (t-z) (z-t)-12*e+R ∧
    upper t z L e R ≤ -6*t-12*p+R := by
  unfold upper
  omega

theorem fewMarks (t z W p a ε e L R : Int)
    (edges : 0 ≤ e) (internal : z = 2*W) (repeats : W-p ≤ t-a+ε)
    (count : L ≤ 2*W+a+t-p-ε) :
    upper t z L e R ≤ -18*t+R := by
  unfold upper
  omega

theorem square (t z W f e L R : Int) (positive : 0 < t)
    (bound : upper t z L e R ≤ -6*t-12*max (t-z) (z-t)-12*e+R)
    (edges : 0 ≤ e) (marks : W ≤ t) (four : W ≤ 4) (shared : 0 ≤ f)
    (rem : R ≤ -84+36*W-6*f)
    (three : W = 3 → 2-f ≤ e)
    (full : W = 4 → 4-f ≤ e ∧ 3*f ≤ z) :
    upper t z L e R < 0 := by omega

theorem pentagon (t z p e L : Int) (positive : 0 < t)
    (edges : 0 ≤ e)
    (bound : upper t z L e 30 ≤ -6*t-12*p+30)
    (few : p ≤ 1 → upper t z L e 30 ≤ -18*t+30)
    (single : t = 1 → (z = 2 ∧ L = 2) ∨ (z = 0 ∧ L ≤ 1)) :
    upper t z L e 30 < 0 := by
  unfold upper at *
  omega

theorem longer (t z e L : Int) (positive : 0 < t) (edges : 0 ≤ e)
    (bound : upper t z L e 0 ≤ -6*t-12*max (t-z) (z-t)-12*e) :
    upper t z L e 0 < 0 := by omega

end Jones.ManyTriangles
