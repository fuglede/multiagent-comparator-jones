import Proofs.FourStrandLineObstruction

/-!
# Three consecutive levels at the reflected parabolic folds

The integer equations below start from the knot and Jones coefficient
hypotheses on the indexed braid. Indices i and 1-i have the same level.
See notes/four-strand-parabolic-window.md for the subsequent trace argument.
-/

namespace Jones.TL₄.Line.Window
open Lean.Grind

def weight (r : Int) : List Power → Int
  | [] => 0
  | p :: l => (if level p.i = r then p.k else 0) + weight r l

def Supported (n : Int) (l : List Power) : Prop :=
  ∀ p ∈ l, level p.i = n*(n-1) ∨ level p.i = n*(n+1) ∨ level p.i = (n+1)*(n+2)

private theorem group (n : Int) (pos : 0 < n) (l : List Power) (h : Supported n l) :
    let a := n*(n-1)
    let b := n*(n+1)
    let c := (n+1)*(n+2)
    total l = weight a l + weight b l + weight c l ∧
    moment l = weight a l*a + weight b l*b + weight c l*c ∧
    momentSq l = weight a l*a^2 + weight b l*b^2 + weight c l*c^2 := by
  dsimp only
  have ab : n*(n-1) ≠ n*(n+1) := by grind
  have bc : n*(n+1) ≠ (n+1)*(n+2) := by grind
  have ac : n*(n-1) ≠ (n+1)*(n+2) := by grind
  induction l with
  | nil => simp [total, weight, moment, momentSq]
  | cons p l ih =>
    obtain ⟨t,m,s⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [total, weight, moment, momentSq, t, m, s]
    rcases h p (by simp) with e|e|e <;> rw [e] <;>
      simp only [ab, bc, ac, Ne.symm ab, Ne.symm bc, Ne.symm ac,
        ↓reduceIte] <;> grind only

private theorem interpolation (n q p r f : Int) (pos : 0 < n)
    (t : q = p+r+f)
    (m : p*(n*(n-1)) + r*(n*(n+1)) + f*((n+1)*(n+2)) = 0)
    (s : p*(n*(n-1))^2 + r*(n*(n+1))^2 + f*((n+1)*(n+2))^2 = 0) :
    4*(2*n+1)*p = (n+1)^2*(n+2)*q ∧
    4*r = -(n-1)*(n+2)*q := by
  let a := n*(n-1)
  let b := n*(n+1)
  let c := (n+1)*(n+2)
  have project (x y : Int) :
      p*(a-x)*(a-y) + r*(b-x)*(b-y) + f*(c-x)*(c-y) = x*y*q := by
    calc
      _ = (p*a^2+r*b^2+f*c^2) - (x+y)*(p*a+r*b+f*c) + x*y*(p+r+f) := by grind
      _ = x*y*q := by dsimp [a,b,c]; rw [s,m,t]; grind
  have h₁ : n*(4*(2*n+1)*p - (n+1)^2*(n+2)*q) = 0 := by
    have e := project b c
    dsimp [a,b,c] at e
    grind only
  have h₂ : n*((n+1)*(4*r+(n-1)*(n+2)*q)) = 0 := by
    have e := project a c
    dsimp [a,b,c] at e
    grind only
  rw [Int.mul_eq_zero] at h₁
  rw [Int.mul_eq_zero, Int.mul_eq_zero] at h₂
  grind

theorem three_levels (n q p r f : Int) (pos : 0 < n) (sum : q = -3 ∨ q = -5)
    (t : q = p+r+f)
    (m : p*(n*(n-1)) + r*(n*(n+1)) + f*((n+1)*(n+2)) = 0)
    (s : p*(n*(n-1))^2 + r*(n*(n+1))^2 + f*((n+1)*(n+2))^2 = 0) :
    (n = 1 ∧ p = q ∧ r = 0 ∧ f = 0) ∨
    (n = 2 ∧ q = -5 ∧ p = -9 ∧ r = 5 ∧ f = -1) := by
  obtain ⟨e,h⟩ := interpolation n q p r f pos t m s
  have d : 2*n+1 ∣ -(3*q) := by
    refine ⟨((2*n+1)^2 + 5*(2*n+1) + 7)*q - 32*p, ?_⟩
    grind only
  have b := Int.le_of_dvd (show 0 < -(3*q) by omega) d
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases sum with rfl|rfl <;> revert e h <;> simp <;> omega

/-- All signed powers at a level are counted, in any order and with repetitions. -/
theorem unitJones_three_levels (n : Int) (pos : 0 < n) (l : List Power)
    (support : Supported n l) (sum : total l = -3 ∨ total l = -5)
    (knot : IsKnot ⟨3,braid true l⟩)
    (unit : jonesCoefficient ⟨3,braid true l⟩ = oneCoefficient) :
    (n = 1 ∧ weight 0 l = total l ∧ weight 2 l = 0 ∧ weight 6 l = 0) ∨
    (n = 2 ∧ total l = -5 ∧ weight 2 l = -9 ∧ weight 6 l = 5 ∧ weight 12 l = -1) := by
  obtain ⟨m,s⟩ := unitJones_reflection l sum knot unit
  obtain ⟨t,h,g⟩ := group n pos l support
  rw [h] at m
  rw [g] at s
  have e := three_levels n (total l) _ _ _ pos sum t m s
  rcases e with ⟨rfl,e⟩|⟨rfl,e⟩
  · exact .inl ⟨rfl,e⟩
  · exact .inr ⟨rfl,e⟩

/-- Four times the Gram determinant at the eighth root in the second row. -/
theorem eighth_root_negative {R : Type} [CommRing R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (x : R) (root : x*x = 2) :
    4*(-11+8*x)^2 - (4-x)^2 - (24-17*x)^2 < 0 := by
  have hx : 30*x < 44 := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_right
      (show 44 ≤ 30*x by grind) (show (0:R) ≤ 30*x+44 by grind)
    grind
  grind

/-- Use growth in y or its inverse. Avoid a single unit against an empty end. -/
theorem choose_direction (i j : Int) :
    ∃ e : Int, (e = 1 ∨ e = -1) ∧
      ¬ (e*i = 1 ∧ j = 0) ∧ ¬ (e*j = 1 ∧ i = 0) := by
  by_cases h : (i = 1 ∧ j = 0) ∨ (j = 1 ∧ i = 0)
  · exact ⟨-1, by omega⟩
  · exact ⟨1, by omega⟩

/-- A proper nonempty subset of far positions loses at least one degree.
Here r and k count far positions, P and Q bound the internal contributions,
and b is the common upper bound for the part of the end degree above 4. -/
theorem far_loss (r k P Q b full other : Int) (skipped : k < r)
    (powers : Q ≤ P)
    (lo : P + 2*(r-1) + 3 + b ≤ full)
    (hi : other ≤ Q + 2*(k-1) + 4 + b) : other < full := by omega

end Jones.TL₄.Line.Window
