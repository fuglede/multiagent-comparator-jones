import Init.Grind

/-!
# Nonvanishing tests for a Jones twist line

The reduction to a simple dual graph and the chromatic coefficient
counts are on paper in notes/jones-reliability.md.
-/

namespace Jones.Reliability
open Lean.Grind

section
variable {R : Type} [CommRing R]

theorem reciprocal (x u v : R) (hu : (1-x)*u = x)
    (hv : (x-1)*v = 1) :
    (1-x)*(u+v+1) = 0 := by
  grind

/-- After series composition the two reciprocal coordinates add,
with denominators cleared. -/
theorem series (x y z : R)
    (h : (x+y-2)*z = x*y-1) :
    (z-1)*(x+y-2) = (x-1)*(y-1) := by
  grind

/-- For a complex number x+iy the unit-disk criterion gives
2 Re(1/(z-1)) ≤ -1 after multiplying by the positive norm. -/
theorem disk (x y : R) :
    2*(x-1)+((x-1)^2+y^2) = x^2+y^2-1 := by
  grind
end

def hit (n : Int) : Int := if n = 0 then 0 else 1

private theorem nonneg (a : Int) : 0 ≤ hit a := by
  unfold hit
  omega

private theorem pair (a b : Int) (h : a+b ≠ 0) : 1 ≤ hit a+hit b := by
  unfold hit
  omega

private theorem triple (a b c : Int) (h : a+b+c ≠ 0) :
    1 ≤ hit a+hit b+hit c := by
  unfold hit
  omega

private theorem five (a b c d x : Int) (h : hit a+hit b+hit c+hit d+hit x ≤ 1)
    (h0 : a+b+c+d+x = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ x = 0 := by
  unfold hit at h
  omega

/-- Internal sums of the singleton and pair bipartitions of the
graph with ab subdivided by x. For an edge ij, twice its nonzero
rate is m - qᵢ - qⱼ + rᵢⱼ. Only two such nonvanishings are needed
when the total is zero. -/
theorem subdivision (m a b c d x ac ad ax bc bd bx cd : Int)
    (total : a+b+c+d+x = 3*m)
    (va : m-a = c+d+x-ac-ad-ax)
    (vb : m-b = c+d+x-bc-bd-bx)
    (vc : m-c = a+b+d-ac-bc-cd)
    (vd : m-d = a+b+c-ad-bd-cd)
    (vx : 0 = a+b-ax-bx)
    (eac : m-a-c+ac ≠ 0) (ebd : m-b-d+bd ≠ 0) :
    1+hit m <
       hit a+hit b+hit c+hit d+hit x+
       hit ac+hit ad+hit ax+hit bc+hit bd+hit bx+hit cd := by
  have h₁ : ac+bc = ad+bd := by omega
  have h₂ : a+b+ac+bc = 2*m := by omega
  have h₃ : c+d+x = m+(ad+bd) := by omega
  have hq : 0 ≤ hit a+hit b ∧ 0 ≤ hit c+hit d+hit x := by
    have := nonneg a
    have := nonneg b
    have := nonneg c
    have := nonneg d
    have := nonneg x
    omega
  have he : 0 ≤ hit ac+hit bc ∧ 0 ≤ hit ad+hit bd ∧
      0 ≤ hit ax+hit bx ∧ 0 ≤ hit cd := by
    have := nonneg ac
    have := nonneg bc
    have := nonneg ad
    have := nonneg bd
    have := nonneg ax
    have := nonneg bx
    have := nonneg cd
    omega
  by_cases hm : m = 0
  · have zero : hit m = 0 := by simp [hit, hm]
    by_cases small : hit a+hit b+hit c+hit d+hit x ≤ 1
    · obtain ⟨ha,hb,hc,hd,hx⟩ := five a b c d x small (by omega)
      have := nonneg ad
      have := nonneg bc
      have one : hit ac = 1 := ite_eq_right (by omega)
      have two : hit bd = 1 := ite_eq_right (by omega)
      omega
    · omega
  · have one : hit m = 1 := ite_eq_right hm
    by_cases h : ac+bc = 0
    · have := pair a b (by omega)
      have := pair ax bx (by omega)
      have := triple c d x (by omega)
      omega
    · have := pair ac bc h
      have := pair ad bd (by omega)
      by_cases h' : a+b = 0
      · have := triple c d x (by omega)
        omega
      · have := pair a b h'
        omega

end Jones.Reliability
