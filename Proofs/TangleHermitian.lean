import Proofs.BracketTanglePairing

/-!
# An indefinite Hermitian form for algebraic tangle sums

See notes/jones-tangle-tree.md. The first section treats conjugate
variables as separate inputs. In the ordered part, d is the squared
loop value, H and J are the squared moduli of the two characters, and
F is minus the Hermitian pairing divided by the loop value.
-/

namespace Jones.TL₂.Hermitian
open Lean.Grind Std
open Lean.Grind.OrderedRing

section Identities
variable {K : Type} [CommRing K]

def beta (δ : K) (x : Vector K) : K := x.through + δ*x.capCup

theorem characters (δ : K) (x y : Vector K) :
    (stack δ x y).through = x.through*y.through ∧
    beta δ (stack δ x y) = beta δ x * beta δ y := by
  simp only [stack,beta]
  grind

theorem diagonal (δ : K) (x xc : Vector K) :
    δ * pairing δ x xc = beta δ x * beta δ xc - (1-δ^2)*x.through*xc.through := by
  simp only [pairing_matrix,beta]
  grind

def wedge (x y : Vector K) := x.through*y.capCup - x.capCup*y.through

/-- At a unit parameter xc and yc are the conjugates of x and y. -/
theorem gram (δ : K) (x xc y yc : Vector K) :
    pairing δ x y * pairing δ xc yc =
      pairing δ x xc * pairing δ y yc +
        (1-δ^2)*wedge x yc * wedge xc y := by
  simp only [pairing_matrix,wedge]
  grind

theorem twist (δ a b : K) (hab : a*b = 1) (loop : δ = -a^2-b^2) (x xc : Vector K) :
    pairing δ (stack δ x ⟨b,a⟩) (stack δ xc ⟨a,b⟩) = pairing δ x xc := by
  subst δ
  simp only [pairing_matrix,stack]
  grind

theorem rotate (δ : K) (x xc : Vector K) :
    pairing δ ⟨x.capCup,x.through⟩ ⟨xc.capCup,xc.through⟩ = pairing δ x xc := by
  simp only [pairing_matrix]
  grind

end Identities

section Bounds
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- At any node, J = (1-d)H - dF. The sum multiplies the characters. -/
structure Data (d : R) where
  H : R
  J : R
  F : R
  hH : 0 ≤ H
  hJ : 0 ≤ J
  eq : J = (1-d)*H - d*F

variable {d : R}

def SumOf (x y z : Data d) := z.H = x.H*y.H ∧ z.J = x.J*y.J

private theorem cancel {a b : R} (hd : 0 < d) (h : d*a = d*b) : a = b := by
  by_cases lt : a < b
  · have := mul_pos hd (show 0 < b-a by grind)
    grind
  by_cases gt : b < a
  · have := mul_pos hd (show 0 < a-b by grind)
    grind
  grind

theorem sum_formula (hd : 0 < d) {x y z : Data d} (h : SumOf x y z) :
    (1-d)*z.F = d*x.F*y.F + x.J*y.F + y.J*x.F + x.J*y.J := by
  obtain ⟨h₁,h₂⟩ := h
  have hx := x.eq
  have hy := y.eq
  have hz := z.eq
  have hh : d*((1-d)*z.F) = d*(d*x.F*y.F + x.J*y.F + y.J*x.F + x.J*y.J) := by
    grind
  exact cancel hd hh

theorem rational_pair (hd : 0 < d) {x y z : Data d} (h : SumOf x y z)
    (hx : x.F = -1) (hy : y.F = -1) :
    z.F = (1-d)*(x.H-1)*(y.H-1)-1 := by
  obtain ⟨h₁,h₂⟩ := h
  have := x.eq
  have := y.eq
  have := z.eq
  have hh : d*z.F = d*((1-d)*(x.H-1)*(y.H-1)-1) := by grind
  exact cancel hd hh

theorem attach (hd : 0 < d) {x y z : Data d} (h : SumOf x y z)
    (hy : y.F = -1) :
    z.F = y.J*x.F + (1-d)*x.H*(y.H-1) := by
  obtain ⟨h₁,h₂⟩ := h
  have := x.eq
  have := y.eq
  have := z.eq
  have hh : d*z.F = d*(y.J*x.F + (1-d)*x.H*(y.H-1)) := by grind
  exact cancel hd hh

theorem attach_lower (hd : 0 < d) (hi : d < 1) {x y z : Data d} (h : SumOf x y z)
    (hy : y.F = -1) (hl : 1 ≤ y.H) :
    y.J*x.F ≤ z.F := by
  rw [attach hd h hy]
  have := mul_nonneg (mul_nonneg (show 0 ≤ 1-d by grind) x.hH)
    (show 0 ≤ y.H-1 by grind)
  grind

theorem sum_lower (hd : 0 < d) {x y z : Data d} (h : SumOf x y z)
    (hx : 0 ≤ x.F) (hy : 0 ≤ y.F) :
    d*x.F*y.F ≤ (1-d)*z.F := by
  rw [sum_formula hd h]
  have := mul_nonneg x.hJ hy
  have := mul_nonneg y.hJ hx
  have := mul_nonneg x.hJ y.hJ
  grind

/-- Boundary twists and rotations preserve F. This predicate consequently
needs no control of how many such operations separate adjacent sums. -/
def Strong (x : Data d) := 3 < x.F ∧ 1-d < d*x.F

theorem strong_sum (hd : 0 < d) (hi : d < 1) {x y z : Data d}
    (h : SumOf x y z) (hx : Strong x) (hy : Strong y) : Strong z := by
  obtain ⟨ha,hb⟩ := hx
  obtain ⟨hc,he⟩ := hy
  have hl := sum_lower hd h (by grind) (by grind)
  have := mul_pos (show 0 < d*x.F-(1-d) by grind) (show 0 < y.F by grind)
  have hz : y.F < z.F := by
    apply Classical.byContradiction
    intro bad
    have := mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ y.F-z.F by grind)
    grind
  have := mul_pos hd (show 0 < z.F-y.F by grind)
  unfold Strong
  grind

theorem strong_attach (hd : 0 < d) (hi : d < 1) {x y z : Data d}
    (h : SumOf x y z) (hx : Strong x) (hy : y.F = -1) (hl : 1 ≤ y.H) :
    Strong z := by
  have le := attach_lower hd hi h hy hl
  obtain ⟨ha,hb⟩ := hx
  have he := y.eq
  have := mul_nonneg (show 0 ≤ 1-d by grind) (show 0 ≤ y.H-1 by grind)
  have := mul_nonneg (show 0 ≤ y.J-1 by grind) (show 0 ≤ x.F by grind)
  have := mul_nonneg (show 0 ≤ d by grind) (show 0 ≤ z.F-x.F by grind)
  unfold Strong
  grind

theorem strong_closure (hi : 5*d ≤ 3) {x y : Data d} (hx : Strong x) (hy : Strong y)
    {norm W : R} (hw : 0 ≤ W) (gram_eq : norm = d*x.F*y.F + (1-d)*W) :
    1 < norm := by
  obtain ⟨ha,hb⟩ := hx
  obtain ⟨hc,he⟩ := hy
  have := mul_nonneg (show 0 ≤ 1-d by grind) hw
  have := mul_pos (show 0 < d*x.F by grind) (show 0 < y.F-3 by grind)
  grind

/-- A common numerical bound for the rational inputs at even orders
8 through 28. The geometry supplying H is in the accompanying note. -/
theorem strong_pair (hl : 1 ≤ 20*d) (hi : 5*d ≤ 3) {x y z : Data d}
    (h : SumOf x y z) (hx : x.F = -1) (hy : y.F = -1)
    (a : 4-d ≤ x.H) (b : (3-d)^2 ≤ y.H) : Strong z := by
  have hd : 0 < d := by grind
  have he := rational_pair hd h hx hy
  have := sq_nonneg (a := d)
  -- Use integer multiples to avoid division in the coefficient ring.
  have floor (c : R) (hc : 0 ≤ c) (hle : 50*d ≤ c) (hc' : c ≤ 30) :
      (50-c)*(150-c)*((150-c)^2-2500) ≤ 6250000*(z.F+1) := by
    have h₁ := mul_nonneg (show 0 ≤ c-50*d by grind) (show 0 ≤ 300-c-50*d by grind)
    have h₂ := mul_nonneg (show 0 ≤ 50*(1-d)-(50-c) by grind) (show 0 ≤ x.H-1 by grind)
    have h₃ := mul_nonneg (show 0 ≤ 50-c by grind) (show 0 ≤ 50*(x.H-1)-(150-c) by grind)
    have h₄ := mul_nonneg (show 0 ≤ 2500*(1-d)*(x.H-1)-(50-c)*(150-c) by grind)
      (show 0 ≤ y.H-1 by grind)
    have h₅ := mul_nonneg (mul_nonneg (show 0 ≤ 50-c by grind) (show 0 ≤ 150-c by grind))
      (show 0 ≤ 2500*(y.H-1)-((150-c)^2-2500) by grind)
    grind
  have base := floor 30 (by grind) (by grind) (by grind)
  have hz : 3 < z.F := by grind
  refine ⟨hz,?_⟩
  by_cases h₁ : 50*d ≤ 3
  · have := floor 3 (by grind) h₁ (by grind)
    have := mul_nonneg (show 0 ≤ 20*d-1 by grind) (show 0 ≤ z.F+1 by grind)
    grind
  by_cases h₂ : 50*d ≤ 6
  · have := floor 6 (by grind) h₂ (by grind)
    have := mul_nonneg (show 0 ≤ 50*d-3 by grind) (show 0 ≤ z.F+1 by grind)
    grind
  by_cases h₃ : 50*d ≤ 15
  · have := floor 15 (by grind) h₃ (by grind)
    have := mul_nonneg (show 0 ≤ 50*d-6 by grind) (show 0 ≤ z.F+1 by grind)
    grind
  have := mul_nonneg (show 0 ≤ 50*d-15 by grind) (show 0 ≤ z.F+1 by grind)
  grind

/-- For unrestricted denominators we use a small parameter, and remember
a lower bound from any one leaf, even after further attachments. -/
theorem chain_start (hd : 0 < d) (hi : 4*d ≤ 1) {x y z : Data d}
    (h : SumOf x y z) (hx : x.F = -1) (hy : y.F = -1)
    (a : 7 ≤ 2*x.H) (b : 7 ≤ 2*y.H) :
    3 < z.F ∧ x.H ≤ z.F ∧ y.H ≤ z.F := by
  have he := rational_pair hd h hx hy
  have := mul_nonneg (show 0 ≤ 1-4*d by grind) (mul_nonneg
    (show 0 ≤ x.H-1 by grind) (show 0 ≤ y.H-1 by grind))
  have := mul_nonneg (show 0 ≤ 2*x.H-7 by grind) (show 0 ≤ 2*y.H-7 by grind)
  grind

theorem chain_step (hd : 0 < d) (hi : 4*d ≤ 1) {x y z : Data d}
    (h : SumOf x y z) (hx : 3 < x.F) (hy : y.F = -1)
    (b : 7 ≤ 2*y.H) :
    x.F ≤ z.F ∧ y.H ≤ z.F := by
  have le := attach_lower hd (by grind) h hy (by grind)
  have he := y.eq
  rw [hy] at he
  have := mul_nonneg (show 0 ≤ 1-4*d by grind) (show 0 ≤ y.H-1 by grind)
  have := mul_nonneg (show 0 ≤ y.J-1 by grind) (show 0 ≤ x.F-3 by grind)
  grind

theorem chain_closure (hi : 4*d ≤ 1) {x y : Data d}
    (hx : 2 ≤ 3*d*x.F) (hy : 3 < y.F)
    {norm W : R} (hw : 0 ≤ W) (gram_eq : norm = d*x.F*y.F + (1-d)*W) :
    2 < norm := by
  have := mul_nonneg (show 0 ≤ 1-d by grind) hw
  have := mul_pos (show 0 < d*x.F by grind) (show 0 < y.F-3 by grind)
  grind

end Bounds
end Jones.TL₂.Hermitian
