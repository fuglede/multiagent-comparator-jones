import Init.Grind

/-!
# Growth at a cube root under alternating returns to one triple

The inputs are the scalar triangle inequalities obtained from the
through coefficients. The theorem covers an arbitrary number of
intervening powers. See notes/jones-triple-returns.md.
-/

namespace Jones.TripleReturns
open Lean.Grind Std Lean.Grind.OrderedRing

structure State (R : Type) where
  z : R
  x : R
  f : R
  l : R

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Large (h a : R) : Prop := 4 ≤ a ∧ 16+36*h ≤ 7*a

def Good (s : State R) : Prop :=
  1 ≤ s.z ∧ 7*s.x ≤ 4*s.z ∧ 7*s.f ≤ 9*s.z ∧ 4*s.l ≤ 3*s.z

/-- One step reads a power of the fixed twist, then another circle.
The last power of the fixed twist is accounted for at closure. -/
structure Step (h : R) (s t : State R) (a b y : R) : Prop where
  large : Large h a
  power : 1 ≤ b
  first : a*s.z ≤ y+s.x+h*s.f
  second : 3*b*y ≤ t.z+s.z
  x : t.x ≤ s.x+a*s.z
  f : t.f ≤ s.f+s.z+t.z
  l : t.l ≤ s.l+a+b

inductive Chain (h : R) : State R → Prop
  | start (z : R) (hz : 1 ≤ z) : Chain h ⟨z,0,z,0⟩
  | next {s t : State R} {a b y : R} : Chain h s → Step h s t a b y → Chain h t

variable {h a b y : R} {s t : State R}

private theorem budget (hh : 0 ≤ h) (g : Good s) (ha : Large h a) :
    4*(s.x+h*s.f) ≤ a*s.z := by
  obtain ⟨hz,hx,hf,_⟩ := g
  have := mul_le_mul_of_nonneg_left hf hh
  have := mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ s.z by grind)
  grind

theorem growth (hh : 0 ≤ h) (g : Good s) (p : Step h s t a b y) :
    2*a*b*s.z ≤ t.z ∧ 8*s.z ≤ t.z := by
  have e := budget hh g p.large
  have hz := g.1
  have ha := p.large.1
  have hb := p.power
  have q := p.first
  have f := p.second
  have m := mul_le_mul_of_nonneg_left
    (show 3*a*s.z ≤ 4*y by grind) (show 0 ≤ b by grind)
  have := mul_le_mul_of_nonneg_right hb (show 0 ≤ a by grind)
  have := mul_le_mul_of_nonneg_right (show 4 ≤ a*b by grind) (show 0 ≤ s.z by grind)
  grind

theorem good (hh : 0 ≤ h) (c : Chain h s) : Good s := by
  induction c with
  | start z hz => simp only [Good]; grind
  | @next s t a b y _ p ih =>
    obtain ⟨lo,hi⟩ := growth hh ih p
    have ha := p.large.1
    have hb := p.power
    have hx := p.x
    have hf := p.f
    have hl := p.l
    obtain ⟨hz,x,f,l⟩ := ih
    have az := mul_le_mul_of_nonneg_right ha (show 0 ≤ s.z by grind)
    have az' := mul_le_mul_of_nonneg_left hz (show 0 ≤ a by grind)
    have ba := mul_le_mul_of_nonneg_right hb (show 0 ≤ a*s.z by grind)
    have ab := mul_le_mul_of_nonneg_right
      (show 4 ≤ a*s.z by grind) (show 0 ≤ b by grind)
    unfold Good
    grind

/-- D is the magnitude of the Euler derivative at the cube root. -/
theorem derivative (hh : 0 ≤ h) (c : Chain h s) (p : Step h s t a b y)
    {last D : R} (ha : Large h last)
    (close : 3*last*t.z ≤ D+3*(t.x+h*t.f)+6*(t.l+last)) :
    3*last*t.z ≤ 8*D ∧ 0 < D := by
  have g := good hh (c.next p)
  have err := budget hh g ha
  have lo := (growth hh (good hh c) p).2
  have := (good hh c).1
  have := g.2.2.2
  have := mul_le_mul_of_nonneg_right ha.1 (show 0 ≤ t.z by grind)
  have := mul_le_mul_of_nonneg_left
    (show 8 ≤ t.z by grind) (show 0 ≤ last by have := ha.1; grind)
  grind

end Jones.TripleReturns
