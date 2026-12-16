/-!
# Connected degree four in the Seifert formula

The input from Bar-Natan–Lawrence (27), (29) is a product of an overall
factor, an exponential of theta and the contraction of the wheel product.
We work in the truncation at internal degree four and leave *all* wheel and
contraction constants unknown. The output functional is twice the coefficient
of the connected degree-four basis element in Massuyeau–Moussard (4.1).
No Lean statement about a topological LMO functor is assumed here.
-/
namespace Jones.Arborescent.LMO
open Lean.Grind

/-- Degree zero is one. The entries are the coefficients of the 2-wheel,
the 4-wheel and the disjoint pair of 2-wheels. -/
structure Wheels where
  two : Rat
  four : Rat
  pair : Rat
deriving Repr, DecidableEq

def Wheels.mul (x y : Wheels) : Wheels :=
  ⟨x.two+y.two, x.four+y.four, x.pair+y.pair+x.two*y.two⟩

def expW (a b : Rat) : Wheels := ⟨a,b,a*a/2⟩

theorem expW_mul (a b c d : Rat) :
    (expW a b).mul (expW c d) = expW (a+c) (b+d) := by
  simp only [Wheels.mul,expW,Wheels.mk.injEq]
  grind

/-- The third coordinate is the coefficient of the disconnected theta
square. Multiplying two degree-two terms changes only this coordinate. -/
structure Closed where
  theta : Rat
  connected : Rat
  square : Rat

def Closed.mul (x y : Closed) : Closed :=
  ⟨x.theta+y.theta, x.connected+y.connected, x.square+y.square+x.theta*y.theta⟩

def expTheta (t : Rat) : Closed := ⟨t,0,t*t/2⟩
def Closed.L (x : Closed) : Rat := 2*x.connected

/-- Universal scalars, including both connected and disconnected images
of the two possible inputs with four legs. -/
structure Params where
  unitFactor : Closed
  w2 : Rat
  w4 : Rat
  theta2 : Rat
  conn22 : Rat
  conn4 : Rat
  disc22 : Rat
  disc4 : Rat

namespace Params

/-- Contracting four legs involves exactly two struts. 'e' is the signed
inverse Euler number. Symmetry factors are included in the unknowns. -/
def contract (p : Params) (e : Rat) (w : Wheels) : Closed :=
  ⟨e*p.theta2*w.two,
    e^2*(p.conn22*w.pair + p.conn4*w.four),
    e^2*(p.disc22*w.pair + p.disc4*w.four)⟩

/-- Start with Ω². Each fibre contributes Ω⁻¹ times Ω with its legs
divided by the multiplicity q. -/
def product (p : Params) : List Rat → Wheels
  | [] => (expW p.w2 p.w4).mul (expW p.w2 p.w4)
  | q :: qs =>
    ((expW (-p.w2) (-p.w4)).mul (expW (p.w2*(1/q^2)) (p.w4*((1/q^2)^2)))).mul
      (p.product qs)

def u : List Rat → Rat
  | [] => 2
  | q::qs => u qs - 1 + 1/q^2

def v : List Rat → Rat
  | [] => 2
  | q::qs => v qs - 1 + (1/q^2)^2

theorem product_eq (p : Params) (qs : List Rat) :
    p.product qs = expW (p.w2*u qs) (p.w4*v qs) := by
  induction qs with
  | nil =>
    rw [product,expW_mul,u,v]
    congr 1 <;> grind
  | cons q qs ih =>
    rw [product,ih,expW_mul,expW_mul,u,v]
    congr 1 <;> grind

def value (p : Params) (phase e : Rat) (qs : List Rat) : Rat :=
  ((p.unitFactor.mul (expTheta phase)).mul (p.contract e (p.product qs))).L

def C (p : Params) := p.unitFactor.L
def alpha (p : Params) := p.conn22*p.w2^2
def beta (p : Params) := -2*p.conn4*p.w4

/-- Formula (7.1) at arbitrary length, including the additive constant.
No convention on the sign of the inverse Euler number or the phase. -/
theorem universal (p : Params) (phase e : Rat) (qs : List Rat) :
    p.value phase e qs = p.C + e^2*(p.alpha*(u qs)^2 - p.beta*v qs) := by
  rw [value,product_eq]
  simp only [C,Closed.L,Closed.mul,expTheta,contract,expW,alpha,beta]
  grind

def seifert (p : Params) (qs : List Rat) : Rat := p.value 0 qs.prod qs

theorem forget_sign (p : Params) (phase e : Rat) (qs : List Rat)
    (euler : e^2 = qs.prod^2) : p.value phase e qs = p.seifert qs := by
  rw [seifert,universal,universal,euler]

theorem closed_form (p : Params) (qs : List Rat) :
    p.seifert qs = p.C + qs.prod^2*(u qs)^2*p.alpha + (-(qs.prod^2*v qs))*p.beta := by
  rw [seifert,universal]
  grind

/-- Two concrete genus-one Heegaard fillings suffice. -/
theorem lens (p : Params) (s : p.seifert [2,3] = 0) (t : p.seifert [5,7] = 0) :
    p.alpha = p.beta ∧ p.C = -2*p.alpha := by
  rw [closed_form] at s t
  have a : ([2,3] : List Rat).prod^2 * u [2,3]^2 = 169/36 := by decide +kernel
  have b : -(([2,3] : List Rat).prod^2 * v [2,3]) = -97/36 := by decide +kernel
  have c : ([5,7] : List Rat).prod^2 * u [5,7]^2 = 5476/1225 := by decide +kernel
  have d : -(([5,7] : List Rat).prod^2 * v [5,7]) = -3026/1225 := by decide +kernel
  rw [a,b] at s
  rw [c,d] at t
  grind

end Params
end Jones.Arborescent.LMO
