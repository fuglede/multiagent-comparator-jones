/-!
# Second-order bracket gluing at determinant one

See notes/jones-arborescent-curvature.md. The two coordinates of a
column represent (a, i b) in the bracket basis, with s = -δ/i.
Jets store the coefficients of 1, s and s². The scalar identities
work in a commutative ring, with twice the correction to avoid division.
-/

namespace Jones.TL₂.SecondOrder
open Lean.Grind Std
open Lean.Grind.OrderedRing

structure Jet (R : Type) where
  c : R
  l : R
  q : R

structure Col (R : Type) where
  a : Jet R
  b : Jet R

variable {R : Type} [CommRing R]

def add (x y : Jet R) : Jet R := ⟨x.c+y.c, x.l+y.l, x.q+y.q⟩
def neg (x : Jet R) : Jet R := ⟨-x.c, -x.l, -x.q⟩
def shift (x : Jet R) : Jet R := ⟨0, x.c, x.l⟩
def mul (x y : Jet R) : Jet R :=
  ⟨x.c*y.c, x.c*y.l+x.l*y.c, x.c*y.q+x.l*y.l+x.q*y.c⟩

def horizontal : Col R := ⟨⟨1,0,0⟩, ⟨0,0,0⟩⟩
def vertical : Col R := ⟨⟨0,0,0⟩, ⟨1,0,0⟩⟩

def join (x y : Col R) : Col R :=
  ⟨mul x.a y.a, add (add (mul x.a y.b) (mul x.b y.a)) (shift (mul x.b y.b))⟩

def pair (x y : Col R) : Jet R :=
  add (join x y).b (neg (shift (join x y).a))

def rotate (x : Col R) : Col R := ⟨x.b, neg x.a⟩

/-- The diagonal entries are exp(∓h/2), with h = s + O(s³). -/
def twist (half eighth : R) (x : Col R) : Col R :=
  ⟨mul ⟨1,-half,eighth⟩ x.a, add x.a (mul ⟨1,half,eighth⟩ x.b)⟩

/-- Coefficient of θ² in the squared modulus at s = iθ + O(θ³). -/
def kappa (x : Jet R) := x.l^2 - 2*x.c*x.q

def f (x : Col R) := 2*(x.a.c*x.b.l-x.a.l*x.b.c)-x.a.c^2-x.b.c^2

theorem kappa_mul (x y : Jet R) :
    kappa (mul x y) = x.c^2*kappa y + y.c^2*kappa x := by
  simp only [kappa,mul]
  grind

theorem f_rotate (x : Col R) : f (rotate x) = f x := by
  simp only [rotate,f,neg]
  grind

theorem f_twist (u v : R) (h : 2*u = 1) (x : Col R) : f (twist u v x) = f x := by
  simp only [twist,f,mul,add]
  grind

theorem f_join (x y : Col R) :
    f (join x y) = x.a.c^2*f y + y.a.c^2*f x + x.a.c^2*y.a.c^2 := by
  simp only [join,f,mul,add,shift]
  grind

/-- Both generators are self-adjoint for the symmetric gluing form.
Here u and v stand for exp(-h/2) and exp(h/2). -/
theorem transfer (a b c d s u v : R) (h : v-u = s) :
    (b*d+(-a)*c+s*((-a)*d-b*c) = a*(-c)+b*d+s*(b*(-c)-a*d)) ∧
    ((u*a)*d+(a+v*b)*c+s*((a+v*b)*d-(u*a)*c) =
      a*(c+v*d)+b*(u*c)+s*(b*(c+v*d)-a*(u*c))) := by
  grind

/-- The rows (d,c), (-b,a) send (a,b) to (1,0). The adjoint inverse
sends (c,d) to (0,1). -/
theorem normalize (a b c d : R) (h : a*d+b*c = 1) :
    d*a-c*(-b) = 1 ∧ d*a+c*b = 1 ∧ -b*a+a*b = 0 ∧
    d*c-c*d = 0 ∧ b*c+a*d = 1 := by
  grind

/-- The difference between the paired bracket and the product of
the rational fillings starts with the off-diagonal product. -/
theorem difference (a b c d s : R) :
    a*d+b*c+s*(b*d-a*c) - (a+s*b)*(d-s*c) = (1+s^2)*b*c := by
  grind

theorem cut (x y : Col R) (ha : x.a.c = 1) (hb : x.b.c = 0)
    (hc : y.a.c = 0) (hd : y.b.c = 1) :
    2*(kappa (pair x y) - kappa (pair x vertical) - kappa (pair horizontal y)) =
      (f x + 1)*(f y + 1) := by
  simp only [kappa,pair,join,horizontal,vertical,add,neg,mul,shift,f,ha,hb,hc,hd]
  grind

section Bounds
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- At a sum in a knot at least one of two proper rational children
has odd denominator, hence squared height at least nine. -/
theorem start (x y : Col R) (hx : f x = -1) (hy : f y = -1)
    (px : 4 ≤ x.a.c^2) (py : 4 ≤ y.a.c^2) (odd : 9 ≤ x.a.c^2 ∨ 9 ≤ y.a.c^2) :
    23 ≤ f (join x y) := by
  rw [f_join,hx,hy]
  cases odd with
  | inl h =>
    have := mul_nonneg (show 0 ≤ x.a.c^2-9 by grind) (show 0 ≤ y.a.c^2-4 by grind)
    grind
  | inr h =>
    have := mul_nonneg (show 0 ≤ x.a.c^2-4 by grind) (show 0 ≤ y.a.c^2-9 by grind)
    grind

theorem attach (x y : Col R) (hx : 23 ≤ f x) (hy : f y = -1) (py : 4 ≤ y.a.c^2) :
    23 ≤ f (join x y) ∧ 23 ≤ f (join y x) := by
  rw [f_join,f_join,hy]
  have := mul_nonneg (show 0 ≤ f x-23 by grind) (sq_nonneg (a := y.a.c))
  have := mul_nonneg (sq_nonneg (a := x.a.c)) (show 0 ≤ y.a.c^2-1 by grind)
  grind

theorem branch (x y : Col R) (hx : 23 ≤ f x) (hy : 23 ≤ f y)
    (connected : 1 ≤ x.a.c^2+y.a.c^2) : 23 ≤ f (join x y) := by
  rw [f_join]
  have := mul_nonneg (show 0 ≤ f x-23 by grind) (sq_nonneg (a := y.a.c))
  have := mul_nonneg (show 0 ≤ f y-23 by grind) (sq_nonneg (a := x.a.c))
  have := mul_nonneg (sq_nonneg (a := x.a.c)) (sq_nonneg (a := y.a.c))
  grind

theorem cut_bound (x y : Col R) (ha : x.a.c = 1) (hb : x.b.c = 0)
    (hc : y.a.c = 0) (hd : y.b.c = 1) (hx : 23 ≤ f x) (hy : 23 ≤ f y) :
    288 + kappa (pair x vertical) + kappa (pair horizontal y) ≤ kappa (pair x y) := by
  have := cut x y ha hb hc hd
  have := mul_nonneg (show 0 ≤ f x-23 by grind) (show 0 ≤ f y-23 by grind)
  grind

end Bounds
end Jones.TL₂.SecondOrder
