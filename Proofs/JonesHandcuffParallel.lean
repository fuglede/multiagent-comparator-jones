import Init.Grind

/-!
# Parallel tangle and the first four Habiro coefficients

The topological identification of the channels, Habiro expansion,
and nonzero divisor used for cancellation in the Laurent ring are
inputs. See notes/jones-handcuff-parallel.md.
-/

namespace Jones.HandcuffParallel
open Lean.Grind

theorem integral_slope (m : Int) (zero : 3*(-m)-5*(-3*m) = 0) : m = 0 := by
  omega

/-- In the direction given by an adequate state, p and q are the
outward degrees of the normalized third and fifth polynomials.
For a diagram without negative crossings g is its Seifert genus. -/
theorem adequate (k p q : Int) (hk : 0 ≤ k) (hq : q = 2*p+4*k)
    (pos : k = 0 → ∃ g : Int, p = -2*g)
    (tie : (1 = 2+p ∧ 2+q ≤ 1) ∨ (1 = 2+q ∧ 2+p ≤ 1) ∨
      (2+p = 2+q ∧ 1 ≤ 2+p)) :
    k = 0 ∧ p = 0 ∧ q = 0 := by
  have : k = 0 := by omega
  obtain ⟨g, hg⟩ := pos this
  omega

variable {R : Type} [CommRing R]

def e (h : R) := h*h+h-1
def b (h : R) := h*(h-2)*(h*h-2)
def c (h : R) := h*h*h-h*h-3*h+1

def z2 (h : R) := h*h-2
def z3 (h : R) := h*h*h-3*h
def z5 (h : R) := h*h*h*h*h-5*h*h*h+5*h

def u3 (h x y : R) := x+(z3 h-z2 h)*y
def u5 (h x y r : R) := x+(z5 h-z2 h)*(y+(z5 h-z3 h)*r)
def v (h y r : R) := y+(z5 h-z2 h)*r

def p3 (h x y : R) := 1+(z3 h-h)*u3 h x y
def p5 (h x y r : R) := 1+(z5 h-h)*u5 h x y r
def middle (h p q : R) := h+(h*h-1)*p-e h*q
def factor (h : R) := h*(h*h-4)*(h*h-1)*(h+2)

theorem clean (h x y r : R) :
    middle h (p3 h x y) (p5 h x y r) =
    -(factor h * ((h-1)*u5 h x y r + b h*v h y r)) := by
  unfold middle p3 p5 factor u3 u5 v b e z2 z3 z5
  grind

/-- The factor b is 1 modulo h-1. -/
theorem parameter (h u z : R) (hz : (h-1)*u+b h*z = 0) :
    ∃ w, u = b h*w ∧ z = -(h-1)*w := by
  have hc : b h = 1+(h-1)*c h := by unfold b c; grind
  refine ⟨u+c h*z, ?_, ?_⟩
  · have := congrArg (fun a => c h*a) hz
    have := congrArg (fun a => a*u) hc
    grind
  · have := congrArg (fun a => a*z) hc
    grind

theorem solve (h x y r w : R)
    (hu : u5 h x y r = b h*w) (hv : v h y r = -(h-1)*w) :
    u3 h x y = e h*b h*w ∧
    x = (h-2)*e h*((h*h*h-h-1)*w+(z5 h-z2 h)*r) := by
  have hy : y = -(h-1)*w-(z5 h-z2 h)*r := by unfold v at hv; grind
  unfold u5 at hu
  rw [hy] at hu
  unfold u3
  rw [hy]
  unfold e b z2 z3 z5 at *
  grind

/-- Parameterize every exact zero. Here x,y are H₁,H₂ and
r = H₃ + (z₅-z₄)H₄. Conversely the displayed u₃,u₅ imply a zero. -/
theorem obstruction (h x y r : R)
    (cancel : ∀ a : R, factor h*a = 0 → a = 0)
    (zero : middle h (p3 h x y) (p5 h x y r) = 0) :
    ∃ w, u5 h x y r = b h*w ∧ v h y r = -(h-1)*w ∧
      u3 h x y = e h*b h*w ∧
      (z2 h-h)*x =
        (h-2)*(h-2)*(h+1)*e h*((h*h*h-h-1)*w+(z5 h-z2 h)*r) := by
  rw [clean] at zero
  have hz : (h-1)*u5 h x y r + b h*v h y r = 0 :=
    cancel _ (by grind)
  obtain ⟨w, hu, hv⟩ := parameter _ _ _ hz
  obtain ⟨hs, hx⟩ := solve _ _ _ _ _ hu hv
  refine ⟨w, hu, hv, hs, ?_⟩
  rw [hx]
  unfold z2
  grind

theorem converse (h x y r w : R)
    (h3 : u3 h x y = e h*b h*w) (h5 : u5 h x y r = b h*w) :
    middle h (p3 h x y) (p5 h x y r) = 0 := by
  unfold middle p3 p5
  rw [h3, h5]
  unfold z3 z5 e
  grind

theorem collision (h x y r : R) :
    p3 h x y - p5 h x y r =
      h*((h*h-4)*(u3 h x y-(h*h-1)*u5 h x y r)) := by
  unfold p3 p5 z3 z5
  grind

theorem at_i (x y r : R) :
    ((0:R)*0-4)*(u3 0 x y-(0*0-1)*u5 0 x y r) = -8*(x+2*y) := by
  unfold u3 u5 z2 z3 z5
  grind

theorem at_one (w r : R) :
    (2+1)*e (2:R)*((2*2*2-2-1)*w+(z5 2-z2 2)*r) = 75*w := by
  unfold e z5 z2
  grind

theorem last_channel (h s : R) :
    h-(h+1)*(1+e h*s)+(1+(h*h-1)*s) = -(h+1)*h*h*s := by
  unfold e
  grind

end Jones.HandcuffParallel
