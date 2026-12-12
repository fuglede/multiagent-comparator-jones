/-!
# Leading matrices for four-braid cyclotomic congruences

See notes/four-strand-cyclotomic-jets.md. These are polynomial identities
in an arbitrary commutative ring. The change of basis is cleared of its
two denominators, including the one vanishing at minus one.
-/

namespace Jones.TL₄.CyclotomicJets
open Lean.Grind

structure Plane (R : Type) where
  a : R
  b : R
  c : R
  d : R

structure Col (R : Type) where
  x : R
  y : R
  z : R

variable {R : Type} [CommRing R]

def lift (t p q r : R) : Col R :=
  ⟨p+q+r, (1+t)*(p+q), (1+t+t^2)*q⟩

def scale (k : R) (v : Col R) : Col R := ⟨k*v.x,k*v.y,k*v.z⟩

def s₁ (t : R) (v : Col R) : Col R := ⟨-t*v.x+v.y,v.y,v.z⟩
def s₂ (t : R) (v : Col R) : Col R := ⟨v.x,t*v.x-t*v.y+v.z,v.z⟩
def s₃ (t : R) (v : Col R) : Col R := ⟨v.x,v.y,t*v.y-t*v.z⟩

def turn (t : R) (v : Col R) := s₁ t (s₂ t v)
def rot (t : R) (v : Col R) := turn t (s₃ t v)

theorem triple (t p q r : R) :
    turn t (turn t (turn t (lift t p q r))) = lift t (t^3*p) q (t^3*r) := by
  simp only [turn,s₁,s₂,lift,Col.mk.injEq]
  grind

/-- I + f (σ₃ - I), with f the geometric sum. -/
def shear (t f : R) (v : Col R) : Col R :=
  ⟨v.x,v.y,v.z+f*(t*v.y-(1+t)*v.z)⟩

theorem shear_step (t f : R) (v : Col R) :
    s₃ t (shear t f v) = shear t (1-t*f) v := by
  simp only [s₃,shear,Col.mk.injEq]
  grind

theorem shear_block (t f p q r : R) :
    let u := 1+t+t^2
    let k := (1+t)*f*(t*p-(1+t^2)*q)
    scale u (shear t f (lift t p q r)) = lift t (u*p-k) (u*q+k) (u*r) := by
  simp only [scale,lift,shear,Col.mk.injEq]
  grind

theorem rot_block (t p q r : R) :
    let u := 1+t+t^2
    let x := 1+t
    scale (x*u) (rot t (lift t p q r)) =
      lift t (-t^2*p-x*t^2*(1+t^2)*q+t*u*r)
        (t*x^2*p-t^3*x*q) (-t*u*p-t*x*(1+t^2)*u*q-t*u*r) := by
  simp only [scale,lift,rot,turn,s₁,s₂,s₃,Col.mk.injEq]
  grind

def times (m n : Plane R) : Plane R :=
  ⟨m.a*n.a+m.b*n.c, m.a*n.b+m.b*n.d, m.c*n.a+m.d*n.c, m.c*n.b+m.d*n.d⟩

def sub (m n : Plane R) : Plane R := ⟨m.a-n.a,m.b-n.b,m.c-n.c,m.d-n.d⟩

def lie (m n : Plane R) := sub (times m n) (times n m)
def near (x : R) (m : Plane R) : Plane R := ⟨1+x*m.a,x*m.b,x*m.c,1+x*m.d⟩
def smul (x : R) (m : Plane R) : Plane R := ⟨x*m.a,x*m.b,x*m.c,x*m.d⟩

theorem difference (x y : R) (m n : Plane R) :
    sub (times (near x m) (near y n)) (times (near y n) (near x m)) =
      smul (x*y) (lie m n) := by
  simp only [sub,times,near,lie,smul,Plane.mk.injEq]
  grind

def E : Plane R := ⟨1,0,0,0⟩
def F : Plane R := ⟨1,2,-1,-2⟩

def iter (a m : R) : Nat → Plane R
  | 0 => smul a E
  | k+1 => lie (smul m F) (iter a m k)

/-- All positive iterates of ad(m F), grouped by parity. -/
theorem period (a m : R) (j : Nat) :
    iter a m (2*j+1) = smul (a*m^(2*j+1)) ⟨0,-2,-1,0⟩ ∧
    iter a m (2*j+2) = smul (a*m^(2*j+2)) ⟨-4,-6,3,4⟩ := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add,iter,E,F,smul,lie,sub,times,Plane.mk.injEq]
    grind
  | succ j ih =>
    rw [Nat.mul_succ]
    have step : iter a m (2*j+2+1) = smul (a*m^(2*j+2+1)) ⟨0,-2,-1,0⟩ := by
      rw [iter, ih.2]
      simp only [F,smul,lie,sub,times,Plane.mk.injEq,Semiring.pow_succ]
      grind
    refine ⟨step, ?_⟩
    rw [iter,step]
    simp only [F,smul,lie,sub,times,Plane.mk.injEq,Semiring.pow_succ]
    grind

theorem last_lie (a : R) (m : Plane R) :
    lie (smul a E) m = ⟨0,a*m.b,-a*m.c,0⟩ := by
  simp only [E,smul,lie,sub,times,Plane.mk.injEq]
  grind

/-- Numerator after clearing (1+t)² in the Jones trace difference. -/
def numerator (t : R) (m : Plane R) :=
  t*(-t^2*m.a - (1+t)*t^2*(1+t^2)*m.c + t*(1+t)^2*m.b - t^3*(1+t)*m.d)

theorem trace_factor (t : R) (m : Plane R) :
    numerator t ⟨(1+t)^2*m.a,m.b,m.c,(1+t)*m.d⟩ =
      (1+t)*(2*m.c + (1+t)*(-t^3*m.a+t^2*m.b-t^4*m.d+
        (-t^4+t^3-2*t^2+2*t-2)*m.c)) := by
  unfold numerator
  grind

end Jones.TL₄.CyclotomicJets
