import Proofs.TangleSecondOrder
import Proofs.TangleRationalBound
import Proofs.ConwayTriple

/-!
# From bracket columns to the rational triple estimate

Everything here is finite algebra on rational jets. In particular no
Taylor formula for the closure is an input. Log coefficients are defined
by multiplication through order three, using s = h + h^3/24 + O(h^5).
-/

namespace Jones.Arborescent.Box
open Lean.Grind Lean.Grind.OrderedRing Jones.TL₂.SecondOrder

def second (t c : Rat) := c+t^2/2
def third (t c l : Rat) := l+t*c+t^3/6

/-- Coefficients of b/a, obtained by clearing a in
1 + s b/a = exp(t h + c h² + l h³) mod h⁴. -/
structure Log (x : Col Rat) (t c l : Rat) : Prop where
  slope : x.b.c = x.a.c*t
  linear : x.b.l = x.a.l*t+x.a.c*second t c
  quadratic : x.b.q = x.a.q*t+x.a.l*second t c+x.a.c*(third t c l-t/24)

theorem Log.quad {x : Col Rat} {t c l : Rat} (h : Log x t c l) (f1 : f x = -1) :
    2*x.a.c^2*c = x.a.c^2-1 := by
  simp only [f,h.slope,h.linear,second] at f1
  grind

theorem Log.sum {x y : Col Rat} {t c l u d j : Rat} (h : Log x t c l)
    (k : Log y u d j) : Log (join x y) (t+u) (c+d) (l+j) := by
  constructor <;> simp only [join,mul,add,shift,h.slope,h.linear,h.quadratic,
    k.slope,k.linear,k.quadratic,second,third] <;> grind

/-- W from the squared modulus of a. -/
def Spread (x : Col Rat) (w : Rat) := kappa x.a = -(x.a.c^2)*w

theorem Spread.sum {x y : Col Rat} {w v : Rat} (h : Spread x w) (k : Spread y v) :
    Spread (join x y) (w+v) := by
  unfold Spread at *
  rw [show (join x y).a = mul x.a y.a from rfl, kappa_mul,h,k]
  simp only [mul]; grind

theorem close {x : Col Rat} {t c l w : Rat} (h : Log x t c l)
    (s : Spread x w) :
    12*kappa (pair x horizontal) = x.a.c^2 *
      (12*(c-1)^2 - 24*t*l - 12*(c+1)*t^2 - t^4 + t^2 - 12*w*t^2) := by
  simp only [pair,horizontal,join,add,neg,shift,mul,kappa,h.slope,h.linear,
    h.quadratic,second,third]
  simp only [Spread,kappa] at s
  have := congrArg (fun z => z*t^2) s
  grind

/-- The nonconstant coefficients of (R-1)(R_S-1) = -s², through h⁴.
The two constant terms are one. -/
structure Reciprocal (t c l u d j : Rat) : Prop where
  two : t*u = -1
  three : t * second u d + u * second t c = 0
  four : t * third u d j + second t c * second u d + u * third t c l = -(1/12)

theorem rotate_log {t c l u d j : Rat} (h : Reciprocal t c l u d j) :
    12*t^3*j = 12*t*l - 12*c^2+12*c-4+5*t^2-t^4 := by
  obtain ⟨e,a,b⟩ := h
  simp only [second,third] at a b
  have f := congrArg (fun z => t*z) a
  have g := congrArg (fun z => t^2*z) b
  have k : t^2*d = c+t^2/2-1/2 := by grind
  have := congrArg (fun z => z*(c+t^2/2-1)) k
  grind

/-- Reciprocal data come directly from rotating the bracket column. -/
theorem rotation {x : Col Rat} {t c l u d j : Rat} (h : Log x t c l)
    (k : Log (rotate x) u d j) (q : x.a.c ≠ 0) : Reciprocal t c l u d j := by
  obtain ⟨a,b,e⟩ := k
  simp only [rotate,neg,h.quadratic,h.linear,h.slope] at a b e
  have p : t*u = -1 := by grind
  have r : t * second u d + u * second t c = 0 := by grind
  refine ⟨p,r,?_⟩
  have := congrArg (fun z => z*x.a.l) r
  grind

/-- A finite descent records the shifts, reflections and rotations in
the nearest-integer Euclidean algorithm. Shifting t leaves l unchanged. -/
inductive Descent : Rat → Rat → Prop
  | start : Descent 1 0
  | mirror {q l} : Descent q l → Descent q (-l)
  | step {q p t c l u d j : Rat} (small : 2*p ≤ q) (size : p = 1 ∨ 2 ≤ p)
      (slope : q*t = p) (quadratic : 2*q^2*c = q^2-1)
      (rot : Reciprocal t c l u d j) (prev : Descent p j) : Descent q l

theorem Descent.bounds {q l : Rat} (h : Descent q l) :
    1 ≤ q ∧ (q = 1 → l = 0) ∧ -q ≤ 12*l ∧ 12*l ≤ q := by
  induction h with
  | start => decide +kernel
  | mirror h ih => grind
  | @step q p t c l u d j hi size slope quadratic rot prev ih =>
    have e := reciprocal p q t c l j slope quadratic (rotate_log rot)
    have hq : 2 ≤ q := by grind
    have pb := mul_nonneg (sq_nonneg (a := p)) (show 0 ≤ p-12*j by grind)
    have pc := mul_nonneg (sq_nonneg (a := p)) (show 0 ≤ p+12*j by grind)
    have ih' : (p = 1 ∧ 12*p^2*j = 0) ∨ (2 ≤ p ∧ -(p^3) ≤ 12*p^2*j ∧ 12*p^2*j ≤ p^3) := by
      rcases size with a|a <;> grind
    have b := cubic_step p q (12*q^2*l) (12*p^2*j) ih.1 hi (by grind) ih'
    have hqq : 0 < q^2 := by
      have := mul_pos (show 0 < q by grind) (show 0 < q by grind)
      grind
    refine ⟨by grind,by grind,?_,?_⟩
    · apply Classical.byContradiction
      intro r
      have := mul_pos hqq (show 0 < -q-12*l by grind)
      grind
    · apply Classical.byContradiction
      intro r
      have := mul_pos hqq (show 0 < 12*l-q by grind)
      grind

/-- A coefficient of size n is represented by n copies of an exponent.
The three entries are total mass and first and second raw moments. -/
inductive Moments (N : Rat) : Rat → Rat → Rat → Prop
  | empty : Moments N 0 0 0
  | append {q m r i} (xs : Moments N q m r) (lo : 0 ≤ i) (hi : i ≤ N) :
      Moments N (q+1) (m+i) (r+i^2)

/-- The coefficient of h² in exp(i h) is i²/2. Allow an arbitrary
common shift d in the exponents. -/
def Positive (x : Col Rat) : Prop :=
  ∃ d m r : Rat, Moments (x.a.c-1) x.a.c m r ∧
    x.a.l = m+d*x.a.c ∧ 2*x.a.q = r+2*d*m+d^2*x.a.c

theorem Moments.bounds {N q m r : Rat} (h : Moments N q m r) (a b : Rat) :
    0 ≤ q*b^2-2*a*b*m+a^2*r ∧ r ≤ N*m := by
  induction h with
  | empty => grind
  | @append q m r i h lo hi ih =>
    have := sq_nonneg (a := b-a*i)
    have := mul_nonneg lo (show 0 ≤ N-i by grind)
    grind

theorem variance {x : Col Rat} {w : Rat} (hx : Positive x)
    (hq : 1 ≤ x.a.c) (s : Spread x w) :
    0 ≤ w ∧ 4*w ≤ (x.a.c-1)^2 ∧ 4*w ≤ x.a.c^2 := by
  obtain ⟨d,m,r,h,p,e⟩ := hx
  obtain ⟨b,t⟩ := h.bounds x.a.c m
  have coeff : x.a.c^2*w = x.a.c*r-m^2 := by
    unfold Spread kappa at s
    have := congrArg (fun z => z*x.a.c) e
    grind
  have z : 0 < x.a.c := by grind
  have zz : 0 < x.a.c^2 := by have := mul_pos z z; grind
  have nonneg : 0 ≤ w := by
    apply Classical.byContradiction
    intro f
    have := congrArg (fun z => x.a.c*z) coeff
    have := mul_pos z (mul_pos zz (show 0 < -w by grind))
    grind
  have upper : 4*w ≤ (x.a.c-1)^2 := by
    have := mul_nonneg (show 0 ≤ x.a.c by grind)
      (show 0 ≤ (x.a.c-1)*m-r by grind)
    have := sq_nonneg (a := 2*m-x.a.c*(x.a.c-1))
    apply Classical.byContradiction
    intro f
    have := mul_pos zz (show 0 < 4*w-(x.a.c-1)^2 by grind)
    grind
  grind

/-- The box input consists of actual jets, an exponent expansion and
a reciprocal descent. Neither scalar estimate is supplied. -/
structure Data (x : Col Rat) (a t l w : Rat) : Prop where
  inverse : x.a.c*a = 1
  log : Log x t ((1-a^2)/2) l
  spread : Spread x w
  exponents : Positive x
  descent : Descent x.a.c l

theorem Data.scaled {x : Col Rat} {a t l w : Rat} (h : Data x a t l w) :
    0 ≤ a ∧ -1 ≤ 12*(a*l) ∧ 12*(a*l) ≤ 1 ∧ 0 ≤ a^2*w ∧ 4*(a^2*w) ≤ 1 := by
  obtain ⟨hq,_,dn,up⟩ := h.descent.bounds
  have inv := h.inverse
  have a0 : 0 ≤ a := by
    apply Classical.byContradiction
    intro bad
    have := mul_pos (show 0 < x.a.c by grind) (show 0 < -a by grind)
    grind
  have := mul_nonneg a0 (show 0 ≤ x.a.c-12*l by grind)
  have := mul_nonneg a0 (show 0 ≤ x.a.c+12*l by grind)
  obtain ⟨nw,_,uw⟩ := variance h.exponents hq h.spread
  have aa := sq_nonneg (a := a)
  have := mul_nonneg aa nw
  have := mul_nonneg aa (show 0 ≤ x.a.c^2-4*w by grind)
  have h2 : a^2*x.a.c^2 = 1 := by grind
  grind

/-- In particular, Log's second coefficient is forced by f = -1. -/
theorem of_log {x : Col Rat} {a t c l w : Rat} (inv : x.a.c*a = 1)
    (log : Log x t c l) (f1 : f x = -1) (spr : Spread x w) (exp : Positive x)
    (des : Descent x.a.c l) : Data x a t l w := by
  have e := log.quad f1
  have := congrArg (fun z => z*a^2) e
  have h2 : a^2*x.a.c^2 = 1 := by grind
  have ec : c = (1-a^2)/2 := by grind
  exact ⟨inv,ec ▸ log,spr,exp,des⟩

end Jones.Arborescent.Box
