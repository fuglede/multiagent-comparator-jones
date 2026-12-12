/-!
# Scalar inequalities for the three-rational base of the cut argument

See notes/jones-arborescent-curvature.md. We clear denominators in
the cubic log recurrence and in the curvature formula. No analytic
functions, diagram classification or positivity of bracket coefficients
are assumed in the underlying ring.
-/

namespace Jones.TL₂.SecondOrder
open Lean.Grind Std
open Lean.Grind.OrderedRing

/-- Clear the denominators after taking the cubic term of the log
of the rotated ratio. -/
theorem reciprocal {R : Type} [CommRing R] (p q t C l lS : R)
    (slope : q*t = p) (quadratic : 2*q^2*C = q^2-1)
    (cubic : 12*t^3*lS = 12*t*l - 12*C^2+12*C-4+5*t^2-t^4) :
    12*p*q*(q^2*l-p^2*lS) = q^4+p^4-5*q^2*p^2+3 := by
  subst p
  have h := congrArg (fun x => x^2) quadratic
  have h' := congrArg (fun x => q^2*x) quadratic
  have h'' := congrArg (fun x => q^4*x) cubic
  grind

section Estimates
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem sq_ge {a b : R} (ha : 0 ≤ a) (h : a ≤ b) : a^2 ≤ b^2 := by
  have := mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  grind

private theorem cube_ge {a b : R} (ha : 0 ≤ a) (h : a ≤ b) : a^3 ≤ b^3 := by
  have := mul_nonneg (show 0 ≤ b-a by grind) (sq_nonneg (a := b))
  have := mul_nonneg (show 0 ≤ b^2-a^2 by have := sq_ge ha h; grind) ha
  grind

private theorem numerator (p q : R) (lo : 1 ≤ p) (hi : 2*p ≤ q) :
    -(q^4) ≤ q^4+p^4-5*q^2*p^2+3 ∧ q^4+p^4-5*q^2*p^2+3 ≤ q^4 := by
  have h : 1 ≤ p^2 := by have := sq_ge (show (0:R) ≤ 1 by grind) lo; grind
  have h' : 1 ≤ p^4 := by have := sq_ge (show (0:R) ≤ 1 by grind) h; grind
  have hh : 0 ≤ q^2-4*p^2 := by have := sq_ge (show 0 ≤ 2*p by grind) hi; grind
  have := mul_nonneg hh (sq_nonneg (a := p))
  have := mul_nonneg hh (sq_nonneg (a := q))
  grind

/-- Use a mirror if necessary so the reduced numerator p is positive.
Here x = 12 q² ℓ and y = 12 p² ℓ_S. The induction hypothesis comes
from the smaller denominator p. -/
theorem cubic_step (p q x y : R) (lo : 1 ≤ p) (hi : 2*p ≤ q)
    (eq : p*q*(x-y) = q^4+p^4-5*q^2*p^2+3)
    (ih : (p = 1 ∧ y = 0) ∨ (2 ≤ p ∧ -(p^3) ≤ y ∧ y ≤ p^3)) :
    -(q^3) ≤ x ∧ x ≤ q^3 := by
  obtain ⟨hl,hu⟩ := numerator p q lo hi
  have hq := mul_pos (show 0 < p by grind) (show 0 < q by grind)
  have bound : q^4 ≤ p*q*(q^3+y) ∧ q^4 ≤ p*q*(q^3-y) := by
    rcases ih with ⟨rfl,rfl⟩|⟨hp,hy,hy'⟩
    · grind
    · have h := cube_ge (show 0 ≤ 2*p by grind) hi
      have h' : 0 ≤ q^3 := by have := cube_ge (show (0:R) ≤ 0 by grind) (show 0 ≤ q by grind); grind
      have := mul_nonneg (show 0 ≤ p-2 by grind) (sq_nonneg (a := q^2))
      have := mul_nonneg (show 0 ≤ p*q by grind) (show 0 ≤ q^3+2*y by grind)
      have := mul_nonneg (show 0 ≤ p*q by grind) (show 0 ≤ q^3-2*y by grind)
      grind
  constructor
  · apply Classical.byContradiction
    intro bad
    have := mul_pos hq (show 0 < -q^3-x by grind)
    grind
  · apply Classical.byContradiction
    intro bad
    have := mul_pos hq (show 0 < x-q^3 by grind)
    grind

/-- The three simultaneous denominator bounds before the final estimate. -/
theorem sizes (a b c Q : R) (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 5 ≤ c) (h : Q = a*b*c) :
    30 ≤ Q ∧ 15*a ≤ Q ∧ 10*b ≤ Q ∧ 6*c ≤ Q := by
  have hab := mul_nonneg (show 0 ≤ a-2 by grind) (show 0 ≤ b-3 by grind)
  have hac := mul_nonneg (show 0 ≤ a-2 by grind) (show 0 ≤ c-5 by grind)
  have hbc := mul_nonneg (show 0 ≤ b-3 by grind) (show 0 ≤ c-5 by grind)
  have := mul_nonneg (show 0 ≤ a*b-6 by grind) (show 0 ≤ c by grind)
  have := mul_nonneg (show 0 ≤ a*c-10 by grind) (show 0 ≤ b by grind)
  have := mul_nonneg (show 0 ≤ b*c-15 by grind) (show 0 ≤ a by grind)
  grind

/-- Formula (7) with L = sign(E) times the sum of cubic log coefficients
and e2 = E². Use 900 U ≤ 361 from the three reciprocal squares.
The two inputs on L and W are the sums of the individual bounds (4). -/
theorem triple_bound (a b c Q U L W e2 k : R)
    (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 5 ≤ c) (h : Q = a*b*c)
    (hu : 0 ≤ U) (hu' : 900*U ≤ 361) (he : e2 ≤ 1)
    (hl : 12*L ≤ a+b+c) (hw : 4*W ≤ a^2+b^2+c^2)
    (eq : 12*k = 3*Q^2*(1-U)^2 - 24*Q*L - 6*(5-U) + 1-e2 - 12*W) :
    67321*Q^2 ≤ 3240000*k ∧ (49 ≤ Q → 48 < k) := by
  obtain ⟨hq,h₁,h₂,h₃⟩ := sizes a b c Q ha hb hc h
  have := sq_ge (show 0 ≤ 15*a by grind) h₁
  have := sq_ge (show 0 ≤ 10*b by grind) h₂
  have := sq_ge (show 0 ≤ 6*c by grind) h₃
  have := sq_ge (show (0:R) ≤ 30 by grind) hq
  have := mul_nonneg (show 0 ≤ Q by grind) (show 0 ≤ 361-900*U by grind)
  have := sq_ge (show 0 ≤ 539*Q by grind) (show 539*Q ≤ 900*Q*(1-U) by grind)
  have := mul_nonneg (show 0 ≤ Q by grind) (show 0 ≤ Q-36*L by grind)
  have bound : 67321*Q^2 ≤ 3240000*k := by grind
  refine ⟨bound,fun large => ?_⟩
  have := sq_ge (show (0:R) ≤ 49 by grind) large
  grind

end Estimates

private def ell (n : Rat) := (n^4-5*n^2+4)/(12*n^3)

private def pretzel (a b c : Rat) : Rat :=
  let Q := a*b*c
  let E := 1/a+1/b+1/c
  let U := 1/a^2+1/b^2+1/c^2
  let W := (a^2+b^2+c^2-3)/12
  Q^2*(1-U)^2/4 - 2*Q^2*E*(ell a+ell b+ell c) - (5-U)/2 + 1/12 - 1/(12*Q^2) - W

theorem small_triples : pretzel (-2) 3 5 = 48 ∧ pretzel (-2) 3 7 = 216 := by
  decide +kernel

end Jones.TL₂.SecondOrder
