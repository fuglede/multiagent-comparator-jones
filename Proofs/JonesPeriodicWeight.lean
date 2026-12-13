import Init.Grind

/-!
# The first prime weight in the three-intersection trace equation

See notes/jones-periodic-three-weight.md. The degree argument works
in any commutative ring with polynomial degree rules. We take the
degree of zero to be zero. In the application E is u Y d/dY over the
residue field and h is the nonzero quadratic coefficient of H_p.
-/

namespace Jones.Periodic.Weight
open Lean.Grind

/-- After clearing the denominator v of the first weight, a term
of weight -1 arises either from X^p or from t (A^m)^p. -/
theorem exponent (u v p r i w : Int) (pos : 0 < v)
    (source : (v*r = p*i ∧ p*(u*i-v*w) = -v) ∨
              (v*r = 1+p*i ∧ u+p*(u*i-v*w) = -v)) :
    p ∣ u*r+1 := by
  refine ⟨w, ?_⟩
  have eq : v * (u*r+1-p*w) = 0 := by
    rcases source with ⟨a,b⟩|⟨a,b⟩ <;> grind
  rw [Int.mul_eq_zero] at eq
  omega

variable {R : Type} [CommRing R]

structure Degree (R : Type) [CommRing R] where
  deg : R → Nat
  zero : deg 0 = 0
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → deg (a*b) = deg a + deg b
  add : ∀ a b, deg (a+b) ≤ max (deg a) (deg b)

structure Euler (d : Degree R) where
  E : R → R
  add : ∀ a b, E (a+b) = E a + E b
  mul : ∀ a b, E (a*b) = E a*b + a*E b
  bound : ∀ a, d.deg (E a) ≤ d.deg a

private theorem large (d : Degree R) (a b : R) (ha : 0 < d.deg a) (hb : b ≠ 0) :
    0 < d.deg (a*b) ∧ a*b ≠ 0 := by
  have az : a ≠ 0 := by intro e; rw [e,d.zero] at ha; omega
  have key := d.mul a b az hb
  constructor
  · omega
  · intro e; rw [e,d.zero] at key; omega

/-- A nonconstant D cannot make H(D) an eigenvector of E of
eigenvalue -1 if H starts with Z+hZ², h nonzero. We allow any
polynomial Q in place of the higher terms divided by D³. -/
theorem nonlinear (d : Degree R) (e : Euler d) (D h Q : R)
    (pos : 0 < d.deg D) (scalar : d.deg h = 0) (nz : h ≠ 0) (fixed : e.E h = 0) :
    let F := D + h*(D*D) + (D*D*D)*Q
    F + e.E F ≠ 0 := by
  dsimp only
  intro eq
  simp only [e.add, e.mul, fixed] at eq
  have Dnz : D ≠ 0 := by intro z; rw [z,d.zero] at pos; omega
  let Y := -1 - h*(D+2*e.E D) - D*(D*(Q+e.E Q)+3*e.E D*Q)
  have div : e.E D = D*Y := by dsimp [Y]; grind only
  let Z := -h*(1+2*Y) - D*(Q+e.E Q) - 3*e.E D*Q
  have div2 : D + e.E D = D*D*Z := by
    calc
      _ = D + D*Y := by rw [← div]
      _ = D*D*Z := by
        have zy : 1+Y = D*Z := by
          change 1 + (-1 - h*(D+2*e.E D) - D*(D*(Q+e.E Q)+3*e.E D*Q)) = _
          dsimp only [Z]
          grind only
        grind only
  have dd := d.mul D D Dnz Dnz
  have long : 0 < d.deg (D*D) := by omega
  have DDnz := (large d D D pos Dnz).2
  have zero : Z = 0 := by
    apply Classical.byContradiction
    intro ne
    have low := d.add D (e.E D)
    rw [div2, d.mul _ _ DDnz ne] at low
    have := e.bound D
    omega
  have neg : e.E D = -D := by rw [zero] at div2; grind only
  have rest : D*D*(h - D*(e.E Q - 2*Q)) = 0 := by grind only
  have last : h = D*(e.E Q - 2*Q) := by
    apply Classical.byContradiction
    intro no
    have nonzero : h - D*(e.E Q - 2*Q) ≠ 0 := by grind only
    exact (large d (D*D) _ long nonzero).2 rest
  have nonzero : e.E Q - 2*Q ≠ 0 := by intro z; rw [z] at last; grind only
  have high := (large d D _ pos nonzero).1
  rw [← last] at high
  omega

variable {d : Degree R}
attribute [local instance] Semiring.natCast Ring.intCast

private theorem monomial (e : Euler d) (Y u : R) (ey : e.E Y = u*Y)
    (n : Nat) : e.E (Y^n) = (Nat.cast n:R)*u*Y^n := by
  induction n with
  | zero =>
    have := e.mul 1 1
    grind
  | succ n ih =>
    rw [Semiring.pow_succ, e.mul, ih, ey, Semiring.natCast_succ]
    grind only

def poly (Y : R) : List (Nat × R) → R
  | [] => 0
  | (n,a)::l => a*Y^n + poly Y l

/-- The two sources in the reduction can have different signed exponents
before division by v. The resulting exponents r are nonnegative. -/
def Source (u v p : Int) (r : Nat) : Prop :=
  ∃ i w : Int, (v*r = p*i ∧ p*(u*i-v*w) = -v) ∨
                (v*r = 1+p*i ∧ u+p*(u*i-v*w) = -v)

theorem first_weight (e : Euler d) (Y : R) (u v p : Int)
    (pos : 0 < v) (char : (Int.cast p:R) = 0) (ey : e.E Y = (Int.cast u:R)*Y)
    (l : List (Nat × R))
    (src : ∀ a ∈ l, Source u v p a.1 ∧ e.E a.2 = 0) :
    poly Y l + e.E (poly Y l) = 0 := by
  induction l with
  | nil =>
    have := e.add 0 0
    rw [Semiring.add_zero] at this
    simp only [poly]
    grind
  | cons a l ih =>
    obtain ⟨r,c⟩ := a
    obtain ⟨⟨i,w,origin⟩,fix⟩ := src (r,c) (by simp)
    obtain ⟨z,hz⟩ := exponent u v p r i w pos origin
    have cast : (Int.cast (u*r+1):R) = (Int.cast (p*z):R) := congrArg (fun x : Int => (Int.cast x:R)) hz
    have tiny : 1 + (Nat.cast r:R)*(Int.cast u:R) = 0 := by
      rw [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_mul p z,char] at cast
      grind only
    have ev := monomial e Y _ ey r
    have tail := ih (fun a h => src a (List.mem_cons_of_mem _ h))
    change e.E c = 0 at fix
    simp only [poly,e.add,e.mul,ev,fix]
    grind only

theorem no_large_prime (e : Euler d) (Y D h Q : R) (u v p : Int)
    (vp : 0 < v) (char : (Int.cast p:R) = 0) (ey : e.E Y = (Int.cast u:R)*Y)
    (l : List (Nat × R))
    (src : ∀ a ∈ l, Source u v p a.1 ∧ e.E a.2 = 0)
    (pos : 0 < d.deg D) (scalar : d.deg h = 0) (nz : h ≠ 0) (fixed : e.E h = 0) :
    poly Y l ≠ D + h*(D*D) + (D*D*D)*Q := by
  intro eq
  have vanish := first_weight e Y u v p vp char ey l src
  rw [eq] at vanish
  exact nonlinear d e D h Q pos scalar nz fixed vanish

/-- In characteristic two or three the first correction is just D.
If m is divisible by the characteristic then D=C^m is a p-th power. -/
theorem no_power (e : Euler d) (D : R) (p : Nat) (char : (Nat.cast p:R) = 0)
    (nz : D^p ≠ 0) : D^p + e.E (D^p) ≠ 0 := by
  cases p with
  | zero =>
    have := e.mul 1 1
    grind
  | succ n =>
    have derivative (k : Nat) : e.E (D^(k+1)) = (Nat.cast (k+1):R)*D^k*e.E D := by
      induction k with
      | zero => grind
      | succ k ih =>
        rw [Semiring.pow_succ D (k+1), e.mul, ih, Semiring.natCast_succ (k+1),
            Semiring.pow_succ D k]
        grind only
    rw [derivative,char]
    grind only

/-- Remaining odd m>1. P_m(B,C)=B*factor, and with constant coefficient
B=1 this is 1+C*(-m+C*Q). The proof only needs that -m is a nonzero
scalar. The condition on degree zero encodes B(0)=1. -/
theorem no_odd_trace (d : Degree R) (B C h Q factor : R)
    (one : d.deg 1 = 0) (_nontrivial : (1:R) ≠ 0)
    (pos : 0 < d.deg C) (atZero : d.deg B = 0 → B = 1)
    (nz : h ≠ 0) (scalar : d.deg h = 0)
    (trace : B*factor = 1)
    (linear : B = 1 → 1 + C*(h+C*Q) = 1) : False := by
  have small := d.mul B factor (by grind) (by grind)
  rw [trace,one] at small
  have eq := linear (atZero (by omega))
  have ne : h+C*Q ≠ 0 := by
    intro zero
    have big := (large d C Q pos (by grind)).1
    have negprod : C*Q = h*(-1) := by grind only
    have mn := d.mul (-1) (-1) (by grind) (by grind)
    rw [show (-1:R)*(-1) = 1 by grind,one] at mn
    have prod := d.mul h (-1) nz (by grind)
    rw [negprod] at big
    omega
  have := (large d C _ pos ne).2
  grind only

def P (B C : R) : Nat → R
  | 0 => 2
  | 1 => B
  | k+2 => B*P B C (k+1) - C*P B C k

private theorem factor (B C : R) (k : Nat) :
    ∃ z, P B C (2*k+1) = B*z := by
  induction k with
  | zero => exact ⟨1,by simp only [P]; grind only⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨P B C (2*k+2) - C*z,?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, P, h]
    grind only

private theorem expansion (C : R) (k : Nat) :
    ∃ a b, P 1 C (k+1) = 1+C*a ∧
      P 1 C (k+2) = 1+C*(-(Nat.cast (k+2):R)+C*b) := by
  induction k with
  | zero =>
    refine ⟨0,0,?_⟩
    simp only [P]
    grind
  | succ k ih =>
    obtain ⟨a,b,h,g⟩ := ih
    refine ⟨-(Nat.cast (k+2):R)+C*b,b-a,g,?_⟩
    rw [P, g, h, Semiring.natCast_succ (k+2)]
    grind only

/-- Apply the small-prime degree argument directly to the trace recurrence. -/
theorem odd_factor (d : Degree R) (B C : R) (k : Nat)
    (one : d.deg 1 = 0) (nt : (1:R) ≠ 0)
    (pos : 0 < d.deg C) (atZero : d.deg B = 0 → B = 1)
    (nz : (Nat.cast (2*k+3):R) ≠ 0) : P B C (2*k+3) ≠ 1 := by
  intro trace
  obtain ⟨z,g⟩ := factor B C (k+1)
  rw [show 2*(k+1)+1 = 2*k+3 by omega,trace] at g
  obtain ⟨_,q,_,h⟩ := expansion C (2*k+1)
  have scalar (j : Nat) : d.deg (-(Nat.cast j:R)) = 0 := by
    induction j with
    | zero => rw [show -(Nat.cast 0:R) = 0 by grind,d.zero]
    | succ j ih =>
      have mn := d.mul (-1) (-1) (by grind) (by grind)
      rw [show (-1:R)*(-1) = 1 by grind,one] at mn
      rw [Semiring.natCast_succ, show -((Nat.cast j:R)+1) = -(Nat.cast j:R)+(-1) by grind]
      have := d.add (-(Nat.cast j:R)) (-1)
      omega
  apply no_odd_trace d B C (-(Nat.cast (2*k+3):R)) q z one nt pos atZero
      (by grind) (scalar _) g.symm
  intro e
  rw [e] at trace
  exact h.symm.trans trace

end Jones.Periodic.Weight
