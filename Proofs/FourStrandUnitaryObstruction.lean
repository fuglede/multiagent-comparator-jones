/-!
# A discriminant obstruction for four-strand Jones traces

At the phase chosen in notes/four-strand-unitary-obstruction.md, the standard
trace has the form -(a + i √3 b), the folded trace is -(3 + i √3) y
and both determinants are (1 + i √3)/2. This module checks the ordered
algebra of the incompatibility. The choice of phase and the spectral
argument for the braid matrices are in the paper proof.
-/

namespace Jones.TL₄.Unitary
open Lean.Grind Std
open Lean.Grind.OrderedRing

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Cubic discriminant divided by the square of the determinant. -/
def disc (a b : R) : R :=
  let n := a^2 + 3*b^2
  n^2 + 4*(a^3 + 9*a^2*b - 9*a*b^2 - 9*b^3) + 18*n - 27

private theorem folded_bound (y : R) (h : 3*y^2 ≤ 1) : 625*y ≤ 361 := by
  have := sq_nonneg (a := 625*y - 361)
  grind

private theorem lower_b (r b y : R) (lo : 1911 ≤ 1000*r) (hi : r ≤ 2)
    (hy : 3*y^2 ≤ 1) (hb : 2*(r^2-1)*b = r-2*y) : 88 ≤ 625*b := by
  have h := folded_bound y hy
  have := mul_nonneg (show 0 ≤ 2-r by grind) (show 0 ≤ 176*r-273 by grind)
  have := sq_nonneg (a := r-1)
  apply Classical.byContradiction
  intro bad
  have := mul_pos (show 0 < r^2-1 by grind) (show 0 < 88-625*b by grind)
  grind

private theorem lower_c (r c : R) (lo : 1911 ≤ 1000*r)
    (hc : (r^2-1)*c = (r^2-2)^2+(r^2-2)-1-r) : 277 ≤ 500*c := by
  have h : 0 ≤ 1000*r-1911 := by grind
  have h2 := mul_nonneg h h
  have h3 := mul_nonneg h2 h
  have h4 := mul_nonneg h3 h
  apply Classical.byContradiction
  intro bad
  have := mul_pos (show 0 < r^2-1 by grind) (show 0 < 277-500*c by grind)
  grind

private theorem disc_pos (c b : R) (hc : 277 ≤ 500*c) (hb : 88 ≤ 625*b) :
    0 < disc (c+3*b) b := by
  have u : 0 ≤ 500*c-277 := by grind
  have v : 0 ≤ 625*b-88 := by grind
  have uu := mul_nonneg u u
  have uv := mul_nonneg u v
  have vv := mul_nonneg v v
  have uuu := mul_nonneg uu u
  have uuv := mul_nonneg uu v
  have uvv := mul_nonneg uv v
  have vvv := mul_nonneg vv v
  have h₀ := mul_nonneg uuu u
  have h₁ := mul_nonneg uuu v
  have h₂ := mul_nonneg uuv v
  have h₃ := mul_nonneg uvv v
  have h₄ := mul_nonneg vvv v
  unfold disc
  grind

/-- No real trace parameters solve the two component equations and both
unitarity inequalities on the indicated interval. -/
theorem incompatible (r a b y : R) (lo : 1911 ≤ 1000*r) (hi : r ≤ 2)
    (realPart : 2*((r^2-2)^2+(r^2-2)-1) - 2*(r^2-1)*a - 6*y = -r)
    (imagPart : 2*(r^2-1)*b + 2*y = r)
    (folded : 3*y^2 ≤ 1) (standard : disc a b ≤ 0) : False := by
  have hb := lower_b r b y lo hi folded (by grind)
  have hc := lower_c r (a-3*b) lo (by grind)
  have pos := disc_pos (a-3*b) b hc hb
  rw [show a-3*b+3*b = a by grind] at pos
  grind

section Spectrum
variable {K : Type} [CommRing K]

private def cubicDisc (s e d : K) :=
  s^2*e^2 - 4*e^3 - 4*s^3*d - 27*d^2 + 18*s*e*d

private theorem vandermonde (p q h : K) :
    cubicDisc (p+q+h) (p*q+q*h+h*p) (p*q*h) =
      (p^2*h + q^2*p + h^2*q - q^2*h - h^2*p - p^2*q)^2 := by
  unfold cubicDisc
  grind

/-- The eigenvalues and their conjugates, here denoted by primes, are
reciprocal in pairs. The alternating sum of their ratios is purely imaginary. -/
private theorem spectral_equation (p q h p' q' h' d s s' v : K)
    (hp : p*p' = 1) (hq : q*q' = 1) (hh : h*h' = 1)
    (det : p*q*h = d) (tr : p+q+h = s) (ctr : p'+q'+h' = s')
    (alt : p*q'+q*h'+h*p'-q*p'-h*q'-p*h' = v) :
    cubicDisc s (d*s') d = (d*v)^2 := by
  subst d s s' v
  have he : p*q*h*(p'+q'+h') = p*q+q*h+h*p := by grind
  have hv : p*q*h*(p*q'+q*h'+h*p'-q*p'-h*q'-p*h') =
      p^2*h + q^2*p + h^2*q - q^2*h - h^2*p - p^2*q := by grind
  rw [he, hv, vandermonde]

private theorem specialize_disc (a b l j d : K) (hj : j = 2*d-1) (hd : d^2 = d-1)
    (eq : cubicDisc (-a-j*b) (d*(-a+j*b)) d = (d*(j*l))^2) :
    let n := a^2 + 3*b^2
    n^2 + 4*(a^3 + 9*a^2*b - 9*a*b^2 - 9*b^3) + 18*n - 27 + 3*l^2 = 0 := by
  unfold cubicDisc at eq
  have := congrArg (fun x => (1-d)^2*x) eq
  grind

/-- Real scalars in the ring containing the eigenvalues. -/
structure Scalars (R K : Type) [CommRing R] [CommRing K] where
  map : R → K
  inj : ∀ {a b}, map a = map b → a = b
  add : ∀ a b, map (a+b) = map a + map b
  sub : ∀ a b, map (a-b) = map a - map b
  mul : ∀ a b, map (a*b) = map a * map b
  pow : ∀ a (n : Nat), map (a^n) = map a ^ n
  num : ∀ n : Nat, map (OfNat.ofNat n) = OfNat.ofNat n

/-- The normalized Vandermonde is imaginary. Write it as j times the
real scalar l, where j = i √3. No distinctness of the roots is needed. -/
theorem disc_of_spectrum (f : Scalars R K) (a b l : R) (p q h p' q' h' d j : K)
    (hj : j = 2*d-1) (hd : d^2 = d-1)
    (hp : p*p' = 1) (hq : q*q' = 1) (hh : h*h' = 1)
    (det : p*q*h = d) (tr : p+q+h = -f.map a-j*f.map b)
    (ctr : p'+q'+h' = -f.map a+j*f.map b)
    (alt : p*q'+q*h'+h*p'-q*p'-h*q'-p*h' = j*f.map l) :
    disc a b ≤ 0 := by
  have eq := spectral_equation p q h p' q' h' d _ _ _ hp hq hh det tr ctr alt
  have he : disc a b + 3*l^2 = 0 := by
    apply f.inj
    simp only [disc, f.add, f.sub, f.mul, f.pow, f.num]
    exact specialize_disc _ _ _ j d hj hd eq
  have := sq_nonneg (a := l)
  grind

/-- The two folded eigenvalues have common phase up to opposite angular
offsets. Express their sum and difference in the two orthogonal directions. -/
theorem folded_of_spectrum (f : Scalars R K) (y m : R) (p q d j : K)
    (hj : j = 2*d-1) (hd : d^2 = d-1) (det : p*q = d)
    (tr : p+q = -(3+j)*f.map y) (dif : p-q = j*(3+j)*f.map m) :
    3*y^2 ≤ 1 := by
  have he : 4*(3*y^2+9*m^2) = 4 := by
    apply f.inj
    simp only [f.add, f.mul, f.pow, f.num]
    have eq : (1-d)*((-(3+j)*f.map y)^2-(j*(3+j)*f.map m)^2) = 4 := by
      rw [← tr, ← dif]
      grind
    grind
  have := sq_nonneg (a := m)
  grind

end Spectrum
end Jones.TL₄.Unitary
