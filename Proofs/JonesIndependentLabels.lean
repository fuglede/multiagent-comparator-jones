import Init.Grind

/-!
# Independent crossing label tests

See notes/jones-independent-labels.md for the two-variable lift.
See notes/jones-independent-signs.md and notes/jones-independent-six.md
for the sign graphs and the genus-five and genus-six arguments.
The state formula, complementary nullities and Laurent limits
are paper arguments.
-/

namespace Jones.IndependentLabels
open Lean.Grind

section
variable {R : Type} [CommRing R]

theorem factors (x y u : R) (h : x*y = 1) :
    let a := x+y-2
    x*a = (1-x)^2 ∧
    (a-u)*(a-u^2-4*u) = a^2-5*a*u+(4-a)*u^2+u^3 ∧
    x*(4-a) = 6*x-x^2-1 := by
  dsimp only
  grind

theorem jones (t s : R) (h : t*s = 1) :
    let u := t+s-2
    (1-t^2)^2 = t^2*u*(2+t+s) ∧ t^2+s^2-2 = u^2+4*u := by
  dsimp only
  grind

end

/-- The two-color subgraph formula, with the factor D cleared. -/
theorem twoRows {R : Type} [CommRing R] (D z : R) :
    let w := 1-D
    D * (w^2+z-1) + (w^2-1)*(z-1) = D * (w*(1+w-z)) := by
  dsimp only
  grind

/-- Polynomial coefficients of the complete bipartite graphs with
two rows and two or three columns. -/
theorem commonNeighbors {R : Type} [CommRing R] (D : R) :
    let w := 1-D
    w*(1+w-w^2) = 1-2*D^2+D^3 ∧
    w*(1+w-w^3) = 1+D-5*D^2+4*D^3-D^4 := by
  dsimp only
  grind

/-- When a sign has no internal edges, equality in the next
coefficient forces every other vertex to be isolated from it. -/
theorem independentSide (p g c : Int) (next : -p-c = -2*g) :
    c = 2*g-p := by
  omega

theorem adjacentPair (k g : Int) (order : 2*k = g-1)
    (sign : g % 2 = 0) : False := by
  omega

/-- A set of k toggles costs at least 2k orders and raises the
degree by at most k. -/
theorem toggleBound (d k cost degree : Int) (h : 2*k ≤ cost)
    (e : degree ≤ d+k) : k-d ≤ cost-degree := by
  omega

/-- Four common-neighbor rows are not needed. Two are enough
to force either the full degree or the six-vertex case. -/
theorem cyclicSide (c f e r : Nat) (hc : 2 ≤ c) (size : e+f+c ≤ 4)
    (rank : (f = 0 ∧ r = 1) ∨ (0 < f ∧ r = 2))
    (loss : e+c+1 < e+f+c+2-r) :
    c = 2 ∧ f = 2 ∧ e = 0 ∧ r = 2 := by
  omega

/-- If a unique short row met all three leaves, the next
coefficient could not be low enough. -/
theorem fullRow (g pairs adds center : Int) (hp : pairs ≤ 2*g-5)
    (ha : 0 ≤ adds) (hc : center ≤ 1) :
    -2*g < 1-4-center+adds-pairs := by
  omega

/-- The star comparison at order -1. -/
theorem smallStar (center extra : Int) (upper : center ≤ 1) (nonneg : 0 ≤ extra)
    (coeff : 1-center+extra ≤ 0) : center = 1 ∧ extra = 0 := by
  omega

/-- Pair the removal of the center with keeping it, first for
the star alone and then after the addition of an isolated vertex.
The right sides have constant terms two and zero. -/
theorem starCancellation {R : Type} [CommRing R] (z w : R)
    (h : z*w = 1-z+z^2) :
    let a := 1-z+z^2
    w-z^2*w^3 = a*(1-z)*(1+a) ∧
    -(z^2*w^2)+z^4*w^4 = -(z*a^2*(1-z)*(1+a)) := by
  dsimp only
  grind

/-- Center diagonal c, one distinguished short leaf b, inner
diagonal i and tip t. The two other short leaves have diagonal 2. -/
def longStar (c b i t : Int) : Int :=
  4 * (b*(c-1)-1)*(i*t-1) - 4*b*t

theorem raisedDiagonal :
    longStar 2 4 2 2 = 4 ∧ longStar 2 2 4 2 = 12 ∧
    longStar 4 2 2 2 = 44 := by
  decide +kernel

/-! Combining the local tests in notes/jones-independent-six.md. -/

/-- Every contributing pair in the first test includes a row
meeting all but one column. -/
theorem forcedRow (rows pairs : Nat) (support : rows = 0 → pairs = 0)
    (value : rows + pairs = 1) : rows = 1 ∧ pairs = 0 := by
  omega

/-- The four terms toggling the center and forced row in the
five-leaf star. Multiply by z to clear the surviving pole. -/
theorem fiveLeaves {R : Type} [CommRing R] (z w : R)
    (h : z*w = 1-z+z^2) :
    z * (w - z^2*w^5 - z^2*(w+w^2-w^5) + z^4*w^2) =
      1-2*z+2*z^2-z^3-z^4+2*z^5-2*z^6+z^7 := by
  grind

/-- Two isolated additions cannot absorb the positive constant. -/
theorem groupedConstant (b rows cols rest : Int) (width : 4 ≤ b)
    (hr : rows ≤ 1) (hc : cols ≤ 1) (h : 0 ≤ rest) :
    0 < -2+(b+1)-rows-cols+rest := by
  omega

/-- A five-label side has total length at least ten. The strict
order bounds on both sides therefore exclude genus at most five,
and in genus six force an equal split. -/
theorem sizes (p q g m n : Nat) (labels : p+q = 2*g)
    (hp : 5 ≤ p) (hq : 5 ≤ q) (mp : 2*p ≤ m) (nq : 2*q ≤ n)
    (left : p = 5 → m < g) (right : q = 5 → n < g)
    (small : g ≤ 10) :
    6 ≤ p ∧ 6 ≤ q ∧ (g = 6 → p = 6 ∧ q = 6) := by
  omega

/-! Finite bounds in notes/jones-independent-lattices.md. -/

private def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k

private def choose (n k : Nat) : Nat :=
  factorial n / (factorial k * factorial (n-k))

/-- In the range tested, j never exceeds either color size. The
exception for 7 and 2 uses the separate binary column argument. -/
def nullBound (m : Nat) : Nat :=
  let candidates := (List.range (m/2+1)).filter fun j =>
    decide (4^j ≤ choose (m/2) j * choose ((m+1)/2) j) &&
      !(m == 7 && j == 2)
  candidates.foldl Nat.max 0

theorem nullTable :
    ([4,5,6,7,8,9,10,11,12,13] : List Nat).map nullBound =
      [1,1,1,1,2,2,3,3,3,4] ∧
    ([12,13,14,15,16,17,18,19,20,21] : List Nat).map nullBound =
      [3,4,4,5,5,5,6,6,6,7] := by
  decide +kernel

theorem lastCounts :
    (64 : Nat)^14 > 5^36 ∧ 3*5 < 4^2 ∧ 5*(4^4/5) < 4^4 := by
  decide +kernel

/-- Once the two smallest sums are excluded, the rank congruences
give the genus bound. -/
theorem latticeRank (p q g r : Nat) (size : p+q = 2*g)
    (left : r ≤ p) (right : r ≤ q)
    (u : (p-r)%8 = 0) (v : (q-r)%8 = 0)
    (nonzero : p+q ≠ 2*r) (eight : p+q ≠ 2*r+8) :
    r+8 ≤ g := by
  omega

/-! Integral Gram matrices in notes/jones-independent-squares.md. -/

/-- In the dual spaces of a perfect pairing, mutually orthogonal
row spans have total dimension at most k. -/
theorem minBorder (k a b : Nat) (orth : (k-a)+(k-b) ≤ k) :
    k ≤ a+b := by
  omega

/-- Count odd bordered determinants and use the two independent
binary kernel directions of each tight component. -/
theorem degreeBound (p q g a b k D : Int)
    (labels : p+q = 2*g) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sizeA : 4*a ≤ p) (sizeB : 4*b ≤ q)
    (kernelA : 2*a ≤ q) (kernelB : 2*b ≤ p)
    (hk : k ≤ a+b) (odd : D % 2 = 1)
    (count : (p-k+1)*(q-k+1) ≤ D) :
    (p-(a+b)+1)*(q-(a+b)+1) ≤ D ∧ 2*g+1 ≤ D := by
  have h₁ := Int.mul_le_mul_of_nonneg_right
    (show p-(a+b)+1 ≤ p-k+1 by omega) (show 0 ≤ q-k+1 by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left
    (show q-(a+b)+1 ≤ q-k+1 by omega) (show 0 ≤ p-(a+b)+1 by omega)
  have lower : (p-(a+b)+1)*(q-(a+b)+1) ≤ D := by omega
  refine ⟨lower, ?_⟩
  by_cases zero : a+b = 0
  · rw [zero, Int.sub_zero, Int.sub_zero] at lower
    have expand : (p+1)*(q+1) = p*q+p+q+1 := by grind
    have := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ q by omega)
    omega
  · have expand : (p-(a+b)+1)*(q-(a+b)+1) =
        2*(p+q-2*(a+b))+(p-(a+b)-1)*(q-(a+b)-1) := by grind
    have := Int.mul_nonneg (show 0 ≤ p-(a+b)-1 by omega)
      (show 0 ≤ q-(a+b)-1 by omega)
    omega

/-- Leading principal determinants for the path realizing equality. -/
theorem pathDeterminant (d : Nat → Int) (zero : d 0 = 1) (one : d 1 = 2)
    (recurrence : ∀ j, d (j+2) = 2*d (j+1) - d j) (n : Nat) :
    d n = (n : Int)+1 := by
  suffices d n = (n : Int)+1 ∧ d (n+1) = (n : Int)+2 from this.1
  induction n with
  | zero => exact ⟨zero, one⟩
  | succ n ih =>
    have := recurrence n
    change d (n+1) = ((n+1 : Nat) : Int)+1 ∧ d (n+2) = ((n+1 : Nat) : Int)+2
    omega

theorem exponents (g r n k : Int)
    (rank : n = 2*r+k) :
    (2*g-n)+k-2*g = -2*r := by
  omega

/-- After multiplying the evaluation at one by a positive common
denominator, the sum on each same-sign edge is at most that
denominator. Every cross-edge term costs at least one. -/
theorem graphTest (p n ep en w h c : Int)
    (six : p+n = 6) (pos : ep-p = -1) (neg : en-n = -1)
    (bound : h ≤ (ep+en)*w-c) (value : h = 4*w) (hc : 0 ≤ c) :
    ep+en = 4 ∧ c = 0 := by
  have he : ep+en = 4 := by omega
  rw [he] at bound
  omega

end Jones.IndependentLabels
