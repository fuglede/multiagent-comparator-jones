import Init.Grind

/-!
# The square on each edge

See notes/jones-square-detours.md. Here we verify the leaf cancellation,
the action of the Fourier transfer on its two-dimensional summand,
the trace rule for the resulting products and two scalar identities.
-/

namespace Jones.SquareDetours
open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast

variable {K : Type} [CommRing K]

theorem leaf (y w : K) (inverse : y*w = 1) :
    y*(1-w) + (1-y)*w + (1-y)*(1-w) = 0 := by grind

/-- Coordinates in the order (zero-color basis vector, all-ones vector).
Here q = 1/D and w = 1/y. -/
def smooth (w q : K) (x : K × K) : K × K :=
  (w*x.1, x.2+(1-w)*q*x.1)

def diagonal (y q : K) (x : K × K) : K × K :=
  ((y+(1-y)*q)*x.1+y*x.2, (1-y)*q*x.2)

def transfer (D q y w : K) (x : K × K) : K × K :=
  smooth w q (diagonal y q (smooth w q (D*x.2, x.1)))

def alpha (q y w : K) : K := (1-y)*q*w^2

theorem fixed (D q y w : K) (inv : y*w = 1) :
    transfer D q y w (1, 0) = (1, 0) := by
  apply Prod.ext <;> simp only [transfer, smooth, diagonal] <;> grind

theorem second (D q y w : K) (inv : y*w = 1) (loop : D*q = 1) :
    (transfer D q y w (0, 1)).2 = -(1+(D-1)*y)*alpha q y w := by
  simp only [transfer, smooth, diagonal, alpha]
  grind

/-- Record the first and second diagonal entries of a product, with
each upper triangular factor encoded by its upper-right and lower-right. -/
def act : List (K × K) → K × K → K × K
  | [], x => x
  | (a,b) :: l, x =>
    let z := act l x
    (z.1+a*z.2, b*z.2)

def lower : List (K × K) → K
  | [] => 1
  | p :: l => p.2 * lower l

theorem diagonalProduct (l : List (K × K)) :
    act l (1, 0) = (1, 0) ∧ (act l (0, 1)).2 = lower l := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp [act, lower, ih.1, ih.2, Semiring.mul_zero, Semiring.add_zero]

theorem trace (l : List (K × K)) :
    (act l (1, 0)).1 + (act l (0, 1)).2 = 1 + lower l := by
  rw [(diagonalProduct l).1, (diagonalProduct l).2]

theorem leading (p b : Int) :
    p*(b*b+2*b) = b*((b+2)*p) := by grind

theorem determinant (p e : Int) (sign : e*e = 1) :
    1+p*(p-2*e) = (1-e*p)^2 := by grind

end Jones.SquareDetours
