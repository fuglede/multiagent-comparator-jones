import Init.Grind

/-!
# Jones transfer matrices on a tree or a single cycle

Local sums and fourth-order calculations from notes/jones-sparse-cycles.md.
Work in any commutative ring with h^5 = 0 for the Taylor calculations.
The finite color model and the topology are paper arguments.
-/

namespace Jones.SparseCycles
open Lean.Grind

variable {R : Type} [CommRing R]

theorem vertex (X Y q C H : R) (inv : X*Y = 1) (loop : q = 2-X-Y)
    (norm : q*C = 1-X^2) (base : H = C+X^2) :
    1+(q-1)*X^2 = q*H ∧ 2*X+(q-2)*X^2 = q*X*C ∧ H+(q-1)*C = 1 := by
  grind

/-- A is X^a and Z is X^(-a). Clear the row normalization X^(-2-a). -/
theorem row (X Y A Z q C H : R) (loop : q = 2-X-Y) (base : H = C+X^2) :
    H*A+C*(Z+q-2) = X^2*A+C*(A+Z-X-Y) := by
  grind

/-- The nonzero-column sum at nonzero color minus the one at zero. -/
theorem lowerRight (H B Y e : R) (norm : H+B = 1) :
    1+e-Y^2*H-B = H*(1-Y^2)+e := by
  grind

/-- A function on colors is u+v[e ≠ 0]. The branch function here
has u=1+h^4*p and v=h^3*s. -/
theorem branches (h p s t z : R) (trunc : h^5 = 0) :
    (1+h^4*p)*(1+h^4*t) = 1+h^4*(p+t) ∧
    (1+h^4*p)*(h^3*z)+(1+h^4*t)*(h^3*s)+(h^3*s)*(h^3*z) = h^3*(s+z) := by
  grind

structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R

def mul (m n : Mat R) : Mat R :=
  ⟨m.a*n.a+m.b*n.c, m.a*n.b+m.b*n.d, m.c*n.a+m.d*n.c, m.c*n.b+m.d*n.d⟩

/-- B=h*b, L=h*l and the row-sum deviation is h^3*d. -/
def site (h b l p d u v z : R) : Mat R :=
  ⟨1+h^4*p, h*b+h^2*u, h^3*d+h^4*v, h*l+h^3*z⟩

/-- Compose (5) with the branch multiplication. The first column also
gives the outgoing branch function for the next vertex toward the root. -/
theorem transfer (h b l p d s : R) (trunc : h^5 = 0) :
    mul ⟨1,h*b,h^3*d,h*l+h^3*d⟩ ⟨1+h^4*p,0,h^3*s,1+h^4*p+h^3*s⟩ =
    site h b l (p+b*s) d (h^2*b*s) (l*s) (d+h*l*s) := by
  unfold mul site
  simp only [Mat.mk.injEq]
  grind

/-- Product of at least two sites. The lower right term h^2*w
tracks the product of the original lower right entries. -/
def chain (h b p d u v w : R) : Mat R :=
  ⟨1+h^4*p, h*b+h^2*u, h^3*d+h^4*v, h^4*b*d+h^2*w⟩

def update (h b l u t z : R) : R := t+(b+h*u)*(l+h^2*z)

theorem start (h b l p d u v z P D U V Z : R) (trunc : h^5 = 0) :
    mul (site h b l p d u v z) (site h b l P D U V Z) =
    chain h b (p+P+b*D) d (update h b l u U Z) (v+l*D) ((l+h^2*z)*(l+h^2*Z)) := by
  unfold mul site chain update
  simp only [Mat.mk.injEq]
  grind

theorem extend (h b l p d u v w P D U V Z : R) (trunc : h^5 = 0) :
    mul (chain h b p d u v w) (site h b l P D U V Z) =
    chain h b (p+P+b*D) d (update h b l u U Z) v (w*(h*l+h^3*Z)) := by
  unfold mul site chain update
  simp only [Mat.mk.injEq]
  grind

/-- The trace adds b*d from the first site. All later sites already
added their corresponding terms in start and extend. -/
theorem close (h b p d u v w : R) :
    (chain h b p d u v w).a + (chain h b p d u v w).d =
    1+h^4*(p+b*d)+h^2*w := by
  unfold chain
  grind

end Jones.SparseCycles
