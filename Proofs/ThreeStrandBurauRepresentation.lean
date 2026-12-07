import Proofs.ArtinWord

/-!
# Reduced Burau matrices at an invertible parameter

The generator and inverse matrices act on a two-dimensional module.
Checking the Artin moves gives multiplicative evaluation on braid classes.
-/

namespace Jones.BurauNormalForm

open Lean.Grind
open ArtinWord (ofWord Cyclic)

/-- A two-by-two matrix in row order. -/
@[ext]
structure Matrix (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving DecidableEq

namespace Matrix

variable {α : Type} [CommRing α]

/-- A scalar times the identity. -/
def scalar (x : α) : Matrix α := ⟨x, 0, 0, x⟩
def product (x y : Matrix α) : Matrix α :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def negative (x : Matrix α) : Matrix α := ⟨-x.a, -x.b, -x.c, -x.d⟩
def trace (x : Matrix α) : α := x.a + x.d

instance : One (Matrix α) := ⟨scalar 1⟩
instance : Mul (Matrix α) := ⟨product⟩
instance : Neg (Matrix α) := ⟨negative⟩

theorem mul_eq (x y : Matrix α) : x * y = product x y := rfl
theorem neg_eq (x : Matrix α) : -x = negative x := rfl
theorem one_eq : (1 : Matrix α) = scalar 1 := rfl

theorem mul_assoc (x y z : Matrix α) : (x * y) * z = x * (y * z) := by
  ext <;> simp only [mul_eq, product] <;> grind

@[simp] theorem one_mul (x : Matrix α) : 1 * x = x := by
  ext <;> simp only [mul_eq, product, one_eq, scalar] <;> grind

@[simp] theorem mul_one (x : Matrix α) : x * 1 = x := by
  ext <;> simp only [mul_eq, product, one_eq, scalar] <;> grind

@[simp] theorem neg_mul (x y : Matrix α) : -x * y = -(x * y) := by
  ext <;> simp only [mul_eq, neg_eq, product, negative] <;> grind

@[simp] theorem mul_neg (x y : Matrix α) : x * -y = -(x * y) := by
  ext <;> simp only [mul_eq, neg_eq, product, negative] <;> grind

@[simp] theorem neg_neg (x : Matrix α) : - -x = x := by
  ext <;> simp only [neg_eq, negative] <;> grind

@[simp] theorem trace_neg (x : Matrix α) : trace (-x) = -trace x := by
  simp only [trace, neg_eq, negative]
  grind

theorem trace_comm (x y : Matrix α) : trace (x * y) = trace (y * x) := by
  simp only [trace, mul_eq, product]
  grind

theorem scalar_mul (x y : α) : scalar x * scalar y = scalar (x * y) := by
  ext <;> simp only [mul_eq, product, scalar] <;> grind

theorem trace_scalar_mul (x : α) (y : Matrix α) : trace (scalar x * y) = x * trace y := by
  simp only [trace, mul_eq, product, scalar]
  grind

end Matrix

variable {α : Type} [CommRing α]

def crossingMatrix (t ti : α) (c : Crossing 2) : Matrix α :=
  if c.index.val = 0 then
    match c.sign with
    | .positive => ⟨-t, 1, 0, 1⟩
    | .negative => ⟨-ti, ti, 0, 1⟩
  else
    match c.sign with
    | .positive => ⟨1, 0, t, -t⟩
    | .negative => ⟨1, 0, 1, -ti⟩

private def wordMatrix (t ti : α) (w : BraidWord 2) : Matrix α :=
  w.foldr (fun c m => crossingMatrix t ti c * m) 1

private theorem wordMatrix_append (t ti : α) (u v : BraidWord 2) :
    wordMatrix t ti (u ++ v) = wordMatrix t ti u * wordMatrix t ti v := by
  induction u with
  | nil => simp [wordMatrix]
  | cons c u ih =>
    change crossingMatrix t ti c * wordMatrix t ti (u ++ v) =
      (crossingMatrix t ti c * wordMatrix t ti u) * wordMatrix t ti v
    rw [ih, Matrix.mul_assoc]

private theorem fin_two (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases z : i.val = 0
  · exact .inl (Fin.ext z)
  · exact .inr (Fin.ext (by omega))

private theorem wordMatrix_step (t ti : α) (inv : t * ti = 1)
    {u v : BraidWord 2} (rel : BraidStep u v) : wordMatrix t ti u = wordMatrix t ti v := by
  induction rel with
  | cancel i s =>
    rcases fin_two i with rfl | rfl <;> cases s <;>
      simp only [wordMatrix, List.foldr_cons, List.foldr_nil, Matrix.mul_one, crossingMatrix,
        Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ite_false, ite_true, Sign.flip] <;>
      ext <;> simp only [Matrix.mul_eq, Matrix.product, Matrix.one_eq, Matrix.scalar] <;> grind
  | commute i j sep =>
    have h := j.isLt
    omega
  | braid i j adjacent =>
    have h := j.isLt
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    subst i
    subst j
    simp only [wordMatrix, List.foldr_cons, List.foldr_nil, Matrix.mul_one, crossingMatrix,
      Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ite_false, ite_true]
    ext <;> simp only [Matrix.mul_eq, Matrix.product] <;> grind
  | context _ _ _ ih => simp only [wordMatrix_append, ih]

private theorem wordMatrix_eq (t ti : α) (inv : t * ti = 1)
    {u v : BraidWord 2} (rel : ArtinEq u v) : wordMatrix t ti u = wordMatrix t ti v := by
  induction rel with
  | ofStep h => exact wordMatrix_step t ti inv h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Reduced Burau evaluation in a commutative ring, with `ti` the inverse
of `t`. -/
def reducedBurau (t ti : α) (inv : t * ti = 1) (w : ArtinWord 2) : Matrix α :=
  Quotient.liftOn w (wordMatrix t ti) (fun _ _ h => wordMatrix_eq t ti inv h)

@[simp] theorem reducedBurau_one (t ti : α) (inv : t * ti = 1) :
    reducedBurau t ti inv 1 = 1 := rfl

theorem reducedBurau_mul (t ti : α) (inv : t * ti = 1) (u v : ArtinWord 2) :
    reducedBurau t ti inv (u * v) = reducedBurau t ti inv u * reducedBurau t ti inv v := by
  induction u, v using Quotient.inductionOn₂ with
  | h u v => exact wordMatrix_append t ti u v

/-- The trace is unchanged by cyclic permutation in the Artin quotient. -/
theorem reducedBurau_trace_cyclic (t ti : α) (inv : t * ti = 1) {u v : ArtinWord 2}
    (move : Cyclic u v) : (reducedBurau t ti inv u).trace = (reducedBurau t ti inv v).trace := by
  induction move with
  | refl => rfl
  | cycle u v => rw [reducedBurau_mul, reducedBurau_mul, Matrix.trace_comm]
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Jones.BurauNormalForm
