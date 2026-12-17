import ArborescentTopology.SphereCriterion

/-!
# Value and first derivative of the writhe-normalized tangle bracket at one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram.AtOne

open Raw Raw.Moves Raw.Laurent Resolution Flow

def slope (p : Poly) := weight p id

theorem slope_add (p q : Poly) : slope (p ++ q) = slope p + slope q := weight_add ..

theorem slope_times (a n : ℤ) (p : Poly) :
    slope (times a n p) = a * (slope p + n * total p) := by
  induction p with
  | nil => simp [slope,total,weight,times]
  | cons v p ih =>
    obtain ⟨b,k⟩ := v
    unfold slope total at *
    simp only [times,weight,id,ih]
    ring

theorem total_times (a n : ℤ) (p : Poly) :
    total (times a n p) = a * total p := weight_times ..

theorem slope_product (p q : Poly) :
    slope (product p q) = slope p * total q + total p * slope q := by
  induction p with
  | nil => simp [slope,total,weight,product]
  | cons v p ih =>
    obtain ⟨b,k⟩ := v
    rw [product,slope_add,ih,slope_times]
    simp only [slope,total,weight,id]
    ring

abbrev Column := ℤ × ℤ

def combine (x y : Column) : Column :=
  (x.1*y.1,x.1*y.2+x.2*y.1-2*x.2*y.2)

def closeValue (x y : Column) : ℤ := (combine x y).2 - 2*(combine x y).1

def constant (p : Pairing) (w : ℤ) : Column :=
  (parity w * total p.1, parity w * total p.2)

def tangent (p : Pairing) (w : ℤ) : Column :=
  (parity w * (slope p.1 - 3*w*total p.1),parity w * (slope p.2 - 3*w*total p.2))

theorem multiply (a b : ℤ) : parity (a+b) = parity a * parity b := by
  unfold parity
  split_ifs <;> omega

theorem compose_constant (p q : Pairing) (a b : ℤ) :
    constant (Laurent.compose p q) (a+b) = combine (constant p a) (constant q b) := by
  simp only [constant,Laurent.compose,multiply,total_product,total_add,combine,
    Prod.mk.injEq,show total loop = -2 by rfl]
  constructor <;> ring

theorem compose_tangent (p q : Pairing) (a b : ℤ) :
    tangent (Laurent.compose p q) (a+b) = combine (tangent p a) (constant q b) +
      combine (constant p a) (tangent q b) := by
  apply Prod.ext <;>
    simp only [tangent,constant,Laurent.compose,multiply,total_product,total_add,combine,
      Prod.fst_add,Prod.snd_add,slope_add,slope_product,show total loop = -2 by rfl,
      show slope loop = 0 by rfl] <;> ring

theorem close_constant (x y : Expr) (a b : ℤ) :
    total (jones x y (a+b)) = closeValue (constant (bracket x) a) (constant (bracket y) b) := by
  rw [closeValue,← compose_constant,jones,total_times,closed,Laurent.numerator,total_add,
    total_product,show total loop = -2 by rfl]
  simp only [constant,parity]
  ring

theorem close_tangent (x y : Expr) (a b : ℤ) :
    slope (jones x y (a+b)) = closeValue (tangent (bracket x) a) (constant (bracket y) b) +
      closeValue (constant (bracket x) a) (tangent (bracket y) b) := by
  rw [show ∀ x y, closeValue x y = (combine x y).2 - 2*(combine x y).1 from fun _ _ => rfl,
    closeValue,show ∀ x y : Column, x.2-2*x.1 + (y.2-2*y.1) =
      (x+y).2-2*(x+y).1 by intros; simp only [Prod.fst_add,Prod.snd_add]; ring,
    ← compose_tangent,jones,slope_times,closed,Laurent.numerator,slope_add,slope_product,
    total_add,total_product,show total loop = -2 by rfl,show slope loop = 0 by rfl]
  simp only [tangent,parity]
  ring

end Jones.Arborescent.Pillow.Geometry.Diagram.AtOne
