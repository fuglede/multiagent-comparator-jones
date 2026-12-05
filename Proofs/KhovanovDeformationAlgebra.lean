import Proofs.BraidFaceLabels
import Proofs.BraidSaddleConnectivity

/-!
# The local Frobenius deformation over F₂

The deformation replaces X² = 0 by X² = X and adds 1 ⊗ 1 to
the comultiplication of 1. In the basis X, 1 + X, two unlike
colors multiply to zero, and comultiplication copies a color.
-/

namespace Jones.Khovanov.DeformationAlgebra

abbrev Label := Bool × Bool
abbrev Tensor := Bool → Bool → Bool

def zero : Label := (false,false)

def monomial (x : Bool) : Label := if x then (false,true) else (true,false)

def idempotent (x : Bool) : Label := if x then (false,true) else (true,true)

def multiply (u v : Label) : Label :=
  (u.1 && v.1, ((u.1 && v.2) ^^ (u.2 && v.1)) ^^ (u.2 && v.2))

def split (u : Label) : Tensor
  | false, false => u.1
  | false, true => u.1
  | true, false => u.1
  | true, true => u.2

def coefficient (u : Label) (x : Bool) : Bool := if x then u.2 else u.1

def tensor (u v : Label) : Tensor := fun x y => coefficient u x && coefficient v y

theorem multiply_idempotents (x y : Bool) :
    multiply (idempotent x) (idempotent y) =
      if x = y then idempotent x else zero := by
  cases x <;> cases y <;> decide

theorem split_idempotent (x : Bool) :
    split (idempotent x) = tensor (idempotent x) (idempotent x) := by
  funext a b
  cases x <;> cases a <;> cases b <;> decide

/-- Convert the coefficients of X and 1 + X into the coefficients of 1 and X. -/
def fromIdempotents (u : Label) : Label := (u.2, u.1 ^^ u.2)

def toIdempotents (u : Label) : Label := (u.1 ^^ u.2, u.1)

theorem from_to (u : Label) : fromIdempotents (toIdempotents u) = u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem to_from (u : Label) : toIdempotents (fromIdempotents u) = u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem multiplication_marked (u : Label) :
    (multiply (monomial true) u).1 = false ∧ (multiply u (monomial true)).1 = false := by
  simp [monomial,multiply]

theorem split_marked : split (monomial true) = tensor (monomial true) (monomial true) :=
  split_idempotent true

def ordinaryMultiply (u v : Label) : Label :=
  (u.1 && v.1, (u.1 && v.2) ^^ (u.2 && v.1))

def ordinarySplit (u : Label) : Tensor
  | false, false => false
  | false, true => u.1
  | true, false => u.1
  | true, true => u.2

private def weight (x : Bool) : Int := if x then -1 else 1

/-- The extra merge term raises quantum degree by two after the
uphill shift. The ordinary terms preserve quantum degree. -/
theorem merge_filtration (x y z : Bool)
    (nonzero : coefficient (multiply (monomial x) (monomial y)) z = true) :
    weight z + 1 = weight x + weight y ∨
      weight z + 1 = weight x + weight y + 2 := by
  cases x <;> cases y <;> cases z <;> simp_all [monomial, multiply, coefficient, weight]

/-- The extra split term raises quantum degree by two after the
uphill shift. The ordinary terms preserve quantum degree. -/
theorem split_filtration (x y z : Bool)
    (nonzero : split (monomial x) y z = true) :
    weight y + weight z + 1 = weight x ∨ weight y + weight z + 1 = weight x + 2 := by
  cases x <;> cases y <;> cases z <;> simp_all [monomial, split, weight]

theorem merge_original_iff (x y z : Bool) :
    coefficient (ordinaryMultiply (monomial x) (monomial y)) z = true ↔
      coefficient (multiply (monomial x) (monomial y)) z = true ∧
        weight z + 1 = weight x + weight y := by
  cases x <;> cases y <;> cases z <;> decide

theorem split_original_iff (x y z : Bool) :
    ordinarySplit (monomial x) y z = true ↔
      split (monomial x) y z = true ∧ weight y + weight z + 1 = weight x := by
  cases x <;> cases y <;> cases z <;> decide

open SmoothingOrientation ComponentGraph CutPermutation ResolutionLabelDegree
open BraidSaddleConnectivity BraidFaceQuotient

/-- The idempotent Frobenius rule on the affected components and the
identity on the remaining components. The same constant-color test
applies to a merge and a split. -/
def DiagonalAllowed (edges : List Edge) (a b : Vertex) (input output : Vertex → Bool) : Prop :=
  (∀ v, outsideSaddle edges a b v → input v = output v) ∧
      input a = input b ∧ input a = output a ∧ input a = output b

/-- In idempotent coordinates, the nonzero term of a saddle keeps the
entire vertex coloring fixed. -/
theorem diagonal_allowed_iff (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) {input output : Vertex → Bool}
    (hin : Coloring (graph rows) input) (hout : Coloring (graph (rows.set r (i,!p))) output) :
    DiagonalAllowed (graph rows) (source r i.val) (source r (i.val + 1)) input output ↔
      input = output := by
  let bridge := switchBridge rows spec
  change DiagonalAllowed (graph rows) bridge.a bridge.b input output ↔ input = output
  have relation := switch_connectivity rows spec
  have bothPaths {x y : Vertex} (h : Connected bridge.edges x y) :
      Connected (graph rows) x y ∧ Connected (graph (rows.set r (i,!p))) x y := by
    rcases relation with ⟨source,target⟩ | ⟨source,target⟩
    · exact ⟨(source x y).mpr h, (target x y).mpr (bridge.lift h)⟩
    · exact ⟨(source x y).mpr (bridge.lift h), (target x y).mpr h⟩
  have outside {v : Vertex} (off : ¬bridge.Affected v) :
      outsideSaddle (graph rows) bridge.a bridge.b v := by
    rcases relation with ⟨source,_⟩ | ⟨source,_⟩
    · exact ⟨fun h => off (.inl ((source _ _).mp h)),fun h => off (.inr ((source _ _).mp h))⟩
    · exact ⟨fun h => off ((bridge.affected_join ((source _ _).mp h)).mp (.inl (.refl _))),
        fun h => off ((bridge.affected_join ((source _ _).mp h)).mp (.inr (.refl _)))⟩
  constructor
  · rintro ⟨keep, same, aSame, bSame⟩
    funext v
    classical
    by_cases inside : bridge.Affected v
    · rcases inside with h | h
      · exact (hin (bothPaths h).1).symm.trans (aSame.trans (hout (bothPaths h).2))
      · exact (hin (bothPaths h).1).symm.trans (same.symm.trans (bSame.trans (hout (bothPaths h).2)))
    · exact keep v (outside inside)
  · rintro rfl
    have same : input bridge.a = input bridge.b := by
      rcases relation with ⟨_,target⟩ | ⟨source,_⟩
      · exact hout ((target _ _).mpr bridge.connected_join)
      · exact hin ((source _ _).mpr bridge.connected_join)
    exact ⟨fun _ _ => rfl,same,rfl,same⟩

end Jones.Khovanov.DeformationAlgebra
