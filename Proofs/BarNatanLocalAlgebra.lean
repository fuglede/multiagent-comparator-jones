import Proofs.FourTailFaces
import Proofs.KhovanovChainBasis

/-!
# Local Bar–Natan coefficients over F₂

The idempotent labels are X and 1+X. In this basis multiplication and
comultiplication have only monochromatic nonzero terms. In the 1,X
basis, the added terms raise the normalized quantum degree by two.
-/

namespace Jones.Khovanov.BarNatanLocalAlgebra

open ChainBasis FourTailFaces

/-- Coefficient of a target label in the change of basis. The same
matrix changes from 1,X to the idempotents and back. -/
def changeBasis (source target : Bool) : Bool := !source || target

theorem changeBasis_squared (source target : Bool) :
    ((changeBasis source false && changeBasis false target) ^^
      (changeBasis source true && changeBasis true target)) = (source == target) := by
  cases source <;> cases target <;> rfl

/-- Multiplication is diagonal in the idempotent basis. -/
def merge (left right target : Bool) : Bool :=
  (changeBasis left false && changeBasis right false && changeBasis false target) ^^
    (changeBasis left true && changeBasis right true && changeBasis true target)

/-- Comultiplication sends each idempotent to its tensor square. -/
def split (source left right : Bool) : Bool :=
  (changeBasis source false && changeBasis false left && changeBasis false right) ^^
    (changeBasis source true && changeBasis true left && changeBasis true right)

def mergeCorrection (left right target : Bool) : Bool := left && right && target

def splitCorrection (source left right : Bool) : Bool := !source && !left && !right

theorem merge_expansion (left right target : Bool) :
    merge left right target =
      (saddleRule false left right target target ^^ mergeCorrection left right target) := by
  cases left <;> cases right <;> cases target <;> rfl

theorem split_expansion (source left right : Bool) :
    split source left right =
      (saddleRule true source source left right ^^ splitCorrection source left right) := by
  cases source <;> cases left <;> cases right <;> rfl

/-- The extra merge term raises the sum of label weights by one, so
the cube height shift makes its quantum degree change two. -/
theorem mergeCorrection_degree {left right target : Bool}
    (h : mergeCorrection left right target = true) :
    labelWeight target + 1 = labelWeight left + labelWeight right + 2 := by
  cases left <;> cases right <;> cases target <;> simp_all [mergeCorrection, labelWeight]

/-- The same degree shift holds for the extra split term. -/
theorem splitCorrection_degree {source left right : Bool}
    (h : splitCorrection source left right = true) :
    labelWeight left + labelWeight right + 1 = labelWeight source + 2 := by
  cases source <;> cases left <;> cases right <;> simp_all [splitCorrection, labelWeight]

theorem merge_preserves_mark {left right target : Bool} (h : merge left right target = true)
    (marked : left = true ∨ right = true) : target = true := by
  cases left <;> cases right <;> cases target <;> simp_all [merge, changeBasis]

theorem split_preserves_mark {left right : Bool} (h : split true left right = true) :
    left = true ∧ right = true := by
  cases left <;> cases right <;> simp_all [split, changeBasis]

end Jones.Khovanov.BarNatanLocalAlgebra
