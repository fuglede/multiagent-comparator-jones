import Proofs.BarNatanLocalAlgebra

/-! The integer local identity relating the basepoint connecting
coefficient to the first Bar–Natan correction. The marked label is X,
and the lift of the quotient uses the marked label 1. -/

namespace Jones.Khovanov.BasepointSaddle

open FourTailFaces BarNatanLocalAlgebra

private def asInt (b : Bool) : Int := if b then 1 else 0

/-- Replace X by 1 on an unmarked circle. -/
def raiseLabel (source target : Bool) : Int := asInt (source && !target)

def ordinaryMerge (left right target : Bool) : Int :=
  asInt (saddleRule false left right target target)

def ordinarySplit (source left right : Bool) : Int :=
  asInt (saddleRule true source source left right)

def integralMergeCorrection (left right target : Bool) : Int :=
  asInt (mergeCorrection left right target)

def integralSplitCorrection (source left right : Bool) : Int :=
  -asInt (splitCorrection source left right)

/-- The marked lift is carried through an unmarked merge. Its connecting
coefficient is zero, so twice the correction cancels the commutator. -/
theorem unmarked_merge (left right target : Bool) :
    2 * integralMergeCorrection left right target +
      ordinaryMerge left right true * raiseLabel true target -
      raiseLabel left false * ordinaryMerge false right target -
      raiseLabel right false * ordinaryMerge left false target = 0 := by
  cases left <;> cases right <;> cases target <;> decide

/-- In the unmarked split the signed correction is the negative
coefficient of the term with two labels 1. -/
theorem unmarked_split (source left right : Bool) :
    2 * integralSplitCorrection source left right +
      ordinarySplit source true right * raiseLabel true left +
      ordinarySplit source left true * raiseLabel true right -
      raiseLabel source false * ordinarySplit false left right = 0 := by
  cases source <;> cases left <;> cases right <;> decide

/-- At a marked merge the input lift has label 1 at the marked circle.
The nonzero connecting coefficients are the terms with output label X. -/
theorem marked_merge (free : Bool) :
    (2 * integralMergeCorrection true free true -
      raiseLabel free false * ordinaryMerge true false true = ordinaryMerge false free true) ∧
    (2 * integralMergeCorrection free true true -
      raiseLabel free false * ordinaryMerge false true true = ordinaryMerge free false true) := by
  cases free <;> decide

/-- At a marked split the correction is zero. Lowering the free output
from X to 1 gives the connecting coefficient for either marked output. -/
theorem marked_split (free : Bool) :
    (2 * integralSplitCorrection true true free +
      ordinarySplit true true true * raiseLabel true free = ordinarySplit false true free) ∧
    (2 * integralSplitCorrection true free true +
      ordinarySplit true true true * raiseLabel true free = ordinarySplit false free true) := by
  cases free <;> decide

/-- Modulo two the signed integer corrections give the local Boolean rules. -/
theorem corrections_mod_two (a b c : Bool) :
    ((integralMergeCorrection a b c % 2 == 1) = mergeCorrection a b c) ∧
    ((integralSplitCorrection a b c % 2 == 1) = splitCorrection a b c) := by
  cases a <;> cases b <;> cases c <;> decide

end Jones.Khovanov.BasepointSaddle
