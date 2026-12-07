import Proofs.FourStrandSquaredSevenSecondCore

/-! Area elimination for the two remaining five-longer-run positions. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- The area equation eliminates the other initial exponent when one
of the first two exponents is normalized to one. -/
def fiveLongFifthInitial [Add K] [Sub K] [Mul K] (k : Int → K) (first : Bool)
    (p d t e : K) : K × K :=
  let other := e*d-(p+e)*t
  if first then (k 1,other) else (other,k 1)

/-- The area-reduced second trace derivative. The first-generator prefix
sum before the fifth run is `p`, and the fourth and sixth exponents sum to `t`. -/
def fiveLongFifthCore [Add K] [Sub K] [Mul K] (k : Int → K) (first : Bool)
    (p d t e z : K) : K :=
  let (a,b) := fiveLongFifthInitial k first p d t e
  forwardSevenSecondCore k a b (p-a) d (p+e) (t-d) z

/-- The two remaining position cases have the same second core after negating
all four parameters and complementing the alternating difference. -/
theorem fiveLongFifthCore_swap (p d t e z : Int) (unit : e=1 ∨ e= -1) :
    fiveLongFifthCore id true p d t e z = fiveLongFifthCore id false (-p) (-d) (-t) (-e) (1-z) := by
  rcases unit with rfl | rfl <;>
    simp only [fiveLongFifthCore,fiveLongFifthInitial,ite_true,ite_false,
      forwardSevenSecondCore,id_eq,Bool.false_eq_true] <;> grind only

/-- Factorization when the two longer second-generator runs have opposite exponents. -/
theorem fiveLongFifthCore_first_positive_balanced (p d z : Int) :
    fiveLongFifthCore id true p d 0 1 z = 6*d*(p+d)*(2*p+3-2*z) := by
  simp only [fiveLongFifthCore,fiveLongFifthInitial,ite_true,forwardSevenSecondCore,id_eq]
  grind only

theorem fiveLongFifthCore_first_negative_balanced (p d z : Int) :
    fiveLongFifthCore id true p d 0 (-1) z = 6*d*(1-p)*(2*p+1-2*z+2*d) := by
  simp only [fiveLongFifthCore,fiveLongFifthInitial,ite_true,forwardSevenSecondCore,id_eq]
  grind only

/-- The quadratic in the fourth exponent in the opposite-single-square case. -/
def fiveLongFifthOppositeQuadratic [Add K] [Sub K] [Mul K] (k : Int → K) (p d t z : K) : K :=
  k 4*(p-k 2)*(p-k 3)*t*t + ((p-k 2)*(k 15-k 6*z+k 4*(p-k 3))+k 12*d*(p-k 3))*t +
    k 6*d*(k 2*p+k 1-k 2*z+k 2*d)

/-- Opposite single squares give two linear factors and a quadratic in the fourth exponent. -/
theorem fiveLongFifthCore_first_negative (p d t z : Int) :
    fiveLongFifthCore id true p d t (-1) z = (p-1)*(t-1)*fiveLongFifthOppositeQuadratic id p d t z := by
  simp only [fiveLongFifthCore,fiveLongFifthInitial,ite_true,forwardSevenSecondCore,
    fiveLongFifthOppositeQuadratic,id_eq]
  grind only

end Jones.TL₄.FoldKernelTransfer
