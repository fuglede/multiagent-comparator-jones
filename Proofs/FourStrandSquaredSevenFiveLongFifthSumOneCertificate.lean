import Proofs.FourStrandKernelLaurentTrace

/-! Finite Laurent coefficient certificates for the first-fifth sum-one row. -/

namespace Jones.TL₄.FoldKernelTransfer

open SparseLaurent AffineLaurent LaurentCornerMatrix Lean.Grind

/-- Convert the normalized alternating difference to the signed terminal offset. -/
def firstFifthSumOneShift (s z : Int) : Int := if s=1 then z else z-1

namespace FirstFifthSumOne

inductive Region where
  | positivePositive | negativePositive | positiveNegative | negativeNegative
  deriving DecidableEq

private def regions : List Region := [.positivePositive,.negativePositive,.positiveNegative,.negativeNegative]

def regionExponents (s z : Int) : Region → Exponent × Exponent
  | .positivePositive => (⟨1,0,3⟩,⟨0,1,4⟩)
  | .negativePositive => (⟨-1,0,-3⟩,⟨2,1,10+firstFifthSumOneShift s z⟩)
  | .positiveNegative => (⟨1,0,3⟩,⟨-2,-1,-8+firstFifthSumOneShift s z⟩)
  | .negativeNegative => (⟨-1,0,-3⟩,⟨0,-1,-3⟩)

def firstExponent (s : Int) : Exponent := Exponent.fixed (2*s)

def remainingExponents (s z : Int) : List Exponent :=
  let c : Exponent := ⟨1,0,0⟩
  let d : Exponent := ⟨0,1,0⟩
  let g := c.scale 2+d+Exponent.fixed (-1-firstFifthSumOneShift s z)
  [(c+d).scale (-2*s),c.scale (2*s),d.scale (2*s),Exponent.fixed (-2*s),
    (d+Exponent.fixed (-1)).scale (-2*s),g.scale (-2*s)]

def regionTrace (s z : Int) (r : Region) : Terms :=
  let (a,b) := regionExponents s z r
  rebase a b (affineKernelTrace false (firstExponent s) (remainingExponents s z))

def leading (s z : Int) : Region → Exponent
  | .positivePositive => ⟨8,6,64-2*z⟩
  | .negativePositive => ⟨8,6,66+6*firstFifthSumOneShift s z-2*z⟩
  | .positiveNegative => ⟨12,6,68-6*firstFifthSumOneShift s z⟩
  | .negativeNegative => ⟨6,6,57+2*z⟩

private def check (s z : Int) : Bool :=
  let p := affineKernelTrace false (firstExponent s) (remainingExponents s z)
  regions.all fun r =>
    let (a,b) := regionExponents s z r
    let q := rebase a b p
    strictlyBelow q (leading s z r) && (coefficientAt q (leading s z r) == -1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem checked (s z : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) : check s z = true := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> decide +kernel

/-- The selected coefficient is minus one throughout each nonnegative region. -/
theorem leading_eq (s z : Int) (r : Region) (x y : Int) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) :
    laurentCoefficient (specialize x y (regionTrace s z r)) ((leading s z r).degree x y) = -1 := by
  have hit := List.all_eq_true.mp (checked s z sign diff) r (by cases r <;> decide : r ∈ regions)
  change (strictlyBelow (regionTrace s z r) (leading s z r) &&
    (coefficientAt (regionTrace s z r) (leading s z r) == -1)) = true at hit
  rw [specialize_leading_coefficient x y _ _ nx ny (Bool.and_eq_true_iff.mp hit).1]
  exact eq_of_beq (Bool.and_eq_true_iff.mp hit).2

end FirstFifthSumOne
end Jones.TL₄.FoldKernelTransfer
