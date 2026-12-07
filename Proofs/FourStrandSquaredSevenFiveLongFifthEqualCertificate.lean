import Proofs.FourStrandKernelLaurentTrace

/-! Finite Laurent coefficient certificates for equal first-fifth single squares. -/

namespace Jones.TL₄.FoldKernelTransfer.FirstFifthEqual

open SparseLaurent AffineLaurent

inductive Region where
  | minusOnePositivePositive | minusOnePositiveNegative | minusOneNegativePositive | minusOneNegativeNegative
  | minusTwoPositive | minusTwoNegative
  deriving DecidableEq

def regions (z : Int) : List Region :=
  [.minusOnePositivePositive,.minusOnePositiveNegative,.minusOneNegativePositive,.minusOneNegativeNegative] ++
    (if z=0 then [.minusTwoPositive,.minusTwoNegative] else [])

def sum : Region → Int
  | .minusTwoPositive | .minusTwoNegative => -2
  | _ => -1

def useReciprocal : Region → Bool
  | .minusOneNegativePositive => true
  | _ => false

def shift (s z : Int) : Int := if s=1 then z else z-1

def regionExponents (s z : Int) : Region → Exponent × Exponent
  | .minusOnePositivePositive => (⟨1,0,5⟩,⟨0,1,4-shift s z⟩)
  | .minusOnePositiveNegative => (⟨1,0,5⟩,⟨-1,-1,-8⟩)
  | .minusOneNegativePositive => (⟨-1,0,-1⟩,⟨1,1,4⟩)
  | .minusOneNegativeNegative => (⟨-1,0,-1⟩,⟨0,-1,-4⟩)
  | .minusTwoPositive => (⟨1,0,5⟩,⟨0,1,3⟩)
  | .minusTwoNegative => (⟨1,0,5⟩,⟨-2,-1,-13⟩)

def firstExponent (s : Int) : Exponent := Exponent.fixed (2*s)

def remainingExponents (s z t : Int) : List Exponent :=
  let x : Exponent := ⟨1,0,0⟩
  let d : Exponent := ⟨0,1,0⟩
  let b := d+x.scale (-t)
  let g := b+x.scale (-1)+Exponent.fixed (t+shift s z)
  [b.scale (2*s),(x+Exponent.fixed (-2)).scale (2*s),d.scale (2*s),Exponent.fixed (2*s),
    (d.scale (-1)+Exponent.fixed t).scale (2*s),g.scale (2*s)]

private def traceTerms (s z t : Int) : Terms := affineKernelTrace false (firstExponent s) (remainingExponents s z t)

def regionTrace (s z : Int) (r : Region) : Terms :=
  let (a,b) := regionExponents s z r
  let p := rebase a b (traceTerms s z (sum r))
  if useReciprocal r then reverseExponents p else p

def leading (s z : Int) : Region → Exponent
  | .minusOnePositivePositive => ⟨4,6,59-6*shift s z⟩
  | .minusOnePositiveNegative => ⟨6,6,65-2*z⟩
  | .minusOneNegativePositive => ⟨6,6,28+2*z⟩
  | .minusOneNegativeNegative => ⟨4,6,53-2*z⟩
  | .minusTwoPositive => ⟨6,6,65⟩
  | .minusTwoNegative => ⟨8,6,77⟩

private def check (s z : Int) : Bool :=
  let minusOne := traceTerms s z (-1)
  let minusTwo := traceTerms s z (-2)
  (regions z).all fun r =>
    let (a,b) := regionExponents s z r
    let p := rebase a b (if sum r = -1 then minusOne else minusTwo)
    let q := if useReciprocal r then reverseExponents p else p
    strictlyBelow q (leading s z r) && (coefficientAt q (leading s z r) == (if useReciprocal r then 1 else -1))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem checked (s z : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) : check s z = true := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> decide +kernel

/-- The selected coefficient on each region survives specialization. -/
theorem leading_eq (s z : Int) (r : Region) (x y : Int) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) (mem : r ∈ regions z) :
    laurentCoefficient (specialize x y (regionTrace s z r)) ((leading s z r).degree x y) =
      (if useReciprocal r then 1 else -1) := by
  have hit := List.all_eq_true.mp (checked s z sign diff) r mem
  have cert : (strictlyBelow (regionTrace s z r) (leading s z r) &&
    (coefficientAt (regionTrace s z r) (leading s z r) == (if useReciprocal r then 1 else -1))) = true := by
    cases r <;> exact hit
  rw [specialize_leading_coefficient x y _ _ nx ny (Bool.and_eq_true_iff.mp cert).1]
  exact eq_of_beq (Bool.and_eq_true_iff.mp cert).2

theorem specialize_regionTrace (s z : Int) (r : Region) (x y X D : Int)
    (xValue : (regionExponents s z r).1.degree x y=X)
    (dValue : (regionExponents s z r).2.degree x y=D) :
    specialize x y (regionTrace s z r) =
      let p := specialize X D (affineKernelTrace false (firstExponent s) (remainingExponents s z (sum r)))
      if useReciprocal r then reciprocal p else p := by
  unfold regionTrace
  by_cases h : useReciprocal r = true
  · simp only [h,ite_true,specialize_reverseExponents,specialize_rebase,traceTerms,xValue,dValue]
  · simp only [h,Bool.false_eq_true,ite_false,specialize_rebase,traceTerms,xValue,dValue]

end Jones.TL₄.FoldKernelTransfer.FirstFifthEqual
