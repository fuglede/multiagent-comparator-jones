import Proofs.FourStrandKernelLaurentTrace

/-! Exact trace coefficients for the second-fifth positions with zero prefix through run five. -/

namespace Jones.TL₄.FoldKernelTransfer.SecondFifthZeroPrefix

open SparseLaurent AffineLaurent

inductive Region where
  | positiveTerminalPositiveFourth | positiveTerminalNegativeFourth
  | negativeTerminalPositiveFourth | negativeTerminalNegativeFourth
  deriving DecidableEq

private def regions : List Region :=
  [.positiveTerminalPositiveFourth,.positiveTerminalNegativeFourth,
    .negativeTerminalPositiveFourth,.negativeTerminalNegativeFourth]

def shift (s z : Int) : Int := if s=1 then z else z-1

/-- The two affine exponents give the normalized fourth run and fourth-plus-sixth sum. -/
def regionExponents (s z : Int) : Region → Exponent × Exponent
  | .positiveTerminalPositiveFourth => (⟨1,1,5-shift s z⟩,⟨1,0,2-shift s z⟩)
  | .positiveTerminalNegativeFourth => (⟨0,-1,-3⟩,⟨1,0,2-shift s z⟩)
  | .negativeTerminalPositiveFourth => (⟨0,1,3⟩,⟨-1,0,-4-shift s z⟩)
  | .negativeTerminalNegativeFourth => (⟨-1,-1,-7-shift s z⟩,⟨-1,0,-4-shift s z⟩)

def firstExponent (s e : Int) : Exponent := (⟨1,0,0⟩ : Exponent).scale (2*s*e)

def remainingExponents (s z e : Int) : List Exponent :=
  let d : Exponent := ⟨1,0,0⟩
  let t : Exponent := ⟨0,1,0⟩
  let c := d.scale (-e)+Exponent.fixed (-e)
  let f := t+d.scale (-1)
  let g := t+Exponent.fixed (1+shift s z)
  [Exponent.fixed (2*s),c.scale (2*s),d.scale (2*s),Exponent.fixed (2*s*e),
    f.scale (2*s),g.scale (2*s)]

private def traceTerms (s z e : Int) : Terms :=
  affineKernelTrace false (firstExponent s e) (remainingExponents s z e)

def regionTrace (s z e : Int) (r : Region) : Terms :=
  let (d,t) := regionExponents s z r
  rebase d t (traceTerms s z e)

def leading (s z e : Int) : Region → Exponent
  | .positiveTerminalPositiveFourth =>
    if e=1 then ⟨6,6,51-6*shift s z+2*z⟩ else ⟨8,6,55-8*shift s z+2*z⟩
  | .positiveTerminalNegativeFourth =>
    ⟨4,6,(if e=1 then 44 else 45)-4*shift s z+2*z⟩
  | .negativeTerminalPositiveFourth =>
    ⟨4,6,(if e=1 then 54 else 53)+4*shift s z-2*z⟩
  | .negativeTerminalNegativeFourth =>
    if e=1 then ⟨8,6,65+8*shift s z-2*z⟩ else ⟨6,6,59+6*shift s z-2*z⟩

private def check (s z e : Int) : Bool :=
  let p := traceTerms s z e
  regions.all fun r =>
    let (d,t) := regionExponents s z r
    let q := rebase d t p
    strictlyBelow q (leading s z e r) && (coefficientAt q (leading s z e r) == -1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem checked (s z e : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (short : e=1 ∨ e= -1) : check s z e = true := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;>
    rcases short with rfl | rfl <;> decide +kernel

/-- The selected coefficient survives at each nonnegative specialization. -/
theorem leading_eq (s z e : Int) (r : Region) (x y : Int) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) (short : e=1 ∨ e= -1) :
    laurentCoefficient (specialize x y (regionTrace s z e r)) ((leading s z e r).degree x y) = -1 := by
  have mem : r ∈ regions := by cases r <;> simp [regions]
  have hit := List.all_eq_true.mp (checked s z e sign diff short) r mem
  have cert : (strictlyBelow (regionTrace s z e r) (leading s z e r) &&
    (coefficientAt (regionTrace s z e r) (leading s z e r) == -1)) = true := hit
  rw [specialize_leading_coefficient x y _ _ nx ny (Bool.and_eq_true_iff.mp cert).1]
  exact eq_of_beq (Bool.and_eq_true_iff.mp cert).2

theorem specialize_regionTrace (s z e : Int) (r : Region) (x y D T : Int)
    (dValue : (regionExponents s z r).1.degree x y=D)
    (tValue : (regionExponents s z r).2.degree x y=T) :
    specialize x y (regionTrace s z e r) =
      specialize D T (affineKernelTrace false (firstExponent s e) (remainingExponents s z e)) := by
  simp only [regionTrace,specialize_rebase,traceTerms,dValue,tValue]

end Jones.TL₄.FoldKernelTransfer.SecondFifthZeroPrefix
