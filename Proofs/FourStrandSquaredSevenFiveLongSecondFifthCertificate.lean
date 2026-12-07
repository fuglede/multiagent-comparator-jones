import Proofs.FourStrandSquaredSevenFiveLongSecondFifthRegions
import Proofs.FourStrandSquaredSevenFiveLongFifthNormalize
import Proofs.FourStrandThirdTraceTransfer
import Proofs.IntegerSignPolynomial
import Proofs.FourStrandKernelLaurentTrace

/-! Derivative and Laurent coefficient certificates on the central regions. -/

namespace Jones.TL₄.FoldKernelTransfer.SecondFifth

open AffineLaurent IntegerSignPolynomial SparseLaurent

def polynomial (a : Exponent) : IntegerSignPolynomial :=
  const a.first*var 0+const a.second*var 1+const a.constant

def valuation (x y : Int) (i : Nat) : Int := if i=0 then x else y

@[simp] theorem eval_polynomial (a : Exponent) (x y : Int) :
    (polynomial a).eval (valuation x y)=a.degree x y := by
  simp [polynomial,valuation,Exponent.degree]

def secondPoly (p e z : Int) (d t : Exponent) : IntegerSignPolynomial :=
  fiveLongFifthCore const false (const p) (polynomial d) (polynomial t) (const e) (const z)

def thirdPoly (s z p e : Int) (d t : Exponent) : IntegerSignPolynomial :=
  ThirdTraceJet.traceThird const (fiveLongFifthRuns const false s z (const p) (polynomial d) (polynomial t) (const e))

def hasSign (f : IntegerSignPolynomial) : Bool :=
  f.positive || (-f).positive

def derivativeCheck (s z p e : Int) (d t : Exponent) : Bool :=
  hasSign (secondPoly p e z d t) || hasSign (thirdPoly s z p e d t)

def atZero (a : Exponent) : Exponent := {a with second := 0}
def atSuccessor (a : Exponent) : Exponent := {a with constant := a.constant+a.second}

def derivatives (s z p e : Int) (d t : Exponent) : Bool :=
  derivativeCheck s z p e d t ||
    (derivativeCheck s z p e (atZero d) (atZero t) &&
      derivativeCheck s z p e (atSuccessor d) (atSuccessor t))

def initialExponent (p e : Int) (d t : Exponent) : Exponent :=
  d.scale e+t.scale (-(p+e))

def firstExponent (s p e : Int) (d t : Exponent) : Exponent :=
  (initialExponent p e d t).scale (2*s)

def remainingExponents (s z p e : Int) (d t : Exponent) : List Exponent :=
  let c := Exponent.fixed p+(initialExponent p e d t).scale (-1)
  let f := t+d.scale (-1)
  let g := t+Exponent.fixed (1-p-e+shift s z)
  [Exponent.fixed (2*s),c.scale (2*s),d.scale (2*s),Exponent.fixed (2*s*e),
    f.scale (2*s),g.scale (2*s)]

def traceTerms (s z p e : Int) (d t : Exponent) : Terms :=
  affineKernelTrace false (firstExponent s p e d t) (remainingExponents s z p e d t)

/-- The selected exponent for the four regions which need a Laurent certificate. -/
def leading (s z : Int) : Exponent :=
  ⟨6,6,if z=0 then 53 else if s=1 then 57 else 51⟩

def leadingCheck (base : Int) (terms : Terms) (high : Exponent) : Bool :=
  0 ≤ high.first && 0 ≤ high.second && base < high.constant &&
    strictlyBelow terms high && (coefficientAt terms high != 0)

def laurentCheck (s z p e : Int) (d t : Exponent) : Bool :=
  leadingCheck 16 (traceTerms s z p e d t) (leading s z)

private def checkRegion (s z p e : Int) (pos : Bool) (axis : Exponent) : Bool :=
  match selectEdge p e axis pos with
  | none => false
  | some edge =>
    let d := withSlack pos edge
    if e=1 && p=1 && !pos && axis.first= -1 then laurentCheck s z p e d axis
    else derivatives s z p e d axis

private def check (s z e : Int) : Bool :=
  (prefixes e).all fun p => [true,false].all fun pos =>
    (regionAxes s z p e pos).all (checkRegion s z p e pos)

section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private theorem check_pos_zero_equal : check 1 0 1 = true := by decide +kernel
private theorem check_pos_one_equal : check 1 1 1 = true := by decide +kernel
private theorem check_neg_zero_equal : check (-1) 0 1 = true := by decide +kernel
private theorem check_neg_one_equal : check (-1) 1 1 = true := by decide +kernel
private theorem check_pos_zero_opposite : check 1 0 (-1) = true := by decide +kernel
private theorem check_pos_one_opposite : check 1 1 (-1) = true := by decide +kernel
private theorem check_neg_zero_opposite : check (-1) 0 (-1) = true := by decide +kernel
private theorem check_neg_one_opposite : check (-1) 1 (-1) = true := by decide +kernel

end

private theorem checked (s z e : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (short : e=1 ∨ e= -1) : check s z e = true := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> rcases short with rfl | rfl
  · exact check_pos_zero_equal
  · exact check_pos_zero_opposite
  · exact check_pos_one_equal
  · exact check_pos_one_opposite
  · exact check_neg_zero_equal
  · exact check_neg_zero_opposite
  · exact check_neg_one_equal
  · exact check_neg_one_opposite

/-- Each admissible region has a derivative or Laurent coefficient certificate. -/
theorem region_checked (s z p e : Int) (pos : Bool) (axis edge : Exponent)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) (short : e=1 ∨ e= -1)
    (pmem : p ∈ prefixes e) (amem : axis ∈ regionAxes s z p e pos)
    (hit : selectEdge p e axis pos=some edge) :
    (derivatives s z p e (withSlack pos edge) axis ||
      laurentCheck s z p e (withSlack pos edge) axis) = true := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (checked s z e sign diff short) p pmem) pos (by cases pos <;> simp)) axis amem
  simp only [checkRegion,hit] at cert
  split at cert
  · exact Bool.or_eq_true_iff.mpr (.inr cert)
  · exact Bool.or_eq_true_iff.mpr (.inl cert)

end Jones.TL₄.FoldKernelTransfer.SecondFifth
