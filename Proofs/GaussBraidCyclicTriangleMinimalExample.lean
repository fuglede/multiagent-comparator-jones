import Proofs.GaussBraidCyclicTriangle
import Proofs.TwoStrandDetection

/-! A cyclic triangle can occur in a minimum-width representative.
The lowest Jones exponent of this six-crossing example rules out all
one- and two-strand representatives. -/

namespace Jones.GaussReidemeister

/-- A three-strand knot braid with a cyclically directed triangle. -/
def cyclicTriangleWidthExample : Braid :=
  (ofSignedWord 2 [1,2,-1,2,2,1]).get (by decide +kernel)

def cyclicTriangleWidthLabels : List Nat := [0,1,2,3,4,5]

private def readExample : Code :=
  (braidCode cyclicTriangleWidthExample cyclicTriangleWidthLabels).get (by decide +kernel)

private theorem checkedRead :
    braidCode cyclicTriangleWidthExample cyclicTriangleWidthLabels = some readExample := by
  decide +kernel

theorem cyclicTriangleWidthExample_isKnot : IsKnot cyclicTriangleWidthExample :=
  braidCode_isKnot checkedRead

theorem cyclicTriangleWidthExample_has_cyclic_triangle :
    ∃ code, braidCode cyclicTriangleWidthExample cyclicTriangleWidthLabels = some code ∧
      (readCyclicTriangle code 7 5 11).isSome :=
  ⟨readExample,checkedRead,by decide +kernel⟩

theorem cyclicTriangleWidthExample_trim_fails :
    (replayBraidCyclicTriangleTrim cyclicTriangleWidthExample cyclicTriangleWidthLabels 7 5 11).isNone := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem polynomial :
    ExactEvaluator.referencePolynomial cyclicTriangleWidthExample =
      [(-24,-1),(-20,1),(-16,-1),(-12,2),(-8,-1),(-4,1)] := by
  decide +kernel

private theorem firstCoefficient : jonesCoefficient cyclicTriangleWidthExample (-24) ≠ 0 := by
  rw [← ExactEvaluator.referencePolynomial_correct,polynomial]
  decide

private theorem belowFirst (e : Int) (below : e < -24) : jonesCoefficient cyclicTriangleWidthExample e = 0 := by
  rw [← ExactEvaluator.referencePolynomial_correct,polynomial]
  have sub (n : Int) (above : -24 ≤ n) : e ≠ n := by omega
  simp [SparseLaurent.coefficient,sub (-24) (by decide),sub (-20) (by decide),sub (-16) (by decide),
    sub (-12) (by decide),sub (-8) (by decide),sub (-4) (by decide)]

/-- The example admits no Markov representative with fewer strands. -/
theorem cyclicTriangleWidthExample_minimal (target : Braid)
    (move : MarkovEquivalent cyclicTriangleWidthExample target) :
    cyclicTriangleWidthExample.gaps ≤ target.gaps := by
  change 2 ≤ target.gaps
  have same := jonesCoefficient_markov move
  have nonzero : jonesCoefficient target (-24) ≠ 0 := by
    rw [← same]
    exact firstCoefficient
  have below (f : Int) (hf : f < -24) : jonesCoefficient target f = 0 := by
    rw [← same]
    exact belowFirst f hf
  obtain ⟨n,word⟩ := target
  cases n with
  | zero =>
    cases word with
    | nil =>
      exact False.elim (nonzero (by decide +kernel))
    | cons crossing _ => exact Fin.elim0 crossing.index
  | succ n =>
    cases n with
    | zero =>
      have bad := TwoStrand.least_negative_exponent_mod_six word (by decide : (-24 : Int) < -2) nonzero below
      contradiction
    | succ n => simp

end Jones.GaussReidemeister
