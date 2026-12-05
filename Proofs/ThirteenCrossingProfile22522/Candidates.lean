import Proofs.ThirteenCrossingProfileBatches

/-! The signings that pass the packed test for `[2,2,5,2,2]`. -/

namespace Jones.ThirteenCrossing.Profile22522

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def residual0 : BraidWord 5 :=
  [p 0,m 1,p 0,m 2,m 1,m 2,m 3,p 2,p 4,m 3,p 2,p 2,p 4]

def residual1 : BraidWord 5 :=
  [p 0,m 1,p 0,p 2,m 1,m 2,m 3,m 2,p 4,m 3,p 2,p 2,p 4]

def residual2 : BraidWord 5 :=
  [p 0,m 1,p 0,m 2,m 1,p 2,p 2,p 4,m 3,p 2,p 4,m 3,m 2]

def residual3 : BraidWord 5 :=
  [p 0,m 1,p 0,p 2,m 1,p 2,p 2,p 4,m 3,m 2,p 4,m 3,m 2]

def residual4 : BraidWord 5 :=
  [p 0,m 1,p 0,m 2,m 1,p 2,p 2,m 3,p 2,p 4,m 3,m 2,p 4]

def residual5 : BraidWord 5 :=
  [p 0,m 1,p 0,p 2,m 1,p 2,p 2,m 3,m 2,p 4,m 3,m 2,p 4]

def residuals : List (BraidWord 5) := [residual0,residual1,residual2,residual3,residual4,residual5]

def knownResidual (w : BraidWord 5) : Bool := decide (w ∈ residuals)

end Jones.ThirteenCrossing.Profile22522
