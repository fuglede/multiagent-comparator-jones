import Proofs.EKTClaspShiftPatterns

/-! Run with `lake env lean --run scripts/check-ekt-last-exponents.lean`. -/

open Jones Jones.EKT SparseLaurent

private def candidateSites : TripleTwistClasp where
  front := []
  between := []
  following := []
  tail := claspWord
  firstGap := 2
  secondGap := 1
  thirdGap := 0
  leftBox := tangleFiveOneTwo
  rightBox := mirrorBracket tangleFiveOneTwo

def main : IO Unit := do
  let bounds := shiftedSupportBounds claspSpectralTerms candidateSites.numerator
  IO.println s!"Support interval {bounds}"
  (← IO.getStdout).flush
  let solutions := candidateSites.lastExponents 1 (-1) 3
  IO.println s!"For first net twists 1 and -1 and writhe 3, found last net twists {solutions}"
  unless solutions == [-5] do
    throw (IO.userError s!"Expected the known net twist -5, found {solutions}")
