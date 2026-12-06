import Proofs.EKTClaspFullRank

/-! Run with `lake env lean --run scripts/check-ekt-unit-triples.lean`. -/

open Jones Jones.EKT

private def originalSites : TripleTwistClasp where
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
  let some points := originalSites.unitTriples? 3
    | throw (IO.userError "A surviving affine system has fewer than three independent rows")
  let triples := points.eraseDups
  IO.println s!"At the original sites and writhe three, found unit-Jones net twist triples {triples}"
  unless triples == [(1,-1,-5)] do
    throw (IO.userError s!"Unexpected list of net twist triples {triples}")
