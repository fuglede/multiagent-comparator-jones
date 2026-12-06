import Proofs.EKTClaspOrientedTwists
import Proofs.EKTClaspUnitCandidate

/-! Run with `lake env lean --run scripts/check-ekt-oriented-triples.lean`. -/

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

example : orientedClaspWrithe unitCandidateClaspWord (claspPairedDirections true true) = unitCandidateWrithe := by
  decide +kernel

example : orientedClaspWrithe claspWord (claspPairedDirections true true) = ll₂Writhe := by
  decide +kernel

def main : IO Unit := do
  let mut points := []
  for a in [0,1] do
    for b in [0,1] do
      for c in [0,1] do
        for other in [true,false] do
          let top := claspPairedDirections true other
          let bottom := (originalSites.twistEntryDirections top a b c).2.2.2
          if claspEndsPair bottom then
            IO.println s!"Solving parity {(a,b,c)} with top directions {true}, {other}"
            let some found := originalSites.orientedUnitTriplesInParity? top a b c
              | throw (IO.userError s!"A surviving system has fewer than three independent rows in parity {(a,b,c)}")
            points := points ++ found
  let triples := points.eraseDups
  IO.println s!"Found oriented unit-Jones net twist triples {triples}"
  unless triples == [(1,-1,-5)] do
    throw (IO.userError s!"Unexpected list of net twist triples {triples}")
