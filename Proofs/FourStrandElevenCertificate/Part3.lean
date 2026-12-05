import Proofs.FourStrandElevenFastCover

/-! Independent signed cover checks for one part of the unsigned order list. -/

namespace Jones.FourStrandEleven.Certificate

open FourStrandNine (Indices)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def batch10 : List Indices := [
  [1,0,0,1,0,1,1,2,1,2,2],
  [1,0,0,1,0,1,1,2,2,1,2],
  [1,0,0,1,0,1,2,1,0,0,2],
  [1,0,0,1,0,1,2,1,0,1,2],
  [1,0,0,1,0,1,2,1,0,2,1],
  [1,0,0,1,0,1,2,1,1,1,2],
  [1,0,0,1,0,1,2,1,1,2,2],
  [1,0,0,1,0,1,2,1,2,1,1],
  [1,0,0,1,0,1,2,1,2,2,1],
  [1,0,0,1,0,1,2,2,1,1,2],
  [1,0,0,1,0,2,1,0,0,2,1],
  [1,0,0,1,0,2,1,0,0,2,2],
  [1,0,0,1,0,2,1,0,1,2,1],
  [1,0,0,1,0,2,1,0,1,2,2],
  [1,0,0,1,0,2,1,0,2,1,0],
  [1,0,0,1,0,2,1,0,2,1,2],
  [1,0,0,1,0,2,1,0,2,2,1],
  [1,0,0,1,0,2,1,1,1,2,1],
  [1,0,0,1,0,2,1,1,1,2,2],
  [1,0,0,1,0,2,1,1,2,1,2],
  [1,0,0,1,0,2,1,1,2,2,1],
  [1,0,0,1,0,2,1,2,1,0,1],
  [1,0,0,1,0,2,1,2,1,1,1],
  [1,0,0,1,0,2,1,2,1,1,2]
]

private def batch10part0 := (batch10.drop 0).take 8
private theorem batch10part0_covered :
    batch10part0.all fastCoveredRoot = true := by decide +kernel

private def batch10part1 := (batch10.drop 8).take 8
private theorem batch10part1_covered :
    batch10part1.all fastCoveredRoot = true := by decide +kernel

private def batch10part2 := (batch10.drop 16).take 8
private theorem batch10part2_covered :
    batch10part2.all fastCoveredRoot = true := by decide +kernel

private theorem batch10_covered : batch10.all fastCoveredRoot = true := by
  change (batch10part0 ++ batch10part1 ++ batch10part2).all fastCoveredRoot = true
  simp [List.all_append,batch10part0_covered,batch10part1_covered,batch10part2_covered]

def orders3 : List Indices := [batch10].flatten

theorem orders3_covered : orders3.all fastCoveredRoot = true := by
  simp [orders3, batch10_covered]

end Jones.FourStrandEleven.Certificate
