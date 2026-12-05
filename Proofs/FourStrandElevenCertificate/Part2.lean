import Proofs.FourStrandElevenFastCover

/-! Independent signed cover checks for one part of the unsigned order list. -/

namespace Jones.FourStrandEleven.Certificate

open FourStrandNine (Indices)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def batch9 : List Indices := [
  [1,0,0,0,2,2,1,2,1,2,1],
  [1,0,0,0,2,2,1,2,1,2,2],
  [1,0,0,0,2,2,1,2,2,1,2],
  [1,0,0,0,2,2,2,1,0,0,1],
  [1,0,0,0,2,2,2,1,0,0,2],
  [1,0,0,0,2,2,2,1,0,1,1],
  [1,0,0,0,2,2,2,1,0,1,2],
  [1,0,0,0,2,2,2,1,1,0,0],
  [1,0,0,0,2,2,2,1,1,1,0],
  [1,0,0,0,2,2,2,1,1,1,1],
  [1,0,0,1,0,0,1,0,2,1,2],
  [1,0,0,1,0,0,1,2,1,0,2],
  [1,0,0,1,0,0,2,1,0,2,1],
  [1,0,0,1,0,0,2,1,0,2,2],
  [1,0,0,1,0,0,2,1,2,1,0],
  [1,0,0,1,0,0,2,2,1,0,2],
  [1,0,0,1,0,1,0,0,2,1,2],
  [1,0,0,1,0,1,0,1,2,1,2],
  [1,0,0,1,0,1,0,2,1,0,2],
  [1,0,0,1,0,1,0,2,1,2,1],
  [1,0,0,1,0,1,0,2,1,2,2],
  [1,0,0,1,0,1,0,2,2,1,2],
  [1,0,0,1,0,1,1,1,2,1,2],
  [1,0,0,1,0,1,1,2,1,2,1]
]

private def batch9part0 := (batch9.drop 0).take 8
private theorem batch9part0_covered :
    batch9part0.all fastCoveredRoot = true := by decide +kernel

private def batch9part1 := (batch9.drop 8).take 8
private theorem batch9part1_covered :
    batch9part1.all fastCoveredRoot = true := by decide +kernel

private def batch9part2 := (batch9.drop 16).take 8
private theorem batch9part2_covered :
    batch9part2.all fastCoveredRoot = true := by decide +kernel

private theorem batch9_covered : batch9.all fastCoveredRoot = true := by
  change (batch9part0 ++ batch9part1 ++ batch9part2).all fastCoveredRoot = true
  simp [List.all_append,batch9part0_covered,batch9part1_covered,batch9part2_covered]

def orders2 : List Indices := [batch9].flatten

theorem orders2_covered : orders2.all fastCoveredRoot = true := by
  simp [orders2, batch9_covered]

end Jones.FourStrandEleven.Certificate
