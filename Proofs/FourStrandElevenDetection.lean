import Proofs.FourStrandElevenBandReplays
import Proofs.FourStrandElevenFastCover

/-!
# Jones detects the unknot through eleven braid crossings

The explicit unsigned orders below are checked by prefix against the
generated reflection-minimal orders. The independent Boolean checks
certify the signed cover using the sound replay and trace tests.
-/

namespace Jones.FourStrandEleven

open FourStrandMinimalOrder
open FourStrandNine (Indices)

section CoverCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def batch0 : List Indices := [
  [1,0,0,0,0,0,0,0,2,1,2],
  [1,0,0,0,0,0,0,2,1,0,2],
  [1,0,0,0,0,0,1,0,2,1,2],
  [1,0,0,0,0,0,1,0,2,2,2],
  [1,0,0,0,0,0,1,1,2,1,2],
  [1,0,0,0,0,0,1,1,2,2,2],
  [1,0,0,0,0,0,1,2,1,0,2],
  [1,0,0,0,0,0,1,2,1,2,1],
  [1,0,0,0,0,0,1,2,1,2,2],
  [1,0,0,0,0,0,1,2,2,1,2],
  [1,0,0,0,0,0,1,2,2,2,1],
  [1,0,0,0,0,0,2,1,0,0,2],
  [1,0,0,0,0,0,2,1,0,1,2],
  [1,0,0,0,0,0,2,1,0,2,2],
  [1,0,0,0,0,0,2,1,1,1,2],
  [1,0,0,0,0,0,2,1,1,2,2],
  [1,0,0,0,0,0,2,1,2,1,0],
  [1,0,0,0,0,0,2,1,2,1,1],
  [1,0,0,0,0,0,2,1,2,2,1],
  [1,0,0,0,0,0,2,1,2,2,2],
  [1,0,0,0,0,0,2,2,1,0,2],
  [1,0,0,0,0,0,2,2,1,1,2],
  [1,0,0,0,0,0,2,2,1,2,1],
  [1,0,0,0,0,0,2,2,2,1,0]
]

private theorem batch0_covered : batch0.all fastCoveredRoot = true := by
  decide +kernel

private def batch1 : List Indices := [
  [1,0,0,0,0,0,2,2,2,1,1],
  [1,0,0,0,0,0,2,2,2,1,2],
  [1,0,0,0,0,1,0,1,2,1,2],
  [1,0,0,0,0,1,0,1,2,2,2],
  [1,0,0,0,0,1,0,2,1,2,1],
  [1,0,0,0,0,1,0,2,1,2,2],
  [1,0,0,0,0,1,0,2,2,1,2],
  [1,0,0,0,0,1,0,2,2,2,1],
  [1,0,0,0,0,1,1,0,2,1,2],
  [1,0,0,0,0,1,1,0,2,2,2],
  [1,0,0,0,0,1,1,2,1,0,2],
  [1,0,0,0,0,1,2,1,0,2,1],
  [1,0,0,0,0,1,2,1,0,2,2],
  [1,0,0,0,0,1,2,1,2,1,0],
  [1,0,0,0,0,1,2,2,1,0,2],
  [1,0,0,0,0,1,2,2,2,1,0],
  [1,0,0,0,0,2,1,0,0,0,2],
  [1,0,0,0,0,2,1,0,1,0,2],
  [1,0,0,0,0,2,1,0,1,1,2],
  [1,0,0,0,0,2,1,0,1,2,2],
  [1,0,0,0,0,2,1,0,2,1,0],
  [1,0,0,0,0,2,1,0,2,1,1],
  [1,0,0,0,0,2,1,0,2,2,1],
  [1,0,0,0,0,2,1,0,2,2,2]
]

private theorem batch1_covered : batch1.all fastCoveredRoot = true := by
  decide +kernel

private def batch2 : List Indices := [
  [1,0,0,0,0,2,1,1,0,1,2],
  [1,0,0,0,0,2,1,1,0,2,2],
  [1,0,0,0,0,2,1,1,1,0,2],
  [1,0,0,0,0,2,1,2,1,0,1],
  [1,0,0,0,0,2,1,2,1,1,0],
  [1,0,0,0,0,2,1,2,2,1,0],
  [1,0,0,0,0,2,2,1,0,1,2],
  [1,0,0,0,0,2,2,1,0,2,1],
  [1,0,0,0,0,2,2,1,1,0,2],
  [1,0,0,0,0,2,2,1,2,1,0],
  [1,0,0,0,0,2,2,2,1,0,1],
  [1,0,0,0,0,2,2,2,1,0,2],
  [1,0,0,0,0,2,2,2,1,1,0],
  [1,0,0,0,1,0,0,0,2,1,2],
  [1,0,0,0,1,0,0,0,2,2,2],
  [1,0,0,0,1,0,0,1,2,1,2],
  [1,0,0,0,1,0,0,1,2,2,2],
  [1,0,0,0,1,0,0,2,1,0,2],
  [1,0,0,0,1,0,0,2,1,2,1],
  [1,0,0,0,1,0,0,2,1,2,2],
  [1,0,0,0,1,0,0,2,2,1,2],
  [1,0,0,0,1,0,0,2,2,2,1],
  [1,0,0,0,1,0,1,1,2,1,2],
  [1,0,0,0,1,0,1,1,2,2,2]
]

private theorem batch2_covered : batch2.all fastCoveredRoot = true := by
  decide +kernel

private def batch3 : List Indices := [
  [1,0,0,0,1,0,1,2,1,2,1],
  [1,0,0,0,1,0,1,2,1,2,2],
  [1,0,0,0,1,0,1,2,2,1,2],
  [1,0,0,0,1,0,1,2,2,2,1],
  [1,0,0,0,1,0,2,1,0,0,2],
  [1,0,0,0,1,0,2,1,0,1,2],
  [1,0,0,0,1,0,2,1,0,2,1],
  [1,0,0,0,1,0,2,1,1,1,2],
  [1,0,0,0,1,0,2,1,1,2,2],
  [1,0,0,0,1,0,2,1,2,1,1],
  [1,0,0,0,1,0,2,1,2,2,1],
  [1,0,0,0,1,0,2,1,2,2,2],
  [1,0,0,0,1,0,2,2,1,1,2],
  [1,0,0,0,1,0,2,2,1,2,1],
  [1,0,0,0,1,0,2,2,2,1,1],
  [1,0,0,0,1,0,2,2,2,1,2],
  [1,0,0,0,1,1,0,0,2,1,2],
  [1,0,0,0,1,1,0,0,2,2,2],
  [1,0,0,0,1,1,0,2,1,0,2],
  [1,0,0,0,1,1,1,0,2,1,2],
  [1,0,0,0,1,1,1,0,2,2,2],
  [1,0,0,0,1,1,1,1,2,1,2],
  [1,0,0,0,1,1,1,1,2,2,2],
  [1,0,0,0,1,1,1,2,1,0,2]
]

private theorem batch3_covered : batch3.all fastCoveredRoot = true := by
  decide +kernel

private def batch4 : List Indices := [
  [1,0,0,0,1,1,1,2,1,2,1],
  [1,0,0,0,1,1,1,2,1,2,2],
  [1,0,0,0,1,1,1,2,2,1,2],
  [1,0,0,0,1,1,1,2,2,2,1],
  [1,0,0,0,1,1,2,1,0,0,2],
  [1,0,0,0,1,1,2,1,0,1,2],
  [1,0,0,0,1,1,2,1,0,2,2],
  [1,0,0,0,1,1,2,1,1,1,2],
  [1,0,0,0,1,1,2,1,1,2,2],
  [1,0,0,0,1,1,2,1,2,1,0],
  [1,0,0,0,1,1,2,1,2,1,1],
  [1,0,0,0,1,1,2,1,2,2,1],
  [1,0,0,0,1,1,2,1,2,2,2],
  [1,0,0,0,1,1,2,2,1,0,2],
  [1,0,0,0,1,1,2,2,1,1,2],
  [1,0,0,0,1,1,2,2,1,2,1],
  [1,0,0,0,1,1,2,2,2,1,0],
  [1,0,0,0,1,2,1,0,0,0,2],
  [1,0,0,0,1,2,1,0,0,2,1],
  [1,0,0,0,1,2,1,0,0,2,2],
  [1,0,0,0,1,2,1,0,1,0,2],
  [1,0,0,0,1,2,1,0,1,1,2],
  [1,0,0,0,1,2,1,0,1,2,1],
  [1,0,0,0,1,2,1,0,2,1,1]
]

private theorem batch4_covered : batch4.all fastCoveredRoot = true := by
  decide +kernel

private def batch5 : List Indices := [
  [1,0,0,0,1,2,1,0,2,1,2],
  [1,0,0,0,1,2,1,0,2,2,2],
  [1,0,0,0,1,2,1,1,0,1,2],
  [1,0,0,0,1,2,1,1,0,2,2],
  [1,0,0,0,1,2,1,1,1,0,2],
  [1,0,0,0,1,2,1,1,1,2,1],
  [1,0,0,0,1,2,1,1,1,2,2],
  [1,0,0,0,1,2,1,1,2,1,2],
  [1,0,0,0,1,2,1,1,2,2,1],
  [1,0,0,0,1,2,1,2,1,0,0],
  [1,0,0,0,1,2,1,2,1,1,0],
  [1,0,0,0,1,2,1,2,1,1,1],
  [1,0,0,0,1,2,1,2,1,1,2],
  [1,0,0,0,1,2,1,2,1,2,2],
  [1,0,0,0,1,2,1,2,2,1,0],
  [1,0,0,0,1,2,1,2,2,1,1],
  [1,0,0,0,1,2,2,1,0,0,2],
  [1,0,0,0,1,2,2,1,1,0,2],
  [1,0,0,0,1,2,2,1,1,1,2],
  [1,0,0,0,1,2,2,1,1,2,1],
  [1,0,0,0,1,2,2,1,2,1,0],
  [1,0,0,0,1,2,2,1,2,1,1],
  [1,0,0,0,1,2,2,1,2,1,2],
  [1,0,0,0,1,2,2,1,2,2,2]
]

private theorem batch5_covered : batch5.all fastCoveredRoot = true := by
  decide +kernel

private def batch6 : List Indices := [
  [1,0,0,0,2,1,0,0,0,2,2],
  [1,0,0,0,2,1,0,0,1,1,2],
  [1,0,0,0,2,1,0,0,1,2,2],
  [1,0,0,0,2,1,0,0,2,1,0],
  [1,0,0,0,2,1,0,0,2,1,1],
  [1,0,0,0,2,1,0,0,2,2,1],
  [1,0,0,0,2,1,0,0,2,2,2],
  [1,0,0,0,2,1,0,1,0,0,2],
  [1,0,0,0,2,1,0,1,1,0,2],
  [1,0,0,0,2,1,0,1,1,1,2],
  [1,0,0,0,2,1,0,1,1,2,2],
  [1,0,0,0,2,1,0,1,2,1,0],
  [1,0,0,0,2,1,0,1,2,1,1],
  [1,0,0,0,2,1,0,1,2,2,1],
  [1,0,0,0,2,1,0,2,1,0,1],
  [1,0,0,0,2,1,0,2,1,0,2],
  [1,0,0,0,2,1,0,2,1,1,0],
  [1,0,0,0,2,1,0,2,1,1,2],
  [1,0,0,0,2,1,0,2,1,2,1],
  [1,0,0,0,2,1,0,2,2,1,1],
  [1,0,0,0,2,1,0,2,2,1,2],
  [1,0,0,0,2,1,1,0,0,1,2],
  [1,0,0,0,2,1,1,0,0,2,2],
  [1,0,0,0,2,1,1,0,1,0,2]
]

private theorem batch6_covered : batch6.all fastCoveredRoot = true := by
  decide +kernel

private def batch7 : List Indices := [
  [1,0,0,0,2,1,1,1,0,0,2],
  [1,0,0,0,2,1,1,1,0,1,2],
  [1,0,0,0,2,1,1,1,0,2,2],
  [1,0,0,0,2,1,1,1,1,1,2],
  [1,0,0,0,2,1,1,1,1,2,2],
  [1,0,0,0,2,1,1,1,2,1,0],
  [1,0,0,0,2,1,1,1,2,1,1],
  [1,0,0,0,2,1,1,1,2,2,1],
  [1,0,0,0,2,1,1,2,1,0,2],
  [1,0,0,0,2,1,1,2,1,1,2],
  [1,0,0,0,2,1,1,2,1,2,1],
  [1,0,0,0,2,1,1,2,2,1,0],
  [1,0,0,0,2,1,1,2,2,1,1],
  [1,0,0,0,2,1,1,2,2,1,2],
  [1,0,0,0,2,1,2,1,0,0,1],
  [1,0,0,0,2,1,2,1,0,1,1],
  [1,0,0,0,2,1,2,1,0,1,2],
  [1,0,0,0,2,1,2,1,0,2,2],
  [1,0,0,0,2,1,2,1,1,0,0],
  [1,0,0,0,2,1,2,1,1,0,2],
  [1,0,0,0,2,1,2,1,1,1,0],
  [1,0,0,0,2,1,2,1,1,1,1],
  [1,0,0,0,2,1,2,1,1,2,1],
  [1,0,0,0,2,1,2,1,1,2,2]
]

private theorem batch7_covered : batch7.all fastCoveredRoot = true := by
  decide +kernel

private def batch8 : List Indices := [
  [1,0,0,0,2,1,2,1,2,1,2],
  [1,0,0,0,2,1,2,1,2,2,1],
  [1,0,0,0,2,1,2,2,1,0,0],
  [1,0,0,0,2,1,2,2,1,1,0],
  [1,0,0,0,2,1,2,2,1,1,1],
  [1,0,0,0,2,1,2,2,1,1,2],
  [1,0,0,0,2,1,2,2,1,2,2],
  [1,0,0,0,2,2,1,0,0,1,2],
  [1,0,0,0,2,2,1,0,0,2,1],
  [1,0,0,0,2,2,1,0,1,1,2],
  [1,0,0,0,2,2,1,0,1,2,1],
  [1,0,0,0,2,2,1,0,2,1,1],
  [1,0,0,0,2,2,1,0,2,1,2],
  [1,0,0,0,2,2,1,1,0,0,2],
  [1,0,0,0,2,2,1,1,1,0,2],
  [1,0,0,0,2,2,1,1,1,1,2],
  [1,0,0,0,2,2,1,1,1,2,1],
  [1,0,0,0,2,2,1,1,2,1,0],
  [1,0,0,0,2,2,1,1,2,1,1],
  [1,0,0,0,2,2,1,1,2,1,2],
  [1,0,0,0,2,2,1,2,1,0,0],
  [1,0,0,0,2,2,1,2,1,0,2],
  [1,0,0,0,2,2,1,2,1,1,0],
  [1,0,0,0,2,2,1,2,1,1,1]
]

private theorem batch8_covered : batch8.all fastCoveredRoot = true := by
  decide +kernel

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

private def batch11 : List Indices := [
  [1,0,0,1,0,2,1,2,1,2,2],
  [1,0,0,1,0,2,1,2,2,1,1],
  [1,0,0,1,0,2,2,1,0,0,2],
  [1,0,0,1,0,2,2,1,0,1,2],
  [1,0,0,1,0,2,2,1,0,2,1],
  [1,0,0,1,0,2,2,1,1,1,2],
  [1,0,0,1,0,2,2,1,1,2,1],
  [1,0,0,1,0,2,2,1,2,1,1],
  [1,0,0,1,0,2,2,1,2,1,2],
  [1,0,0,1,1,0,0,2,1,0,2],
  [1,0,0,1,1,0,1,0,2,1,2],
  [1,0,0,1,1,0,1,1,2,1,2],
  [1,0,0,1,1,0,1,2,1,0,2],
  [1,0,0,1,1,0,1,2,1,2,1],
  [1,0,0,1,1,0,1,2,1,2,2],
  [1,0,0,1,1,0,2,1,0,0,2],
  [1,0,0,1,1,0,2,1,0,1,2],
  [1,0,0,1,1,0,2,1,0,2,2],
  [1,0,0,1,1,0,2,1,1,1,2],
  [1,0,0,1,1,0,2,1,1,2,2],
  [1,0,0,1,1,0,2,1,2,1,0],
  [1,0,0,1,1,0,2,1,2,1,1],
  [1,0,0,1,1,0,2,1,2,2,1],
  [1,0,0,1,1,0,2,2,1,0,2]
]

private theorem batch11_covered : batch11.all fastCoveredRoot = true := by
  decide +kernel

private def batch12 : List Indices := [
  [1,0,0,1,1,0,2,2,1,1,2],
  [1,0,0,1,1,0,2,2,1,2,1],
  [1,0,0,1,1,1,0,1,2,1,2],
  [1,0,0,1,1,1,0,2,1,2,1],
  [1,0,0,1,1,1,0,2,1,2,2],
  [1,0,0,1,1,1,0,2,2,1,2],
  [1,0,0,1,1,1,1,0,2,1,2],
  [1,0,0,1,1,1,1,2,1,0,2],
  [1,0,0,1,1,1,2,1,0,2,1],
  [1,0,0,1,1,1,2,1,0,2,2],
  [1,0,0,1,1,1,2,1,2,1,0],
  [1,0,0,1,1,2,1,0,1,0,2],
  [1,0,0,1,1,2,1,0,1,1,2],
  [1,0,0,1,1,2,1,0,1,2,2],
  [1,0,0,1,1,2,1,0,2,1,0],
  [1,0,0,1,1,2,1,0,2,1,1],
  [1,0,0,1,1,2,1,0,2,2,1],
  [1,0,0,1,1,2,1,1,0,1,2],
  [1,0,0,1,1,2,1,1,0,2,2],
  [1,0,0,1,1,2,1,1,1,0,2],
  [1,0,0,1,1,2,1,2,1,0,1],
  [1,0,0,1,1,2,1,2,1,1,0],
  [1,0,0,1,1,2,1,2,2,1,0],
  [1,0,0,1,1,2,2,1,0,1,2]
]

private theorem batch12_covered : batch12.all fastCoveredRoot = true := by
  decide +kernel

private def batch13 : List Indices := [
  [1,0,0,1,2,1,0,0,2,1,0],
  [1,0,0,1,2,1,0,1,0,2,1],
  [1,0,0,1,2,1,0,1,0,2,2],
  [1,0,0,1,2,1,0,1,1,2,1],
  [1,0,0,1,2,1,0,1,1,2,2],
  [1,0,0,1,2,1,0,1,2,1,0],
  [1,0,0,1,2,1,0,1,2,1,2],
  [1,0,0,1,2,1,0,2,1,0,1],
  [1,0,0,1,2,1,0,2,1,0,2],
  [1,0,0,1,2,1,0,2,1,1,1],
  [1,0,0,1,2,1,0,2,1,1,2],
  [1,0,0,1,2,1,0,2,1,2,2],
  [1,0,0,1,2,1,0,2,2,1,0],
  [1,0,0,1,2,1,0,2,2,1,1],
  [1,0,0,1,2,1,1,0,1,2,1],
  [1,0,0,1,2,1,1,0,1,2,2],
  [1,0,0,1,2,1,1,0,2,1,2],
  [1,0,0,1,2,1,1,0,2,2,1],
  [1,0,0,1,2,1,1,1,0,2,1],
  [1,0,0,1,2,1,1,1,0,2,2],
  [1,0,0,1,2,1,1,1,2,1,0],
  [1,0,0,1,2,1,1,2,1,0,2],
  [1,0,0,1,2,1,1,2,2,1,0],
  [1,0,0,1,2,1,2,1,0,1,0]
]

private theorem batch13_covered : batch13.all fastCoveredRoot = true := by
  decide +kernel

private def batch14 : List Indices := [
  [1,0,0,1,2,1,2,1,0,1,1],
  [1,0,0,1,2,1,2,1,0,1,2],
  [1,0,0,1,2,1,2,1,0,2,2],
  [1,0,0,1,2,1,2,1,1,0,1],
  [1,0,0,1,2,1,2,1,1,0,2],
  [1,0,0,1,2,1,2,1,1,1,0],
  [1,0,0,2,1,0,0,2,1,0,1],
  [1,0,0,2,1,0,0,2,1,1,0],
  [1,0,0,2,1,0,0,2,2,1,0],
  [1,0,0,2,1,0,1,0,0,2,2],
  [1,0,0,2,1,0,1,0,1,1,2],
  [1,0,0,2,1,0,1,0,2,1,0],
  [1,0,0,2,1,0,1,0,2,1,1],
  [1,0,0,2,1,0,1,0,2,2,1],
  [1,0,0,2,1,0,1,1,1,0,2],
  [1,0,0,2,1,0,1,1,1,1,2],
  [1,0,0,2,1,0,1,1,2,1,0],
  [1,0,0,2,1,0,1,1,2,1,1],
  [1,0,0,2,1,0,1,2,1,0,1],
  [1,0,0,2,1,0,1,2,1,0,2],
  [1,0,0,2,1,0,1,2,1,1,0],
  [1,0,0,2,1,0,1,2,1,1,2],
  [1,0,0,2,1,0,1,2,1,2,1],
  [1,0,0,2,1,0,2,1,0,1,1]
]

private theorem batch14_covered : batch14.all fastCoveredRoot = true := by
  decide +kernel

private def batch15 : List Indices := [
  [1,0,0,2,1,0,2,1,0,2,1],
  [1,0,0,2,1,0,2,1,0,2,2],
  [1,0,0,2,1,0,2,1,1,1,0],
  [1,0,0,2,1,0,2,1,1,1,1],
  [1,0,0,2,1,0,2,1,1,2,1],
  [1,0,0,2,1,0,2,1,2,1,0],
  [1,0,0,2,1,0,2,1,2,1,2],
  [1,0,0,2,1,0,2,2,1,0,1],
  [1,0,0,2,1,0,2,2,1,1,1],
  [1,0,0,2,1,0,2,2,1,1,2],
  [1,0,0,2,1,1,0,1,0,1,2],
  [1,0,0,2,1,1,0,1,1,1,2],
  [1,0,0,2,1,1,0,1,2,1,0],
  [1,0,0,2,1,1,0,1,2,1,1],
  [1,0,0,2,1,1,0,2,1,0,2],
  [1,0,0,2,1,1,0,2,1,1,2],
  [1,0,0,2,1,1,0,2,1,2,1],
  [1,0,0,2,1,1,0,2,2,1,0],
  [1,0,0,2,1,1,0,2,2,1,1],
  [1,0,0,2,1,1,1,0,1,0,2],
  [1,0,0,2,1,1,1,0,1,1,2],
  [1,0,0,2,1,1,1,0,2,1,0],
  [1,0,0,2,1,1,1,0,2,1,1],
  [1,0,0,2,1,1,1,1,0,1,2]
]

private theorem batch15_covered : batch15.all fastCoveredRoot = true := by
  decide +kernel

private def batch16 : List Indices := [
  [1,0,0,2,1,1,1,1,1,0,2],
  [1,0,0,2,1,1,1,2,1,0,1],
  [1,0,0,2,1,1,1,2,1,1,0],
  [1,0,0,2,1,1,2,1,0,1,2],
  [1,0,0,2,1,1,2,1,0,2,1],
  [1,0,0,2,1,1,2,1,1,0,2],
  [1,0,0,2,1,1,2,1,2,1,0],
  [1,0,0,2,1,2,1,0,1,0,1],
  [1,0,0,2,1,2,1,0,1,1,1],
  [1,0,0,2,1,2,1,0,1,2,1],
  [1,0,0,2,1,2,1,0,2,1,2],
  [1,0,0,2,1,2,1,1,0,1,0],
  [1,0,0,2,1,2,1,1,0,1,1],
  [1,0,0,2,1,2,1,1,0,2,1],
  [1,0,0,2,1,2,1,1,1,0,1],
  [1,0,0,2,1,2,1,1,1,1,0],
  [1,0,0,2,1,2,1,1,2,1,0],
  [1,0,0,2,1,2,1,2,1,0,2],
  [1,0,0,2,2,1,0,1,0,1,2],
  [1,0,0,2,2,1,0,1,0,2,1],
  [1,0,0,2,2,1,0,1,1,1,2],
  [1,0,0,2,2,1,0,1,1,2,1],
  [1,0,0,2,2,1,0,1,2,1,1],
  [1,0,0,2,2,1,0,1,2,1,2]
]

private theorem batch16_covered : batch16.all fastCoveredRoot = true := by
  decide +kernel

private def batch17 : List Indices := [
  [1,0,0,2,2,1,0,2,1,0,1],
  [1,0,0,2,2,1,0,2,1,1,1],
  [1,0,0,2,2,1,1,0,1,0,2],
  [1,0,0,2,2,1,1,0,1,1,2],
  [1,0,0,2,2,1,1,0,1,2,1],
  [1,0,0,2,2,1,1,0,2,1,0],
  [1,0,0,2,2,1,1,0,2,1,1],
  [1,0,0,2,2,1,1,1,0,1,2],
  [1,0,0,2,2,1,1,1,0,2,1],
  [1,0,0,2,2,1,1,1,1,0,2],
  [1,0,1,0,1,0,1,0,2,1,2],
  [1,0,1,0,1,0,1,2,1,0,2],
  [1,0,1,0,1,0,2,1,0,2,1],
  [1,0,1,0,1,1,0,1,2,1,2],
  [1,0,1,0,1,1,0,2,1,0,2],
  [1,0,1,0,1,1,0,2,1,2,1],
  [1,0,1,0,1,1,1,1,2,1,2],
  [1,0,1,0,1,1,1,2,1,2,1],
  [1,0,1,0,1,1,2,1,0,1,2],
  [1,0,1,0,1,1,2,1,0,2,1],
  [1,0,1,0,1,1,2,1,1,1,2],
  [1,0,1,0,1,2,1,0,1,2,1],
  [1,0,1,0,1,2,1,0,2,1,2],
  [1,0,1,0,1,2,1,1,1,2,1]
]

private theorem batch17_covered : batch17.all fastCoveredRoot = true := by
  decide +kernel

private def batch18 : List Indices := [
  [1,0,1,0,1,2,1,1,2,1,2],
  [1,0,1,0,2,1,0,1,0,2,1],
  [1,0,1,0,2,1,0,1,1,0,2],
  [1,0,1,0,2,1,0,1,1,1,2],
  [1,0,1,0,2,1,0,1,1,2,1],
  [1,0,1,0,2,1,0,1,2,1,1],
  [1,0,1,0,2,1,0,2,1,1,1],
  [1,0,1,0,2,1,0,2,1,2,1],
  [1,0,1,0,2,1,1,0,1,2,1],
  [1,0,1,0,2,1,1,0,2,1,2],
  [1,0,1,0,2,1,1,1,0,1,2],
  [1,0,1,0,2,1,1,1,0,2,1],
  [1,0,1,0,2,1,1,1,1,1,2],
  [1,0,1,0,2,1,1,1,2,1,1],
  [1,0,1,0,2,1,1,2,1,1,2],
  [1,0,1,0,2,1,2,1,1,0,1],
  [1,0,1,0,2,1,2,1,1,1,1],
  [1,0,1,0,2,1,2,1,1,2,1],
  [1,0,1,1,0,1,1,0,2,1,2],
  [1,0,1,1,0,2,1,0,1,1,2],
  [1,0,1,1,0,2,1,0,2,1,1],
  [1,0,1,1,0,2,1,1,0,1,2],
  [1,0,1,1,0,2,1,1,1,0,2],
  [1,0,1,1,1,0,2,1,0,1,2]
]

private theorem batch18_covered : batch18.all fastCoveredRoot = true := by
  decide +kernel

private def batch19 : List Indices := [
  [1,0,1,1,1,0,2,1,0,2,1],
  [1,0,1,1,1,0,2,1,1,1,2],
  [1,0,1,1,1,0,2,1,2,1,1],
  [1,0,1,1,1,1,0,2,1,0,2],
  [1,0,1,1,1,1,1,0,2,1,2],
  [1,0,1,1,1,1,2,1,0,1,2],
  [1,0,1,1,1,2,1,0,1,1,2],
  [1,0,1,1,1,2,1,0,1,2,1],
  [1,0,1,1,1,2,1,1,0,1,2],
  [1,0,2,1,0,2,1,0,2,1,1],
  [1,0,2,1,0,2,1,1,0,2,1]
]

private theorem batch19_covered : batch19.all fastCoveredRoot = true := by
  decide +kernel

private def certifiedOrders : List Indices := [
  batch0, batch1, batch2, batch3, batch4, batch5, batch6, batch7, batch8, batch9, batch10,
  batch11, batch12, batch13, batch14, batch15, batch16, batch17, batch18, batch19
].flatten

private theorem prefix_list : rootPrefixes = [
  [1,0,0,0], [1,0,0,1], [1,0,0,2], [1,0,1,0], [1,0,1,1], [1,0,1,2], [1,0,2,1], [1,0,2,2],
  [1,1,0,0], [1,1,0,1], [1,1,0,2], [1,1,1,0], [1,1,1,1], [1,1,1,2], [1,1,2,1], [1,1,2,2],
  [1,2,1,0], [1,2,1,1], [1,2,1,2], [1,2,2,1], [1,2,2,2]
] := by decide +kernel

private theorem prefix0_certified :
    reflectedRootsFrom [1,0,0,0] = (certifiedOrders.drop 0).take 226 := by decide +kernel

private theorem prefix1_certified :
    reflectedRootsFrom [1,0,0,1] = (certifiedOrders.drop 226).take 116 := by decide +kernel

private theorem prefix2_certified :
    reflectedRootsFrom [1,0,0,2] = (certifiedOrders.drop 342).take 76 := by decide +kernel

private theorem prefix3_certified :
    reflectedRootsFrom [1,0,1,0] = (certifiedOrders.drop 418).take 32 := by decide +kernel

private theorem prefix4_certified :
    reflectedRootsFrom [1,0,1,1] = (certifiedOrders.drop 450).take 15 := by decide +kernel

private theorem prefix5_certified :
    reflectedRootsFrom [1,0,1,2] = [] := by decide +kernel

private theorem prefix6_certified :
    reflectedRootsFrom [1,0,2,1] = (certifiedOrders.drop 465).take 2 := by decide +kernel

private theorem prefix7_certified :
    reflectedRootsFrom [1,0,2,2] = [] := by decide +kernel

private theorem prefix8_certified :
    reflectedRootsFrom [1,1,0,0] = [] := by decide +kernel

private theorem prefix9_certified :
    reflectedRootsFrom [1,1,0,1] = [] := by decide +kernel

private theorem prefix10_certified :
    reflectedRootsFrom [1,1,0,2] = [] := by decide +kernel

private theorem prefix11_certified :
    reflectedRootsFrom [1,1,1,0] = [] := by decide +kernel

private theorem prefix12_certified :
    reflectedRootsFrom [1,1,1,1] = [] := by decide +kernel

private theorem prefix13_certified :
    reflectedRootsFrom [1,1,1,2] = [] := by decide +kernel

private theorem prefix14_certified :
    reflectedRootsFrom [1,1,2,1] = [] := by decide +kernel

private theorem prefix15_certified :
    reflectedRootsFrom [1,1,2,2] = [] := by decide +kernel

private theorem prefix16_certified :
    reflectedRootsFrom [1,2,1,0] = [] := by decide +kernel

private theorem prefix17_certified :
    reflectedRootsFrom [1,2,1,1] = [] := by decide +kernel

private theorem prefix18_certified :
    reflectedRootsFrom [1,2,1,2] = [] := by decide +kernel

private theorem prefix19_certified :
    reflectedRootsFrom [1,2,2,1] = [] := by decide +kernel

private theorem prefix20_certified :
    reflectedRootsFrom [1,2,2,2] = [] := by decide +kernel

private theorem certifiedOrders_eq : reflectedRoots = certifiedOrders := by
  rw [reflectedRoots, rootsWith_eq_flatMap, List.filter_flatMap]
  change rootPrefixes.flatMap reflectedRootsFrom = certifiedOrders
  rw [prefix_list]
  simp only [List.flatMap_cons, List.flatMap_nil,
    prefix0_certified, prefix1_certified, prefix2_certified, prefix3_certified,
    prefix4_certified, prefix5_certified, prefix6_certified, prefix7_certified,
    prefix8_certified, prefix9_certified, prefix10_certified, prefix11_certified,
    prefix12_certified, prefix13_certified, prefix14_certified, prefix15_certified,
    prefix16_certified, prefix17_certified, prefix18_certified, prefix19_certified,
    prefix20_certified]
  rfl

private theorem reflectedCover_checked : reflectedRoots.all fastCoveredRoot = true := by
  rw [certifiedOrders_eq]
  simp [certifiedOrders, List.all_append,
    batch0_covered, batch1_covered, batch2_covered, batch3_covered, batch4_covered,
    batch5_covered, batch6_covered, batch7_covered, batch8_covered, batch9_covered,
    batch10_covered, batch11_covered, batch12_covered, batch13_covered, batch14_covered,
    batch15_covered, batch16_covered, batch17_covered, batch18_covered, batch19_covered]

end CoverCertificate

/-- A knot closure with at most eleven braid crossings and unit normalized
Jones polynomial is Markov equivalent to the one-strand unknot. -/
theorem detects_for_word_length_le_eleven (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_word_length_le_eleven_of_reflected_cover reflectedCover_checked remaining_isUnknot
    b length knot unit

end Jones.FourStrandEleven
