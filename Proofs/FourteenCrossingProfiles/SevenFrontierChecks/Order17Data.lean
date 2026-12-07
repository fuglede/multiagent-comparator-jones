import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order17

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 4, 3, 2, 5, 4, 3, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, m 4, m 3, p 2, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 5, .braid 1 1 1],
    .fixed 6 [.cycle 2, .braid 0 2 2], .fixed 6 [.cycle 6, .braid 0 5 6], .exchange 1 10 false, .fixed 6 [.cycle 0,
    .braid 0 0 0], .fixed 6 [.cycle 10, .cancel 0 3]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, m 4, p 3, p 2, p 5, m 4, m 3, p 5], .reverse (.mirror (.band false []
    [⟨5,6,.negative⟩, ⟨3,4,.positive⟩, ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.negative⟩,
    ⟨4,5,.positive⟩, ⟨3,4,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩] [.rewrite 8 [⟨1,3,.positive⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 6
    [⟨2,3,.negative⟩,⟨5,6,.negative⟩], .rewrite 11 [⟨2,3,.negative⟩,⟨4,5,.positive⟩], .rewrite 11
    [⟨2,4,.negative⟩,⟨3,4,.positive⟩], .rewrite 11 [⟨2,4,.negative⟩,⟨5,6,.negative⟩], .rewrite 11
    [⟨2,4,.negative⟩,⟨0,1,.negative⟩], .rewrite 11 [⟨2,4,.negative⟩,⟨1,4,.positive⟩], .trim 2, .rewrite 2
    [⟨2,3,.positive⟩,⟨4,5,.negative⟩], .rewrite 10 [⟨2,3,.positive⟩,⟨0,1,.negative⟩], .rewrite 10
    [⟨2,3,.positive⟩,⟨1,2,.positive⟩]]))⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 4, p 3, p 2, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 4, m 3, m 2, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 4, m 3, p 2, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 4, p 3, m 2, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, m 1, p 0, m 1, m 2, m 1, p 3, m 4, p 3, p 2, p 5, m 4, p 3, p 5],
  [p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 4, p 3, m 2, p 5, m 4, p 3, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [2186, 2202, 2218, 2266, 2282, 2298, 2442, 2474, 2490, 2506, 2522, 2538, 2554, 2698, 2714, 2746, 2762,
   2778, 2794, 2810, 2970, 2986, 3002, 3018, 3034, 3050, 3066, 6282, 6314, 6330, 6346, 6362, 6378, 6394,
   6554, 6570, 6586, 6602, 6618, 6634, 6650, 6810, 6826, 6842, 6858, 6874, 6890, 6906, 7050, 7066, 7082,
   7098, 7114, 7130, 7146, 7162, 9226, 9242, 9258, 9274, 9290, 9306, 9322, 9338, 9482, 9498, 9514, 9530,
   9546, 9562, 9578, 9594, 9738, 9754, 9770, 9786, 9802, 9818, 9834, 9850, 9994, 10010, 10026, 10042,
   10058, 10074, 10090, 10106, 13322, 13338, 13354, 13370, 13386, 13402, 13418, 13434, 13578, 13594,
   13610, 13626, 13642, 13658, 13674, 13690, 13834, 13850, 13866, 13882, 13898, 13914, 13930, 13946,
   14090, 14106, 14122, 14138, 14154, 14170, 14186, 14202]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order17
