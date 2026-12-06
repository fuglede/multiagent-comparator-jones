import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order20

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 5, 4, 3, 5]

def replays : List SevenShortening := [
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 2, m 4, p 3, p 5, m 4, p 3, p 5], .band false [] [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨4,5,.negative⟩, ⟨3,4,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.negative⟩, ⟨3,4,.positive⟩,
    ⟨5,6,.positive⟩] [.rewrite 3 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [], .rewrite 6
    [⟨5,6,.positive⟩,⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,⟨3,4,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩,⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,⟨3,4,.positive⟩], .rewrite 1
    [⟨1,4,.negative⟩,⟨3,4,.positive⟩], .rewrite 1 [], .rewrite 7 [⟨0,1,.positive⟩,⟨0,2,.negative⟩], .rewrite 2
    [⟨2,3,.positive⟩,⟨1,4,.negative⟩], .rewrite 9 [⟨0,3,.positive⟩,⟨0,2,.negative⟩], .trim 2, .rewrite 7
    [⟨1,2,.positive⟩,⟨0,1,.positive⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 3, p 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 9, .exposeCycle
    5], .fixed 6 [.cycle 13, .exposeCycle 2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 11, .braid 1 1
    1], .fixed 6 [.cycle 2, .exposeCycle 4], .fixed 6 [.cycle 11, .exposeCycle 4], .fixed 6 [.cycle 2, .exposeCycle
    2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 1, .braid 0 0 8], .trim 1 false]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 4, p 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, m 2, m 4, m 3, p 5, m 4, p 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 4, p 3, p 5, m 4, m 3, p 5], .artin [.fixed 6 [.cycle 3, .braid 0 0 0],
    .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9], .trim 1 true]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, m 4, p 3, p 5, m 4, p 3, p 5],
  [p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, m 4, p 3, p 5, m 4, p 3, p 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [2314, 2330, 2346, 2378, 2410, 2426, 2442, 2458, 2490, 2522, 2538, 2554, 2826, 2858, 2874, 2906, 2922,
   2938, 2970, 2986, 3002, 3018, 3034, 3050, 3066, 6426, 6442, 6458, 6474, 6490, 6506, 6522, 6538, 6554,
   6570, 6586, 6602, 6618, 6634, 6650, 6922, 6938, 6954, 6970, 6986, 7002, 7018, 7034, 7050, 7066, 7082,
   7098, 7114, 7130, 7146, 7162, 9226, 9242, 9258, 9274, 9290, 9306, 9322, 9338, 9354, 9370, 9386, 9402,
   9418, 9434, 9450, 9466, 9738, 9754, 9770, 9786, 9802, 9818, 9834, 9850, 9866, 9882, 9898, 9914, 9930,
   9946, 9962, 9978, 13322, 13338, 13354, 13370, 13386, 13402, 13418, 13434, 13450, 13466, 13482, 13498,
   13514, 13530, 13546, 13562, 13834, 13850, 13866, 13882, 13898, 13914, 13930, 13946, 13962, 13978,
   13994, 14010, 14026, 14042, 14058, 14074]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order20
