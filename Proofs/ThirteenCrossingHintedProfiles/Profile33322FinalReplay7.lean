import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def final33322_7 : ShorteningTable 5 :=
  [([m 4, m 2, p 3, m 4, m 1, p 2, p 3, p 2, m 1, p 0, m 1, p 0, p 0],
    [.fixed 5 [.cycle 7], .fixed 5 [.cycle 2,.insert 2 .negative,.cycle 13], .fixed 5 [.cycle
      3,.exposeCycle 1,.cycle 14], .fixed 5 [.cycle 12], .fixed 5 [.cycle 4,.cycle 2,.insert 2
      .negative,.cycle 15], .fixed 5 [.cycle 13], .fixed 5 [.cycle 7,.exposeCycle 1,.cycle 16],
      .fixed 5 [.cycle 10], .fixed 5 [.cycle 8,.exposeCycle 1,.cycle 16], .fixed 5 [.cycle 9], .fixed
      5 [.cycle 9,.exposeCycle 1,.cycle 16], .fixed 5 [.cycle 8], .fixed 5 [.cycle 10,.cancel 0 0],
      .fixed 5 [.cycle 2,.cycle 2,.insert 1 .positive,.cycle 15,.braid 0 0 0], .fixed 5 [.cycle
      17,.insert 0 .negative,.cycle 2,.cycle 18,.insert 1 .negative,.cycle 3,.cycle 19,.insert 2
      .negative,.cycle 4,.cycle 20,.insert 3 .negative,.cycle 5,.cycle 21,.insert 4 .negative,.cycle
      6,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.exposeCycle 1,.cycle
      26,.cycle 5,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 24,.braid 0 0 0,.cycle 3,.cycle
      20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle
      22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle 19,.exposeCycle
      1,.cycle 26,.cycle 8,.cycle 20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 21,.exposeCycle
      1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 18,.cancel 0 0,.cycle 7,.cycle
      18,.insert 0 .negative,.cycle 9,.cycle 19,.insert 1 .negative,.cycle 10,.cycle 20,.insert 2
      .negative,.cycle 11,.cycle 21,.insert 3 .negative,.cycle 12,.cycle 22,.insert 4
      .negative,.cycle 13,.cycle 17,.cancel 0 0,.cycle 16,.cycle 17,.insert 0 .negative,.cycle
      18,.cycle 18,.insert 1 .negative,.cycle 19,.cycle 19,.insert 2 .negative,.cycle 20,.cycle
      20,.insert 3 .negative,.cycle 21,.cycle 21,.insert 4 .negative,.cycle 22,.cycle 16,.exposeCycle
      1,.cycle 42,.cycle 27,.cycle 17,.braid 0 0 0,.cycle 26,.cycle 19,.exposeCycle 1,.cycle
      42,.cycle 24,.cycle 20,.exposeCycle 1,.cycle 42,.cycle 23,.cycle 15,.braid 0 0 0,.cycle
      28,.cycle 17,.exposeCycle 1,.cycle 42,.cycle 26,.cycle 18,.exposeCycle 1,.cycle 42,.cycle
      25,.cycle 19,.exposeCycle 1,.cycle 42,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 42,.cycle
      29,.cycle 15,.braid 0 0 0,.cycle 28,.cycle 17,.exposeCycle 1,.cycle 42,.cycle 26,.cycle
      18,.exposeCycle 1,.cycle 42,.cycle 25,.cycle 13,.cancel 0 0,.cycle 28,.cycle 13,.insert 0
      .negative,.cycle 30,.cycle 14,.insert 1 .negative,.cycle 31,.cycle 15,.insert 2
      .negative,.cycle 32,.cycle 16,.insert 3 .negative,.cycle 33,.cycle 17,.insert 4
      .negative,.cycle 34,.cycle 12,.exposeCycle 1,.cycle 50,.cycle 39,.cycle 13,.braid 0 0 0,.cycle
      38,.cycle 15,.exposeCycle 1,.cycle 50,.cycle 36,.cycle 16,.exposeCycle 1,.cycle 50,.cycle
      35,.cycle 11,.braid 0 0 0,.cycle 40,.cycle 13,.exposeCycle 1,.cycle 50,.cycle 38,.cycle
      14,.exposeCycle 1,.cycle 50,.cycle 37,.cycle 15,.exposeCycle 1,.cycle 50,.cycle 36,.cycle
      10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle 11,.braid 0 0 0,.cycle 40,.cycle 13,.exposeCycle
      1,.cycle 50,.cycle 38,.cycle 14,.exposeCycle 1,.cycle 50,.cycle 37,.cycle 9,.exposeCycle
      1,.cycle 50,.cycle 42,.cycle 10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle 11,.braid 0 0
      0,.cycle 40,.cycle 13,.exposeCycle 1,.cycle 50,.cycle 38,.cycle 8,.braid 0 0 0,.cycle 43,.cycle
      10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle 11,.exposeCycle 1,.cycle 50,.cycle 40,.cycle
      12,.exposeCycle 1,.cycle 50,.cycle 39,.cycle 7,.exposeCycle 1,.cycle 50,.cycle 44,.cycle
      8,.braid 0 0 0,.cycle 43,.cycle 10,.exposeCycle 1,.cycle 50,.cycle 41,.cycle 11,.exposeCycle
      1,.cycle 50,.cycle 40,.cycle 6,.braid 0 0 0,.cycle 45,.cycle 8,.exposeCycle 1,.cycle 50,.cycle
      43,.cycle 9,.exposeCycle 1,.cycle 50,.cycle 42,.cycle 10,.exposeCycle 1,.cycle 50,.cycle
      41,.cycle 5,.exposeCycle 1,.cycle 50,.cycle 46,.cycle 6,.braid 0 0 0,.cycle 45,.cycle
      8,.exposeCycle 1,.cycle 50,.cycle 43,.cycle 9,.exposeCycle 1,.cycle 50,.cycle 42,.cycle
      4,.cancel 0 0,.cycle 45,.cycle 3,.cancel 0 0,.cycle 44,.cycle 2,.cancel 0 0,.cycle 43,.cycle
      1,.cancel 0 0,.cycle 42,.cancel 0 0,.cycle 41,.insert 0 .negative,.cycle 2,.cycle 42,.insert 1
      .negative,.cycle 3,.cycle 43,.insert 2 .negative,.cycle 4,.cycle 44,.insert 3 .negative,.cycle
      5,.cycle 45,.insert 4 .negative,.cycle 6,.cycle 46,.cycle 45,.exposeCycle 1,.cycle 50,.cycle
      6,.cycle 46,.exposeCycle 1,.cycle 50,.cycle 5,.cycle 47,.braid 0 0 0,.cycle 4,.cycle
      49,.exposeCycle 1,.cycle 50,.cycle 2,.cycle 44,.exposeCycle 1,.cycle 50,.cycle 7,.cycle
      45,.braid 0 0 0,.cycle 6,.cycle 47,.exposeCycle 1,.cycle 50,.cycle 4,.cycle 48,.exposeCycle
      1,.cycle 50,.cycle 3,.cycle 43,.exposeCycle 1,.cycle 50,.cycle 8,.cycle 44,.exposeCycle
      1,.cycle 50,.cycle 7,.cycle 45,.braid 0 0 0,.cycle 6,.cycle 47,.exposeCycle 1,.cycle 50,.cycle
      4,.cycle 37,.braid 0 0 0,.cycle 14,.cycle 39,.exposeCycle 1,.cycle 50,.cycle 12,.cycle
      40,.exposeCycle 1,.cycle 50,.cycle 11,.cycle 41,.exposeCycle 1,.cycle 50,.cycle 10,.cycle
      36,.exposeCycle 1,.cycle 50,.cycle 15,.cycle 35,.exposeCycle 1,.cycle 50,.cycle 16,.cycle
      34,.exposeCycle 1,.cycle 50,.cycle 17,.cycle 37,.braid 0 0 0,.cycle 14,.cycle 39,.exposeCycle
      1,.cycle 50,.cycle 12,.cycle 40,.exposeCycle 1,.cycle 50,.cycle 11,.cycle 36,.exposeCycle
      1,.cycle 50,.cycle 15,.cycle 35,.exposeCycle 1,.cycle 50,.cycle 16,.cycle 37,.braid 0 0
      0,.cycle 14,.cycle 39,.exposeCycle 1,.cycle 50,.cycle 12,.cycle 36,.exposeCycle 1,.cycle
      50,.cycle 15,.cycle 37,.braid 0 0 0,.cycle 14,.cycle 42,.cancel 0 0,.cycle 7,.cycle 41,.cancel
      0 0,.cycle 6,.cycle 40,.cancel 0 0,.cycle 5,.cycle 39,.cancel 0 0,.cycle 4,.cycle 38,.cancel 0
      0,.cycle 3,.cycle 38,.insert 4 .negative,.cycle 5,.cycle 28,.braid 0 0 0,.cycle 15,.cycle
      30,.exposeCycle 1,.cycle 42,.cycle 13,.cycle 31,.exposeCycle 1,.cycle 42,.cycle 12,.cycle
      32,.exposeCycle 1,.cycle 42,.cycle 11,.cycle 27,.exposeCycle 1,.cycle 42,.cycle 16,.cycle
      26,.exposeCycle 1,.cycle 42,.cycle 17,.cycle 25,.exposeCycle 1,.cycle 42,.cycle 18,.cycle
      28,.braid 0 0 0,.cycle 15,.cycle 30,.exposeCycle 1,.cycle 42,.cycle 13,.cycle 31,.exposeCycle
      1,.cycle 42,.cycle 12,.cycle 27,.exposeCycle 1,.cycle 42,.cycle 16,.cycle 26,.exposeCycle
      1,.cycle 42,.cycle 17,.cycle 28,.braid 0 0 0,.cycle 15,.cycle 30,.exposeCycle 1,.cycle
      42,.cycle 13,.cycle 27,.exposeCycle 1,.cycle 42,.cycle 16,.cycle 28,.braid 0 0 0,.cycle
      15,.cycle 33,.cancel 0 0,.cycle 8,.cycle 32,.cancel 0 0,.cycle 7,.cycle 31,.cancel 0 0,.cycle
      6,.cycle 30,.cancel 0 0,.cycle 5,.cycle 29,.cancel 0 0,.cycle 4,.cycle 29,.insert 4
      .negative,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 13,.cycle 24,.cancel 0 0,.cycle 9,.cycle
      24,.insert 2 .negative,.cycle 11,.cycle 25,.insert 3 .negative,.cycle 12,.cycle 26,.insert 4
      .negative,.cycle 13,.cycle 16,.braid 0 0 0,.cycle 23,.cycle 18,.exposeCycle 1,.cycle 38,.cycle
      21,.cycle 19,.exposeCycle 1,.cycle 38,.cycle 20,.cycle 20,.exposeCycle 1,.cycle 38,.cycle
      19,.cycle 15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 38,.cycle
      25,.cycle 13,.exposeCycle 1,.cycle 38,.cycle 26,.cycle 16,.braid 0 0 0,.cycle 23,.cycle
      18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 19,.exposeCycle 1,.cycle 38,.cycle 20,.cycle
      15,.exposeCycle 1,.cycle 38,.cycle 24,.cycle 14,.exposeCycle 1,.cycle 38,.cycle 25,.cycle
      16,.braid 0 0 0,.cycle 23,.cycle 18,.exposeCycle 1,.cycle 38,.cycle 21,.cycle 15,.exposeCycle
      1,.cycle 38,.cycle 24,.cycle 16,.braid 0 0 0,.cycle 23,.cycle 21,.cancel 0 0,.cycle 16,.cycle
      20,.cancel 0 0,.cycle 15,.cycle 19,.cancel 0 0,.cycle 14,.cycle 18,.cancel 0 0,.cycle 13,.cycle
      17,.cancel 0 0,.cycle 12,.cycle 17,.insert 4 .negative,.cycle 14,.cycle 10,.braid 0 0 0,.cycle
      21,.cycle 12,.cancel 0 0,.cycle 17,.cycle 12,.insert 2 .negative,.cycle 19,.cycle 13,.insert 3
      .negative,.cycle 20,.cycle 14,.insert 4 .negative,.cycle 21,.cycle 9,.exposeCycle 1,.cycle
      34,.cycle 26,.cycle 10,.braid 0 0 0,.cycle 25,.cycle 12,.exposeCycle 1,.cycle 34,.cycle
      23,.cycle 13,.exposeCycle 1,.cycle 34,.cycle 22,.cycle 9,.insert 1 .negative,.cycle 28,.cycle
      10,.insert 2 .negative,.cycle 29,.cycle 11,.insert 3 .negative,.cycle 30,.cycle 12,.insert 4
      .negative,.cycle 31,.cycle 5,.braid 0 0 0,.cycle 38,.cycle 7,.cancel 0 0,.cycle 34,.cycle
      6,.cancel 0 0,.cycle 33,.cycle 6,.insert 1 .negative,.cycle 35,.cycle 7,.insert 2
      .negative,.cycle 36,.cycle 8,.insert 3 .negative,.cycle 37,.cycle 9,.insert 4 .negative,.cycle
      38,.cycle 4,.cancel 0 0,.cycle 41,.cycle 3,.cancel 0 0,.cycle 40,.cycle 2,.cancel 0 0,.cycle
      39,.cycle 1,.cancel 0 0,.cycle 38,.cancel 0 0,.cycle 7,.cycle 5], .trim 36 true, .fixed 4
      [.cycle 4,.cycle 31,.cancel 0 0,.cycle 3,.cycle 30,.cancel 0 0,.cycle 2,.cycle 29,.cancel 0
      0,.cycle 1,.cycle 28,.cancel 0 0,.cycle 28,.insert 3 .positive,.cycle 2,.cycle 29,.insert 2
      .positive,.cycle 3,.cycle 30,.insert 1 .positive,.cycle 4,.cycle 31,.insert 0 .positive,.cycle
      5,.cycle 32,.cycle 31,.cancel 0 0,.cycle 3,.cycle 30,.cancel 0 0,.cycle 2,.cycle 29,.cancel 0
      0,.cycle 1,.cycle 24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle
      27,.exposeCycle 1,.cycle 29,.cycle 3,.cycle 23,.exposeCycle 1,.cycle 29,.cycle 7,.cycle
      24,.exposeCycle 1,.cycle 29,.cycle 6,.cycle 25,.braid 0 0 0,.cycle 5,.cycle 22,.exposeCycle
      1,.cycle 29,.cycle 8,.cycle 23,.braid 0 0 0,.cycle 7,.cycle 25,.exposeCycle 1,.cycle 29,.cycle
      5,.cycle 22,.insert 2 .positive,.cycle 10,.cycle 23,.insert 1 .positive,.cycle 11,.cycle
      24,.insert 0 .positive,.cycle 12,.cycle 27,.braid 0 0 0,.cycle 9,.cycle 29,.exposeCycle
      1,.cycle 35,.cycle 7,.cycle 26,.exposeCycle 1,.cycle 35,.cycle 10,.cycle 27,.braid 0 0 0,.cycle
      9,.cycle 30,.exposeCycle 1,.cycle 35,.cycle 6,.cycle 29,.exposeCycle 1,.cycle 35,.cycle
      7,.cycle 25,.exposeCycle 1,.cycle 35,.cycle 11,.cycle 26,.exposeCycle 1,.cycle 35,.cycle
      10,.cycle 27,.braid 0 0 0,.cycle 9,.cycle 21,.insert 2 .positive,.cycle 17,.cycle 22,.insert 1
      .positive,.cycle 18,.cycle 23,.insert 0 .positive,.cycle 19,.cycle 26,.braid 0 0 0,.cycle
      16,.cycle 28,.exposeCycle 1,.cycle 41,.cycle 14,.cycle 25,.exposeCycle 1,.cycle 41,.cycle
      17,.cycle 26,.braid 0 0 0,.cycle 16,.cycle 29,.exposeCycle 1,.cycle 41,.cycle 13,.cycle
      28,.exposeCycle 1,.cycle 41,.cycle 14,.cycle 24,.exposeCycle 1,.cycle 41,.cycle 18,.cycle
      25,.exposeCycle 1,.cycle 41,.cycle 17,.cycle 26,.braid 0 0 0,.cycle 16,.cycle 19,.cancel 0
      0,.cycle 21,.cycle 18,.cancel 0 0,.cycle 20,.cycle 17,.cancel 0 0,.cycle 19,.cycle 16,.cancel 0
      0,.cycle 18,.cycle 16,.insert 0 .positive,.cycle 20,.cycle 13,.insert 2 .positive,.cycle
      25,.cycle 14,.insert 1 .positive,.cycle 26,.cycle 15,.insert 0 .positive,.cycle 27,.cycle
      18,.braid 0 0 0,.cycle 24,.cycle 20,.exposeCycle 1,.cycle 41,.cycle 22,.cycle 17,.exposeCycle
      1,.cycle 41,.cycle 25,.cycle 18,.braid 0 0 0,.cycle 24,.cycle 21,.exposeCycle 1,.cycle
      41,.cycle 21,.cycle 20,.exposeCycle 1,.cycle 41,.cycle 22,.cycle 16,.exposeCycle 1,.cycle
      41,.cycle 26,.cycle 17,.exposeCycle 1,.cycle 41,.cycle 25,.cycle 18,.braid 0 0 0,.cycle
      24,.cycle 11,.cancel 0 0,.cycle 29,.cycle 10,.cancel 0 0,.cycle 28,.cycle 9,.cancel 0 0,.cycle
      27,.cycle 8,.cancel 0 0,.cycle 26,.cycle 8,.insert 0 .positive,.cycle 28,.cycle 4,.exposeCycle
      1,.cycle 35,.cycle 32,.cycle 5,.exposeCycle 1,.cycle 35,.cycle 31,.cycle 6,.braid 0 0 0,.cycle
      30,.cycle 3,.cancel 0 0,.cycle 31,.cycle 2,.cancel 0 0,.cycle 30,.cycle 1,.cancel 0 0,.cycle
      29,.cancel 0 0,.cycle 28,.insert 3 .positive,.cycle 2,.cycle 29,.insert 2 .positive,.cycle
      3,.cycle 30,.insert 1 .positive,.cycle 4,.cycle 31,.insert 0 .positive,.cycle 5,.cycle
      32,.cycle 31,.exposeCycle 1,.cycle 35,.cycle 5,.cycle 32,.exposeCycle 1,.cycle 35,.cycle
      4,.cycle 33,.braid 0 0 0,.cycle 3,.cycle 30,.braid 0 0 0,.cycle 6,.cycle 32,.exposeCycle
      1,.cycle 35,.cycle 4,.cycle 33,.exposeCycle 1,.cycle 35,.cycle 3,.cycle 29,.exposeCycle
      1,.cycle 35,.cycle 7,.cycle 30,.braid 0 0 0,.cycle 6,.cycle 32,.exposeCycle 1,.cycle 35,.cycle
      4,.cycle 28,.braid 0 0 0,.cycle 8,.cycle 30,.exposeCycle 1,.cycle 35,.cycle 6,.cycle
      31,.exposeCycle 1,.cycle 35,.cycle 5,.cycle 27,.cancel 0 0,.cycle 7,.cycle 26,.cancel 0
      0,.cycle 6,.cycle 25,.cancel 0 0,.cycle 5,.cycle 20,.cancel 0 0,.cycle 8,.cycle 19,.cancel 0
      0,.cycle 7,.cycle 18,.cancel 0 0,.cycle 6,.cycle 13,.exposeCycle 1,.cycle 23,.cycle 11,.cycle
      14,.exposeCycle 1,.cycle 23,.cycle 10,.cycle 15,.braid 0 0 0,.cycle 9,.cycle 12,.cancel 0
      0,.cycle 10,.cycle 11,.cancel 0 0,.cycle 9,.cycle 10,.cancel 0 0,.cycle 8,.cycle 5,.exposeCycle
      1,.cycle 17,.cycle 13,.cycle 6,.exposeCycle 1,.cycle 17,.cycle 12,.cycle 7,.braid 0 0 0,.cycle
      11,.cycle 4,.exposeCycle 1,.cycle 17,.cycle 14,.cycle 5,.braid 0 0 0,.cycle 13,.cycle
      7,.exposeCycle 1,.cycle 17,.cycle 11,.cycle 3,.cancel 0 0,.cycle 13,.cycle 2,.cancel 0 0,.cycle
      12,.cycle 1,.cancel 0 0,.cycle 11,.cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem final33322_7_checked : checkDetectionReplayTable final33322_7 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
