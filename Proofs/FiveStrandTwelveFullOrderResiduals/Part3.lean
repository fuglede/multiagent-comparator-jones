import Proofs.FiveStrandTwelveFullOrderResiduals.Replay

namespace Jones.FiveStrandTwelve.FullOrder

private def residual0 : LongReplay :=
  ([1, -2, 1, -2, -2, -1, -3, 4, -3, 2, 4, 3], [
    .fixed 4 [
      .cycle 2, .insert 1 .negative
    ],
    .fixed 4 [
      .cycle 1, .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 1, .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 2, .cancel 0 0
    ],
    .flype 9 2 9 true,
    .fixed 4 [
      .cycle 11, .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 10, .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 2, .cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual0_checked : acceptsLong residual0 = true := by decide +kernel

private def residual4 : LongReplay :=
  ([1, 1, 2, 3, -4, 3, -2, -2, 1, -2, 3, -4], [
    .flype 0 2 8 true,
    .fixed 4 [
      .cycle 9, .insert 0 .positive
    ],
    .fixed 4 [
      .cycle 1, .braid 0 0 2
    ],
    .flype 11 3 4 true,
    .fixed 4 [
      .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 13, .cancel 0 0
    ],
    .fixed 4 [
      .cycle 4, .braid 0 0 1
    ],
    .fixed 4 [
      .cycle 2, .braid 0 0 0
    ],
    .flype 2 2 10 false,
    .fixed 4 [
      .cycle 10, .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 2, .cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual4_checked : acceptsLong residual4 = true := by decide +kernel

private def residual11 : LongReplay :=
  ([1, 1, -3, -2, -4, 3, -4, 3, 3, -2, 1, -2], [
    .fixed 4 [
      .cycle 1,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 7,.cycle 2,.insert 2 .negative,.cycle 12
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 2 .negative,.cycle 14
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 1,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 1 .positive,.cycle 14,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 1 .positive,.cycle 16,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 18,.insert 3 .positive,.cycle 2,.cycle 19,.insert 2 .positive,.cycle 3,.cycle 20,.insert 1
      .positive,.cycle 4,.cycle 21,.insert 0 .positive,.cycle 5,.cycle 22,.cycle 21,.cancel 0 0,.cycle
      3,.cycle 24,.insert 3 .positive,.cycle 2,.cycle 25,.insert 2 .positive,.cycle 3,.cycle 26,.insert 1
      .positive,.cycle 4,.cycle 27,.insert 0 .positive,.cycle 5,.cycle 23,.exposeCycle 1,.cycle 31,.cycle
      9,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 25,.braid 0 0 0,.cycle 7,.cycle 22,.exposeCycle
      1,.cycle 31,.cycle 10,.cycle 23,.braid 0 0 0,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 31,.cycle
      7,.cycle 21,.braid 0 0 0,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle
      24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 19,.exposeCycle
      1,.cycle 31,.cycle 13,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 20,.braid 0 0 0,.cycle
      12,.cycle 18,.braid 0 0 0,.cycle 14,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle
      22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 20,.exposeCycle 1,.cycle 31,.cycle 12,.cycle
      21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 17,.cancel 0 0,.cycle 13,.cycle 20,.insert 3
      .positive,.cycle 12,.cycle 21,.insert 2 .positive,.cycle 13,.cycle 22,.insert 1 .positive,.cycle
      14,.cycle 23,.insert 0 .positive,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 37,.cycle 19,.cycle
      20,.exposeCycle 1,.cycle 37,.cycle 18,.cycle 21,.braid 0 0 0,.cycle 17,.cycle 18,.exposeCycle
      1,.cycle 37,.cycle 20,.cycle 19,.braid 0 0 0,.cycle 19,.cycle 21,.exposeCycle 1,.cycle 37,.cycle
      17,.cycle 17,.braid 0 0 0,.cycle 21,.cycle 19,.exposeCycle 1,.cycle 37,.cycle 19,.cycle
      20,.exposeCycle 1,.cycle 37,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle
      17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle 18,.braid 0 0 0,.cycle 20,.cycle 15,.exposeCycle
      1,.cycle 37,.cycle 23,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle 17,.braid 0 0 0,.cycle
      21,.cycle 14,.braid 0 0 0,.cycle 24,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle
      16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle 14,.braid 0 0 0,.cycle 24,.cycle 12,.braid 0 0 0,.cycle
      26,.cycle 17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle
      14,.exposeCycle 1,.cycle 37,.cycle 24,.cycle 15,.exposeCycle 1,.cycle 37,.cycle 23,.cycle
      11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 13,.braid
      0 0 0,.cycle 25,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle
      12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 8,.braid 0 0 0,.cycle
      30,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle
      10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle 11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle
      7,.exposeCycle 1,.cycle 37,.cycle 31,.cycle 8,.braid 0 0 0,.cycle 30,.cycle 10,.exposeCycle 1,.cycle
      37,.cycle 28,.cycle 6,.braid 0 0 0,.cycle 32,.cycle 5,.exposeCycle 1,.cycle 37,.cycle 33,.cycle
      8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle 6,.braid 0 0 0,.cycle 32,.cycle 4,.braid 0 0 0,.cycle
      34,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle 8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle
      6,.exposeCycle 1,.cycle 37,.cycle 32,.cycle 7,.exposeCycle 1,.cycle 37,.cycle 31,.cycle 3,.cancel 0
      0,.cycle 33,.cycle 2,.cancel 0 0,.cycle 32,.cycle 1,.cancel 0 0,.cycle 31,.cancel 0 0,.cycle
      30,.insert 3 .positive,.cycle 2,.cycle 31,.insert 2 .positive,.cycle 3,.cycle 32,.insert 1
      .positive,.cycle 4,.cycle 33,.insert 0 .positive,.cycle 5,.cycle 34,.cycle 33,.cancel 0 0,.cycle
      3,.cycle 32,.cancel 0 0,.cycle 2,.cycle 31,.cancel 0 0,.cycle 1,.cycle 30,.cancel 0 0,.cycle
      30,.insert 0 .positive,.cycle 2,.cycle 26,.cancel 0 0,.cycle 4,.cycle 29,.insert 2 .positive,.cycle
      3,.cycle 30,.insert 1 .positive,.cycle 4,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle
      26,.braid 0 0 0,.cycle 8,.cycle 28,.braid 0 0 0,.cycle 6,.cycle 27,.exposeCycle 1,.cycle 33,.cycle
      7,.cycle 23,.cancel 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle 8,.cycle 21,.cancel 0 0,.cycle
      7,.cycle 20,.cancel 0 0,.cycle 6,.cycle 20,.insert 0 .positive,.cycle 8,.cycle 16,.exposeCycle
      1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0 0,.cycle 11,.cycle 19,.exposeCycle 1,.cycle 27,.cycle
      9,.cycle 15,.exposeCycle 1,.cycle 27,.cycle 13,.cycle 16,.braid 0 0 0,.cycle 12,.cycle
      18,.exposeCycle 1,.cycle 27,.cycle 10,.cycle 14,.cancel 0 0,.cycle 12,.cycle 13,.cancel 0 0,.cycle
      11,.cycle 15,.insert 2 .positive,.cycle 11,.cycle 16,.insert 1 .positive,.cycle 12,.cycle 17,.insert
      0 .positive,.cycle 13,.cycle 14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 15,.braid 0 0 0,.cycle
      15,.cycle 13,.braid 0 0 0,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 29,.cycle 15,.cycle
      11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 12,.braid 0 0 0,.cycle 18,.cycle 14,.exposeCycle
      1,.cycle 29,.cycle 16,.cycle 10,.cancel 0 0,.cycle 18,.cycle 9,.cancel 0 0,.cycle 17,.cycle
      11,.insert 2 .positive,.cycle 17,.cycle 12,.insert 1 .positive,.cycle 18,.cycle 13,.insert 0
      .positive,.cycle 19,.cycle 10,.exposeCycle 1,.cycle 31,.cycle 22,.cycle 11,.braid 0 0 0,.cycle
      21,.cycle 9,.braid 0 0 0,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 31,.cycle 21,.cycle 7,.braid 0 0
      0,.cycle 25,.cycle 9,.exposeCycle 1,.cycle 31,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 31,.cycle
      22,.cycle 6,.cancel 0 0,.cycle 24,.cycle 9,.insert 2 .positive,.cycle 23,.cycle 10,.insert 1
      .positive,.cycle 24,.cycle 8,.exposeCycle 1,.cycle 33,.cycle 26,.cycle 6,.braid 0 0 0,.cycle
      28,.cycle 8,.braid 0 0 0,.cycle 26,.cycle 7,.exposeCycle 1,.cycle 33,.cycle 27,.cycle 3,.cancel 0
      0,.cycle 29,.cycle 2,.cancel 0 0,.cycle 28,.cycle 1,.cancel 0 0,.cycle 27,.cancel 0 0,.cycle
      5,.cycle 1
    ],
    .trim 25 false,
    .fixed 3 [
      .cycle 25,.insert 2 .positive,.cycle 2,.cycle 26,.insert 1 .positive,.cycle 3,.cycle 27,.insert 0
      .positive,.cycle 4,.cycle 28,.cycle 27,.cancel 0 0,.cycle 2,.cycle 26,.cancel 0 0,.cycle 1,.cycle
      22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 23,.braid 0 0 0,.cycle 4,.cycle 21,.cancel 0 0,.cycle
      4,.cycle 20,.cancel 0 0,.cycle 3,.cycle 16,.exposeCycle 1,.cycle 22,.cycle 7,.cycle 17,.braid 0 0
      0,.cycle 6,.cycle 19,.insert 2 .positive,.cycle 6,.cycle 20,.insert 1 .positive,.cycle 7,.cycle
      18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 16,.braid 0 0 0,.cycle 11,.cycle 18,.braid 0 0 0,.cycle
      9,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle 18,.insert 2 .positive,.cycle 11,.cycle
      19,.insert 1 .positive,.cycle 12,.cycle 17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 15,.braid 0 0
      0,.cycle 16,.cycle 17,.braid 0 0 0,.cycle 14,.cycle 16,.exposeCycle 1,.cycle 30,.cycle 15,.cycle
      13,.cancel 0 0,.cycle 16,.cycle 12,.cancel 0 0,.cycle 15,.cycle 11,.cancel 0 0,.cycle 14,.cycle
      11,.insert 0 .positive,.cycle 16,.cycle 12,.insert 2 .positive,.cycle 17,.cycle 13,.insert 1
      .positive,.cycle 18,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 9,.braid 0 0 0,.cycle
      22,.cycle 11,.braid 0 0 0,.cycle 20,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 7,.cancel 0
      0,.cycle 22,.cycle 6,.cancel 0 0,.cycle 21,.cycle 5,.cancel 0 0,.cycle 20,.cycle 5,.insert 0
      .positive,.cycle 22,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0 0,.cycle
      21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle 3,.cycle 23,.insert 0
      .positive,.cycle 4,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 24,.braid 0 0
      0,.cycle 3,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle
      21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 20,.braid 0 0 0,.cycle
      7,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 19,.cancel 0 0,.cycle 6,.cycle 18,.cancel 0
      0,.cycle 5,.cycle 14,.cancel 0 0,.cycle 7,.cycle 13,.cancel 0 0,.cycle 6,.cycle 9,.exposeCycle
      1,.cycle 18,.cycle 10,.cycle 10,.braid 0 0 0,.cycle 9,.cycle 8,.cancel 0 0,.cycle 9,.cycle 7,.cancel
      0 0,.cycle 8,.cycle 3,.exposeCycle 1,.cycle 14,.cycle 12,.cycle 4,.braid 0 0 0,.cycle 11,.cycle
      2,.cancel 0 0,.cycle 11,.cycle 1,.cancel 0 0,.cycle 10,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual11_checked : acceptsLong residual11 = true := by decide +kernel

private def residual14 : LongReplay :=
  ([1, 1, -2, 3, -4, 3, 3, -2, 1, -2, -3, -4], [
    .fixed 4 [
      .cycle 6,.cycle 2,.insert 2 .negative,.cycle 12
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 2 .negative,.cycle 14
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 3,.cycle 2,.insert 1 .positive,.cycle 14,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 1 .positive,.cycle 16,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 18,.insert 3 .positive,.cycle 2,.cycle 19,.insert 2 .positive,.cycle 3,.cycle 20,.insert 1
      .positive,.cycle 4,.cycle 21,.insert 0 .positive,.cycle 5,.cycle 22,.cycle 21,.cancel 0 0,.cycle
      3,.cycle 24,.insert 3 .positive,.cycle 2,.cycle 25,.insert 2 .positive,.cycle 3,.cycle 26,.insert 1
      .positive,.cycle 4,.cycle 27,.insert 0 .positive,.cycle 5,.cycle 23,.exposeCycle 1,.cycle 31,.cycle
      9,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 25,.braid 0 0 0,.cycle 7,.cycle 22,.exposeCycle
      1,.cycle 31,.cycle 10,.cycle 23,.braid 0 0 0,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 31,.cycle
      7,.cycle 21,.braid 0 0 0,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle
      24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 19,.exposeCycle
      1,.cycle 31,.cycle 13,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 20,.braid 0 0 0,.cycle
      12,.cycle 18,.braid 0 0 0,.cycle 14,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle
      22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 20,.exposeCycle 1,.cycle 31,.cycle 12,.cycle
      21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 17,.exposeCycle 1,.cycle 31,.cycle 15,.cycle
      18,.exposeCycle 1,.cycle 31,.cycle 14,.cycle 19,.braid 0 0 0,.cycle 13,.cycle 16,.exposeCycle
      1,.cycle 31,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 31,.cycle 15,.cycle 18,.braid 0 0 0,.cycle
      14,.cycle 15,.cancel 0 0,.cycle 15,.cycle 18,.insert 3 .positive,.cycle 14,.cycle 19,.insert 2
      .positive,.cycle 15,.cycle 20,.insert 1 .positive,.cycle 16,.cycle 21,.insert 0 .positive,.cycle
      17,.cycle 17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle 18,.exposeCycle 1,.cycle 37,.cycle 20,.cycle
      19,.braid 0 0 0,.cycle 19,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle 17,.braid 0 0 0,.cycle
      21,.cycle 19,.exposeCycle 1,.cycle 37,.cycle 19,.cycle 15,.braid 0 0 0,.cycle 23,.cycle
      17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle 18,.exposeCycle 1,.cycle 37,.cycle 20,.cycle 14,.braid
      0 0 0,.cycle 24,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle 16,.exposeCycle 1,.cycle
      37,.cycle 22,.cycle 14,.braid 0 0 0,.cycle 24,.cycle 12,.braid 0 0 0,.cycle 26,.cycle
      17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle
      14,.exposeCycle 1,.cycle 37,.cycle 24,.cycle 15,.exposeCycle 1,.cycle 37,.cycle 23,.cycle
      11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 13,.braid
      0 0 0,.cycle 25,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle
      12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 8,.braid 0 0 0,.cycle
      30,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle
      10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle 11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle
      7,.exposeCycle 1,.cycle 37,.cycle 31,.cycle 8,.braid 0 0 0,.cycle 30,.cycle 10,.exposeCycle 1,.cycle
      37,.cycle 28,.cycle 6,.braid 0 0 0,.cycle 32,.cycle 5,.exposeCycle 1,.cycle 37,.cycle 33,.cycle
      8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle 6,.braid 0 0 0,.cycle 32,.cycle 4,.braid 0 0 0,.cycle
      34,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle 8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle
      6,.exposeCycle 1,.cycle 37,.cycle 32,.cycle 7,.exposeCycle 1,.cycle 37,.cycle 31,.cycle 3,.cancel 0
      0,.cycle 33,.cycle 2,.cancel 0 0,.cycle 32,.cycle 1,.cancel 0 0,.cycle 31,.cancel 0 0,.cycle
      30,.insert 3 .positive,.cycle 2,.cycle 31,.insert 2 .positive,.cycle 3,.cycle 32,.insert 1
      .positive,.cycle 4,.cycle 33,.insert 0 .positive,.cycle 5,.cycle 34,.cycle 33,.cancel 0 0,.cycle
      3,.cycle 32,.cancel 0 0,.cycle 2,.cycle 31,.cancel 0 0,.cycle 1,.cycle 30,.cancel 0 0,.cycle
      30,.insert 0 .positive,.cycle 2,.cycle 26,.cancel 0 0,.cycle 4,.cycle 29,.insert 2 .positive,.cycle
      3,.cycle 30,.insert 1 .positive,.cycle 4,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle
      26,.braid 0 0 0,.cycle 8,.cycle 28,.braid 0 0 0,.cycle 6,.cycle 27,.exposeCycle 1,.cycle 33,.cycle
      7,.cycle 23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 24,.braid 0 0 0,.cycle 10,.cycle
      26,.exposeCycle 1,.cycle 33,.cycle 8,.cycle 22,.exposeCycle 1,.cycle 33,.cycle 12,.cycle 23,.braid 0
      0 0,.cycle 11,.cycle 25,.exposeCycle 1,.cycle 33,.cycle 9,.cycle 21,.cancel 0 0,.cycle 11,.cycle
      20,.cancel 0 0,.cycle 10,.cycle 19,.cancel 0 0,.cycle 9,.cycle 18,.cancel 0 0,.cycle 8,.cycle
      18,.insert 0 .positive,.cycle 10,.cycle 14,.cancel 0 0,.cycle 12,.cycle 13,.cancel 0 0,.cycle
      11,.cycle 15,.insert 2 .positive,.cycle 11,.cycle 16,.insert 1 .positive,.cycle 12,.cycle 17,.insert
      0 .positive,.cycle 13,.cycle 14,.exposeCycle 1,.cycle 29,.cycle 16,.cycle 15,.braid 0 0 0,.cycle
      15,.cycle 13,.braid 0 0 0,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 29,.cycle 15,.cycle
      11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 12,.braid 0 0 0,.cycle 18,.cycle 14,.exposeCycle
      1,.cycle 29,.cycle 16,.cycle 10,.cancel 0 0,.cycle 18,.cycle 9,.cancel 0 0,.cycle 17,.cycle
      11,.insert 2 .positive,.cycle 17,.cycle 12,.insert 1 .positive,.cycle 18,.cycle 13,.insert 0
      .positive,.cycle 19,.cycle 10,.exposeCycle 1,.cycle 31,.cycle 22,.cycle 11,.braid 0 0 0,.cycle
      21,.cycle 9,.braid 0 0 0,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 31,.cycle 21,.cycle 7,.braid 0 0
      0,.cycle 25,.cycle 9,.exposeCycle 1,.cycle 31,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 31,.cycle
      22,.cycle 6,.cancel 0 0,.cycle 24,.cycle 9,.insert 2 .positive,.cycle 23,.cycle 10,.insert 1
      .positive,.cycle 24,.cycle 8,.exposeCycle 1,.cycle 33,.cycle 26,.cycle 6,.braid 0 0 0,.cycle
      28,.cycle 8,.braid 0 0 0,.cycle 26,.cycle 7,.exposeCycle 1,.cycle 33,.cycle 27,.cycle 3,.cancel 0
      0,.cycle 29,.cycle 2,.cancel 0 0,.cycle 28,.cycle 1,.cancel 0 0,.cycle 27,.cancel 0 0,.cycle
      5,.cycle 1
    ],
    .trim 25 false,
    .fixed 3 [
      .cycle 25,.insert 2 .positive,.cycle 2,.cycle 26,.insert 1 .positive,.cycle 3,.cycle 27,.insert 0
      .positive,.cycle 4,.cycle 28,.cycle 27,.cancel 0 0,.cycle 2,.cycle 26,.cancel 0 0,.cycle 1,.cycle
      22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 23,.braid 0 0 0,.cycle 4,.cycle 21,.cancel 0 0,.cycle
      4,.cycle 20,.cancel 0 0,.cycle 3,.cycle 20,.insert 2 .positive,.cycle 5,.cycle 21,.insert 1
      .positive,.cycle 6,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle 17,.braid 0 0 0,.cycle
      10,.cycle 19,.braid 0 0 0,.cycle 8,.cycle 18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 19,.insert 2
      .positive,.cycle 10,.cycle 20,.insert 1 .positive,.cycle 11,.cycle 18,.exposeCycle 1,.cycle
      30,.cycle 13,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 18,.braid 0 0 0,.cycle 13,.cycle
      17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 14,.exposeCycle 1,.cycle 30,.cycle 17,.cycle 15,.braid
      0 0 0,.cycle 16,.cycle 13,.cancel 0 0,.cycle 16,.cycle 12,.cancel 0 0,.cycle 15,.cycle 11,.cancel 0
      0,.cycle 14,.cycle 11,.insert 0 .positive,.cycle 16,.cycle 12,.insert 2 .positive,.cycle 17,.cycle
      13,.insert 1 .positive,.cycle 18,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 9,.braid 0 0
      0,.cycle 22,.cycle 11,.braid 0 0 0,.cycle 20,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle
      7,.cancel 0 0,.cycle 22,.cycle 6,.cancel 0 0,.cycle 21,.cycle 5,.cancel 0 0,.cycle 20,.cycle
      5,.insert 0 .positive,.cycle 22,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle
      22,.cancel 0 0,.cycle 21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle 3,.cycle
      23,.insert 0 .positive,.cycle 4,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle
      24,.braid 0 0 0,.cycle 3,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle
      3,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 20,.cancel 0
      0,.cycle 5,.cycle 19,.cancel 0 0,.cycle 4,.cycle 15,.cancel 0 0,.cycle 6,.cycle 14,.cancel 0
      0,.cycle 5,.cycle 10,.braid 0 0 0,.cycle 9,.cycle 12,.exposeCycle 1,.cycle 18,.cycle 7,.cycle
      9,.exposeCycle 1,.cycle 18,.cycle 10,.cycle 10,.braid 0 0 0,.cycle 9,.cycle 8,.cancel 0 0,.cycle
      9,.cycle 7,.cancel 0 0,.cycle 8,.cycle 3,.exposeCycle 1,.cycle 14,.cycle 12,.cycle 4,.braid 0 0
      0,.cycle 11,.cycle 2,.cancel 0 0,.cycle 11,.cycle 1,.cancel 0 0,.cycle 10,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual14_checked : acceptsLong residual14 = true := by decide +kernel

private def residual17 : LongReplay :=
  ([1, 1, -2, 1, -3, -2, -4, 3, -4, 3, 3, -2], [
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 7,.cycle 2,.insert 2 .negative,.cycle 12
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 1,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 2 .negative,.cycle 14
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 1,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 1 .positive,.cycle 14,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 1 .positive,.cycle 16,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 18,.insert 3 .positive,.cycle 2,.cycle 19,.insert 2 .positive,.cycle 3,.cycle 20,.insert 1
      .positive,.cycle 4,.cycle 21,.insert 0 .positive,.cycle 5,.cycle 22,.cycle 21,.cancel 0 0,.cycle
      3,.cycle 24,.insert 3 .positive,.cycle 2,.cycle 25,.insert 2 .positive,.cycle 3,.cycle 26,.insert 1
      .positive,.cycle 4,.cycle 27,.insert 0 .positive,.cycle 5,.cycle 23,.exposeCycle 1,.cycle 31,.cycle
      9,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 25,.braid 0 0 0,.cycle 7,.cycle 22,.exposeCycle
      1,.cycle 31,.cycle 10,.cycle 23,.braid 0 0 0,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 31,.cycle
      7,.cycle 21,.braid 0 0 0,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle
      24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 19,.exposeCycle
      1,.cycle 31,.cycle 13,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 20,.braid 0 0 0,.cycle
      12,.cycle 18,.braid 0 0 0,.cycle 14,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle
      22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 20,.exposeCycle 1,.cycle 31,.cycle 12,.cycle
      21,.exposeCycle 1,.cycle 31,.cycle 11,.cycle 17,.cancel 0 0,.cycle 13,.cycle 20,.insert 3
      .positive,.cycle 12,.cycle 21,.insert 2 .positive,.cycle 13,.cycle 22,.insert 1 .positive,.cycle
      14,.cycle 23,.insert 0 .positive,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 37,.cycle 19,.cycle
      20,.exposeCycle 1,.cycle 37,.cycle 18,.cycle 21,.braid 0 0 0,.cycle 17,.cycle 18,.exposeCycle
      1,.cycle 37,.cycle 20,.cycle 19,.braid 0 0 0,.cycle 19,.cycle 21,.exposeCycle 1,.cycle 37,.cycle
      17,.cycle 17,.braid 0 0 0,.cycle 21,.cycle 19,.exposeCycle 1,.cycle 37,.cycle 19,.cycle
      20,.exposeCycle 1,.cycle 37,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle
      17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle 18,.braid 0 0 0,.cycle 20,.cycle 15,.braid 0 0 0,.cycle
      23,.cycle 14,.exposeCycle 1,.cycle 37,.cycle 24,.cycle 17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle
      15,.braid 0 0 0,.cycle 23,.cycle 13,.braid 0 0 0,.cycle 25,.cycle 18,.exposeCycle 1,.cycle 37,.cycle
      20,.cycle 17,.exposeCycle 1,.cycle 37,.cycle 21,.cycle 15,.exposeCycle 1,.cycle 37,.cycle 23,.cycle
      16,.exposeCycle 1,.cycle 37,.cycle 22,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle
      13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle 14,.braid 0 0 0,.cycle 24,.cycle 11,.exposeCycle
      1,.cycle 37,.cycle 27,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 13,.braid 0 0 0,.cycle
      25,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle
      12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 8,.braid 0 0 0,.cycle
      30,.cycle 13,.exposeCycle 1,.cycle 37,.cycle 25,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle
      10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle 11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle
      7,.exposeCycle 1,.cycle 37,.cycle 31,.cycle 8,.braid 0 0 0,.cycle 30,.cycle 10,.exposeCycle 1,.cycle
      37,.cycle 28,.cycle 6,.braid 0 0 0,.cycle 32,.cycle 5,.exposeCycle 1,.cycle 37,.cycle 33,.cycle
      8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle 6,.braid 0 0 0,.cycle 32,.cycle 4,.braid 0 0 0,.cycle
      34,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle 8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle
      6,.exposeCycle 1,.cycle 37,.cycle 32,.cycle 7,.exposeCycle 1,.cycle 37,.cycle 31,.cycle 3,.cancel 0
      0,.cycle 33,.cycle 2,.cancel 0 0,.cycle 32,.cycle 1,.cancel 0 0,.cycle 31,.cancel 0 0,.cycle
      30,.insert 3 .positive,.cycle 2,.cycle 31,.insert 2 .positive,.cycle 3,.cycle 32,.insert 1
      .positive,.cycle 4,.cycle 33,.insert 0 .positive,.cycle 5,.cycle 34,.cycle 33,.cancel 0 0,.cycle
      3,.cycle 32,.cancel 0 0,.cycle 2,.cycle 31,.cancel 0 0,.cycle 1,.cycle 30,.cancel 0 0,.cycle
      30,.insert 0 .positive,.cycle 2,.cycle 26,.cancel 0 0,.cycle 4,.cycle 29,.insert 2 .positive,.cycle
      3,.cycle 30,.insert 1 .positive,.cycle 4,.cycle 28,.exposeCycle 1,.cycle 33,.cycle 6,.cycle
      26,.braid 0 0 0,.cycle 8,.cycle 28,.braid 0 0 0,.cycle 6,.cycle 27,.exposeCycle 1,.cycle 33,.cycle
      7,.cycle 23,.cancel 0 0,.cycle 9,.cycle 22,.cancel 0 0,.cycle 8,.cycle 21,.cancel 0 0,.cycle
      7,.cycle 20,.cancel 0 0,.cycle 6,.cycle 20,.insert 0 .positive,.cycle 8,.cycle 16,.exposeCycle
      1,.cycle 27,.cycle 12,.cycle 17,.braid 0 0 0,.cycle 11,.cycle 19,.exposeCycle 1,.cycle 27,.cycle
      9,.cycle 15,.cancel 0 0,.cycle 11,.cycle 14,.cancel 0 0,.cycle 10,.cycle 16,.insert 2
      .positive,.cycle 10,.cycle 17,.insert 1 .positive,.cycle 11,.cycle 18,.insert 0 .positive,.cycle
      12,.cycle 15,.exposeCycle 1,.cycle 29,.cycle 15,.cycle 16,.braid 0 0 0,.cycle 14,.cycle 14,.braid 0
      0 0,.cycle 16,.cycle 16,.exposeCycle 1,.cycle 29,.cycle 14,.cycle 12,.exposeCycle 1,.cycle 29,.cycle
      18,.cycle 13,.braid 0 0 0,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 29,.cycle 15,.cycle
      11,.exposeCycle 1,.cycle 29,.cycle 19,.cycle 12,.braid 0 0 0,.cycle 18,.cycle 14,.exposeCycle
      1,.cycle 29,.cycle 16,.cycle 10,.cancel 0 0,.cycle 18,.cycle 9,.cancel 0 0,.cycle 17,.cycle
      11,.insert 2 .positive,.cycle 17,.cycle 12,.insert 1 .positive,.cycle 18,.cycle 13,.insert 0
      .positive,.cycle 19,.cycle 10,.exposeCycle 1,.cycle 31,.cycle 22,.cycle 11,.braid 0 0 0,.cycle
      21,.cycle 9,.braid 0 0 0,.cycle 23,.cycle 11,.exposeCycle 1,.cycle 31,.cycle 21,.cycle 7,.braid 0 0
      0,.cycle 25,.cycle 9,.exposeCycle 1,.cycle 31,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 31,.cycle
      22,.cycle 6,.cancel 0 0,.cycle 24,.cycle 9,.insert 2 .positive,.cycle 23,.cycle 10,.insert 1
      .positive,.cycle 24,.cycle 8,.exposeCycle 1,.cycle 33,.cycle 26,.cycle 6,.braid 0 0 0,.cycle
      28,.cycle 8,.braid 0 0 0,.cycle 26,.cycle 7,.exposeCycle 1,.cycle 33,.cycle 27,.cycle 3,.cancel 0
      0,.cycle 29,.cycle 2,.cancel 0 0,.cycle 28,.cycle 1,.cancel 0 0,.cycle 27,.cancel 0 0,.cycle
      5,.cycle 1
    ],
    .trim 25 false,
    .fixed 3 [
      .cycle 25,.insert 2 .positive,.cycle 2,.cycle 26,.insert 1 .positive,.cycle 3,.cycle 27,.insert 0
      .positive,.cycle 4,.cycle 28,.cycle 27,.cancel 0 0,.cycle 2,.cycle 26,.cancel 0 0,.cycle 1,.cycle
      22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 23,.braid 0 0 0,.cycle 4,.cycle 21,.cancel 0 0,.cycle
      4,.cycle 20,.cancel 0 0,.cycle 3,.cycle 16,.exposeCycle 1,.cycle 22,.cycle 7,.cycle 17,.braid 0 0
      0,.cycle 6,.cycle 19,.insert 2 .positive,.cycle 6,.cycle 20,.insert 1 .positive,.cycle 7,.cycle
      18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 16,.braid 0 0 0,.cycle 11,.cycle 18,.braid 0 0 0,.cycle
      9,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle 14,.cancel 0 0,.cycle 11,.cycle 13,.cancel 0
      0,.cycle 10,.cycle 12,.cancel 0 0,.cycle 9,.cycle 12,.insert 0 .positive,.cycle 11,.cycle 13,.insert
      2 .positive,.cycle 12,.cycle 14,.insert 1 .positive,.cycle 13,.cycle 12,.exposeCycle 1,.cycle
      26,.cycle 15,.cycle 10,.braid 0 0 0,.cycle 17,.cycle 12,.braid 0 0 0,.cycle 15,.cycle
      11,.exposeCycle 1,.cycle 26,.cycle 16,.cycle 12,.insert 2 .positive,.cycle 17,.cycle 13,.insert 1
      .positive,.cycle 18,.cycle 11,.exposeCycle 1,.cycle 30,.cycle 20,.cycle 9,.braid 0 0 0,.cycle
      22,.cycle 11,.braid 0 0 0,.cycle 20,.cycle 10,.exposeCycle 1,.cycle 30,.cycle 21,.cycle 7,.cancel 0
      0,.cycle 22,.cycle 6,.cancel 0 0,.cycle 21,.cycle 5,.cancel 0 0,.cycle 20,.cycle 5,.insert 0
      .positive,.cycle 22,.cycle 2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0 0,.cycle
      21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle 3,.cycle 23,.insert 0
      .positive,.cycle 4,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 24,.braid 0 0
      0,.cycle 3,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle
      21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 20,.braid 0 0 0,.cycle
      7,.cycle 22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 19,.cancel 0 0,.cycle 6,.cycle 18,.cancel 0
      0,.cycle 5,.cycle 14,.exposeCycle 1,.cycle 22,.cycle 9,.cycle 15,.braid 0 0 0,.cycle 8,.cycle
      13,.cancel 0 0,.cycle 8,.cycle 12,.cancel 0 0,.cycle 7,.cycle 8,.cancel 0 0,.cycle 9,.cycle
      7,.cancel 0 0,.cycle 8,.cycle 3,.exposeCycle 1,.cycle 14,.cycle 12,.cycle 4,.braid 0 0 0,.cycle
      11,.cycle 2,.cancel 0 0,.cycle 11,.cycle 1,.cancel 0 0,.cycle 10,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual17_checked : acceptsLong residual17 = true := by decide +kernel

def part3 : List LongReplay := [residual0, residual4, residual11, residual14, residual17]

theorem part3_checked : part3.all acceptsLong = true := by
  simp only [part3, List.all_cons, List.all_nil, Bool.true_and,
    residual0_checked, residual4_checked, residual11_checked, residual14_checked, residual17_checked]

end Jones.FiveStrandTwelve.FullOrder
