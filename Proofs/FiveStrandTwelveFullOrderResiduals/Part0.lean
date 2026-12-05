import Proofs.FiveStrandTwelveFullOrderResiduals.Replay

namespace Jones.FiveStrandTwelve.FullOrder

private def residual1 : LongReplay :=
  ([1, 1, 3, 2, -4, 3, -4, 3, -2, -2, 1, -2], [
    .fixed 4 [
      .cycle 4, .insert 2 .positive
    ],
    .fixed 4 [
      .cycle 1, .braid 0 0 0
    ],
    .flype 2 2 12 false,
    .fixed 4 [
      .cycle 12, .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 2, .cancel 0 0
    ],
    .flype 4 2 10 true,
    .fixed 4 [
      .cycle 1, .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 10, .braid 0 0 0
    ],
    .flype 10 3 4 true,
    .fixed 4 [
      .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 11, .cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual1_checked : acceptsLong residual1 = true := by decide +kernel

private def residual2 : LongReplay :=
  ([1, 1, -2, -2, 3, -4, 3, 2, 1, -4, 3, -2], [
    .fixed 4 [
      .cycle 3,.cycle 2,.insert 1 .positive,.cycle 12,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 1 .positive,.cycle 14,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 2,.cycle 2,.insert 2 .negative,.cycle 14
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.exposeCycle 1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 2 .negative,.cycle 16
    ],
    .fixed 4 [
      .cycle 18,.insert 3 .positive,.cycle 2,.cycle 19,.insert 2 .positive,.cycle 3,.cycle 20,.insert 1
      .positive,.cycle 4,.cycle 21,.insert 0 .positive,.cycle 5,.cycle 22,.cycle 21,.exposeCycle 1,.cycle
      25,.cycle 5,.cycle 22,.exposeCycle 1,.cycle 25,.cycle 4,.cycle 23,.braid 0 0 0,.cycle 3,.cycle
      20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle 21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 22,.braid 0
      0 0,.cycle 4,.cycle 19,.braid 0 0 0,.cycle 7,.cycle 18,.exposeCycle 1,.cycle 25,.cycle 8,.cycle
      21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 19,.braid 0 0 0,.cycle 7,.cycle 17,.braid 0 0 0,.cycle
      9,.cycle 22,.exposeCycle 1,.cycle 25,.cycle 4,.cycle 21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle
      19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle 20,.exposeCycle 1,.cycle 25,.cycle 6,.cycle 16,.cancel 0
      0,.cycle 8,.cycle 19,.insert 3 .positive,.cycle 7,.cycle 20,.insert 2 .positive,.cycle 8,.cycle
      21,.insert 1 .positive,.cycle 9,.cycle 22,.insert 0 .positive,.cycle 10,.cycle 18,.exposeCycle
      1,.cycle 31,.cycle 14,.cycle 19,.exposeCycle 1,.cycle 31,.cycle 13,.cycle 20,.braid 0 0 0,.cycle
      12,.cycle 17,.exposeCycle 1,.cycle 31,.cycle 15,.cycle 18,.braid 0 0 0,.cycle 14,.cycle
      20,.exposeCycle 1,.cycle 31,.cycle 12,.cycle 16,.braid 0 0 0,.cycle 16,.cycle 18,.exposeCycle
      1,.cycle 31,.cycle 14,.cycle 19,.exposeCycle 1,.cycle 31,.cycle 13,.cycle 15,.exposeCycle 1,.cycle
      31,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 31,.cycle 16,.cycle 17,.braid 0 0 0,.cycle 15,.cycle
      14,.braid 0 0 0,.cycle 18,.cycle 13,.exposeCycle 1,.cycle 31,.cycle 19,.cycle 16,.exposeCycle
      1,.cycle 31,.cycle 16,.cycle 14,.braid 0 0 0,.cycle 18,.cycle 12,.braid 0 0 0,.cycle 20,.cycle
      17,.exposeCycle 1,.cycle 31,.cycle 15,.cycle 16,.exposeCycle 1,.cycle 31,.cycle 16,.cycle
      14,.exposeCycle 1,.cycle 31,.cycle 18,.cycle 15,.exposeCycle 1,.cycle 31,.cycle 17,.cycle 11,.cancel
      0 0,.cycle 19,.cycle 14,.insert 3 .positive,.cycle 18,.cycle 15,.insert 2 .positive,.cycle 19,.cycle
      16,.insert 1 .positive,.cycle 20,.cycle 17,.insert 0 .positive,.cycle 21,.cycle 13,.exposeCycle
      1,.cycle 37,.cycle 25,.cycle 14,.exposeCycle 1,.cycle 37,.cycle 24,.cycle 15,.braid 0 0 0,.cycle
      23,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 13,.braid 0 0 0,.cycle 25,.cycle
      15,.exposeCycle 1,.cycle 37,.cycle 23,.cycle 11,.braid 0 0 0,.cycle 27,.cycle 13,.exposeCycle
      1,.cycle 37,.cycle 25,.cycle 14,.exposeCycle 1,.cycle 37,.cycle 24,.cycle 10,.braid 0 0 0,.cycle
      28,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle
      10,.braid 0 0 0,.cycle 28,.cycle 8,.braid 0 0 0,.cycle 30,.cycle 13,.exposeCycle 1,.cycle 37,.cycle
      25,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle
      11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle 7,.braid 0 0 0,.cycle 31,.cycle 9,.exposeCycle 1,.cycle
      37,.cycle 29,.cycle 10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle 6,.braid 0 0 0,.cycle 32,.cycle
      5,.exposeCycle 1,.cycle 37,.cycle 33,.cycle 8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle 6,.braid 0 0
      0,.cycle 32,.cycle 4,.braid 0 0 0,.cycle 34,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle
      8,.exposeCycle 1,.cycle 37,.cycle 30,.cycle 6,.exposeCycle 1,.cycle 37,.cycle 32,.cycle
      7,.exposeCycle 1,.cycle 37,.cycle 31,.cycle 3,.cancel 0 0,.cycle 33,.cycle 2,.cancel 0 0,.cycle
      32,.cycle 1,.cancel 0 0,.cycle 31,.cancel 0 0,.cycle 30,.insert 3 .positive,.cycle 2,.cycle
      31,.insert 2 .positive,.cycle 3,.cycle 32,.insert 1 .positive,.cycle 4,.cycle 33,.insert 0
      .positive,.cycle 5,.cycle 34,.cycle 33,.exposeCycle 1,.cycle 37,.cycle 5,.cycle 34,.braid 0 0
      0,.cycle 4,.cycle 36,.exposeCycle 1,.cycle 37,.cycle 2,.cycle 32,.exposeCycle 1,.cycle 37,.cycle
      6,.cycle 33,.braid 0 0 0,.cycle 5,.cycle 35,.exposeCycle 1,.cycle 37,.cycle 3,.cycle 31,.cancel 0
      0,.cycle 5,.cycle 30,.cancel 0 0,.cycle 4,.cycle 32,.insert 2 .positive,.cycle 4,.cycle 33,.insert 1
      .positive,.cycle 5,.cycle 34,.insert 0 .positive,.cycle 6,.cycle 31,.exposeCycle 1,.cycle 39,.cycle
      9,.cycle 32,.braid 0 0 0,.cycle 8,.cycle 30,.braid 0 0 0,.cycle 10,.cycle 32,.exposeCycle 1,.cycle
      39,.cycle 8,.cycle 28,.cancel 0 0,.cycle 10,.cycle 27,.cancel 0 0,.cycle 9,.cycle 26,.cancel 0
      0,.cycle 8,.cycle 25,.cancel 0 0,.cycle 7,.cycle 25,.insert 0 .positive,.cycle 9,.cycle
      21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle 22,.braid 0 0 0,.cycle 12,.cycle 24,.exposeCycle
      1,.cycle 33,.cycle 10,.cycle 20,.cancel 0 0,.cycle 12,.cycle 23,.insert 2 .positive,.cycle 11,.cycle
      24,.insert 1 .positive,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 35,.cycle 14,.cycle 20,.braid 0 0
      0,.cycle 16,.cycle 22,.braid 0 0 0,.cycle 14,.cycle 21,.exposeCycle 1,.cycle 35,.cycle 15,.cycle
      17,.cancel 0 0,.cycle 17,.cycle 16,.cancel 0 0,.cycle 16,.cycle 15,.cancel 0 0,.cycle 15,.cycle
      14,.cancel 0 0,.cycle 14,.cycle 14,.insert 0 .positive,.cycle 16,.cycle 10,.cancel 0 0,.cycle
      18,.cycle 13,.insert 2 .positive,.cycle 17,.cycle 14,.insert 1 .positive,.cycle 18,.cycle
      12,.exposeCycle 1,.cycle 31,.cycle 20,.cycle 10,.braid 0 0 0,.cycle 22,.cycle 12,.braid 0 0 0,.cycle
      20,.cycle 11,.exposeCycle 1,.cycle 31,.cycle 21,.cycle 12,.insert 3 .positive,.cycle 22,.cycle
      13,.insert 2 .positive,.cycle 23,.cycle 14,.insert 1 .positive,.cycle 24,.cycle 11,.exposeCycle
      1,.cycle 37,.cycle 27,.cycle 12,.exposeCycle 1,.cycle 37,.cycle 26,.cycle 10,.exposeCycle 1,.cycle
      37,.cycle 28,.cycle 8,.braid 0 0 0,.cycle 30,.cycle 10,.braid 0 0 0,.cycle 28,.cycle 12,.braid 0 0
      0,.cycle 26,.cycle 11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 37,.cycle
      29,.cycle 10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle 6,.cancel 0 0,.cycle 30,.cycle 5,.cancel 0
      0,.cycle 29,.cycle 7,.insert 2 .positive,.cycle 29,.cycle 8,.insert 1 .positive,.cycle 30,.cycle
      9,.insert 0 .positive,.cycle 31,.cycle 6,.exposeCycle 1,.cycle 39,.cycle 34,.cycle 7,.braid 0 0
      0,.cycle 33,.cycle 5,.braid 0 0 0,.cycle 35,.cycle 7,.exposeCycle 1,.cycle 39,.cycle 33,.cycle
      3,.cancel 0 0,.cycle 35,.cycle 2,.cancel 0 0,.cycle 34,.cycle 1,.cancel 0 0,.cycle 33,.cancel 0
      0,.cycle 5,.cycle 2,.braid 0 0 0,.cycle 30,.cycle 1,.exposeCycle 1,.cycle 31,.cycle 31,.exposeCycle
      1,.cycle 31,.cycle 4,.exposeCycle 1,.cycle 31,.cycle 28,.cycle 2,.braid 0 0 0,.cycle 30,.cycle
      1,.exposeCycle 1,.cycle 31,.cycle 31,.cycle 5,.exposeCycle 1,.cycle 31,.cycle 27,.cycle
      4,.exposeCycle 1,.cycle 31,.cycle 28,.cycle 2,.braid 0 0 0,.cycle 30,.cycle 7,.insert 2
      .positive,.cycle 27,.cycle 8,.insert 1 .positive,.cycle 28,.cycle 6,.exposeCycle 1,.cycle 35,.cycle
      30,.cycle 4,.braid 0 0 0,.cycle 32,.cycle 6,.braid 0 0 0,.cycle 30,.cycle 5,.exposeCycle 1,.cycle
      35,.cycle 31,.cycle 3,.exposeCycle 1,.cycle 35,.cycle 33,.cycle 4,.exposeCycle 1,.cycle 35,.cycle
      32,.cycle 1,.braid 0 0 0,.cycle 35,.cycle 3,.exposeCycle 1,.cycle 35,.cycle 33,.exposeCycle 1,.cycle
      35,.cycle 1,.braid 0 0 0,.cycle 35,.cycle 6
    ],
    .trim 35 false,
    .fixed 3 [
      .cycle 5,.cycle 29,.cancel 0 0,.cycle 4,.cycle 28,.cancel 0 0,.cycle 3,.cycle 27,.cancel 0 0,.cycle
      2,.cycle 26,.cancel 0 0,.cycle 1,.cycle 25,.cancel 0 0,.cycle 25,.insert 2 .positive,.cycle 2,.cycle
      26,.insert 1 .positive,.cycle 3,.cycle 27,.insert 0 .positive,.cycle 4,.cycle 28,.cycle 27,.cancel 0
      0,.cycle 2,.cycle 26,.cancel 0 0,.cycle 1,.cycle 25,.cancel 0 0,.cycle 25,.insert 0 .positive,.cycle
      2,.cycle 26,.insert 2 .positive,.cycle 3,.cycle 27,.insert 1 .positive,.cycle 4,.cycle
      25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 25,.braid 0 0 0,.cycle
      6,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 25,.insert 2 .positive,.cycle 8,.cycle
      26,.insert 1 .positive,.cycle 9,.cycle 24,.exposeCycle 1,.cycle 34,.cycle 11,.cycle 22,.braid 0 0
      0,.cycle 13,.cycle 24,.braid 0 0 0,.cycle 11,.cycle 23,.exposeCycle 1,.cycle 34,.cycle 12,.cycle
      20,.cancel 0 0,.cycle 13,.cycle 19,.cancel 0 0,.cycle 12,.cycle 18,.cancel 0 0,.cycle 11,.cycle
      18,.insert 0 .positive,.cycle 13,.cycle 15,.exposeCycle 1,.cycle 30,.cycle 16,.cycle 16,.braid 0 0
      0,.cycle 15,.cycle 18,.insert 2 .positive,.cycle 15,.cycle 19,.insert 1 .positive,.cycle 16,.cycle
      17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle 15,.braid 0 0 0,.cycle 20,.cycle 17,.braid 0 0 0,.cycle
      18,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 13,.cancel 0 0,.cycle 20,.cycle 12,.cancel 0
      0,.cycle 19,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle 9,.braid 0 0 0,.cycle 22,.cycle
      7,.cancel 0 0,.cycle 22,.cycle 6,.cancel 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 23,.cycle
      1,.cancel 0 0,.cycle 22,.cancel 0 0,.cycle 21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1
      .positive,.cycle 3,.cycle 23,.insert 0 .positive,.cycle 4,.cycle 24,.cycle 23,.exposeCycle 1,.cycle
      26,.cycle 4,.cycle 24,.braid 0 0 0,.cycle 3,.cycle 22,.cancel 0 0,.cycle 3,.cycle 21,.cancel 0
      0,.cycle 2,.cycle 17,.cancel 0 0,.cycle 4,.cycle 16,.cancel 0 0,.cycle 3,.cycle 12,.exposeCycle
      1,.cycle 18,.cycle 7,.cycle 13,.braid 0 0 0,.cycle 6,.cycle 11,.braid 0 0 0,.cycle 8,.cycle
      13,.exposeCycle 1,.cycle 18,.cycle 6,.cycle 10,.cancel 0 0,.cycle 7,.cycle 9,.cancel 0 0,.cycle
      6,.cycle 5,.exposeCycle 1,.cycle 14,.cycle 10,.cycle 6,.braid 0 0 0,.cycle 9,.cycle 4,.braid 0 0
      0,.cycle 11,.cycle 6,.exposeCycle 1,.cycle 14,.cycle 9,.cycle 3,.exposeCycle 1,.cycle 14,.cycle
      12,.cycle 4,.braid 0 0 0,.cycle 11,.cycle 2,.cancel 0 0,.cycle 11,.cycle 1,.cancel 0 0,.cycle
      10,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual2_checked : acceptsLong residual2 = true := by decide +kernel

private def residual7 : LongReplay :=
  ([1, 1, -2, 1, 3, 2, -4, 3, -4, 3, -2, -2], [
    .fixed 4 [
      .cycle 2, .insert 0 .positive
    ],
    .fixed 4 [
      .cycle 1, .braid 0 0 0
    ],
    .flype 11 3 4 true,
    .fixed 4 [
      .braid 0 0 0
    ],
    .fixed 4 [
      .cycle 13, .cancel 0 0
    ],
    .fixed 4 [
      .cycle 4, .braid 0 0 0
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
private theorem residual7_checked : acceptsLong residual7 = true := by decide +kernel

private def residual13 : LongReplay :=
  ([1, 1, -2, -4, 3, -4, 3, 3, -2, 1, -2, -3], [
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
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 2,.exposeCycle 1,.cycle 13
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
private theorem residual13_checked : acceptsLong residual13 = true := by decide +kernel

private def residual16 : LongReplay :=
  ([1, 1, -3, -2, 1, -2, 3, 3, -4, 3, -2, -4], [
    .fixed 4 [
      .cycle 1,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 9,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 2,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 9,.insert 3 .negative
    ],
    .fixed 4 [
      .cycle 4,.insert 2 .negative
    ],
    .fixed 4 [
      .cycle 13,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12
    ],
    .fixed 4 [
      .cycle 12
    ],
    .flype 0 2 3 false,
    .fixed 4 [
      .cycle 14
    ],
    .fixed 4 [
      .cycle 2,.insert 3 .negative,.cycle 14
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 5,.insert 1 .negative
    ],
    .fixed 4 [
      .cycle 7,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12
    ],
    .fixed 4 [
      .cycle 1,.insert 3 .negative
    ],
    .fixed 4 [
      .cycle 7,.insert 1 .negative
    ],
    .fixed 4 [
      .cycle 15,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 14,.insert 2 .negative
    ],
    .fixed 4 [
      .cycle 15,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 14
    ],
    .fixed 4 [
      .cycle 14
    ],
    .flype 0 2 3 false,
    .fixed 4 [
      .cycle 16
    ],
    .fixed 4 [
      .cycle 2,.insert 3 .negative,.cycle 16
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 12,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12
    ],
    .fixed 4 [
      .cycle 13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 11,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12,.cycle 1,.exposeCycle 1,.cycle 13,.cycle
      13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 11,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12,.cycle 1,.exposeCycle 1,.cycle 13,.cycle
      13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 11,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12,.cycle 4,.insert 2
      .positive,.cycle 12,.cycle 5,.insert 1 .positive,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 15,.cycle
      1,.braid 0 0 0,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 17,.cycle
      1,.braid 0 0 0,.cycle 17
    ],
    .fixed 4 [
      .cycle 17,.cancel 0 0,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 15,.cycle 14,.cycle 4,.insert 2
      .positive,.cycle 14,.cycle 5,.insert 1 .positive,.cycle 15,.cycle 3,.braid 0 0 0,.cycle 17,.cycle
      1,.braid 0 0 0,.cycle 19,.cycle 3,.exposeCycle 1,.cycle 19,.cycle 17,.exposeCycle 1,.cycle 19,.cycle
      1,.braid 0 0 0,.cycle 19
    ],
    .fixed 4 [
      .cycle 1,.braid 0 0 0,.cycle 19,.exposeCycle 1,.cycle 19,.cycle 3,.exposeCycle 1,.cycle 19,.cycle
      17,.cycle 1,.braid 0 0 0,.cycle 19,.cycle 5,.insert 2 .positive,.cycle 17,.cycle 3,.braid 0 0
      0,.cycle 19,.cycle 2,.exposeCycle 1,.cycle 21,.cycle 20,.braid 0 0 0,.cycle 4
    ],
    .trim 21 false,
    .fixed 3 [
      .cycle 3,.cycle 17,.cancel 0 0,.cycle 2,.cycle 16,.cancel 0 0,.cycle 1,.cycle 15,.cancel 0 0
    ],
    .fixed 3 [
      .cycle 13,.cycle 2,.insert 1 .positive,.cycle 15,.braid 0 0 0
    ],
    .fixed 3 [
      .cycle 4,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 4,.cycle
      2,.cancel 0 0,.cycle 13,.cycle 1
    ],
    .flype 0 2 11 false,
    .fixed 3 [
      .cycle 14,.cycle 12,.insert 1 .positive,.cycle 5,.braid 0 0 0,.cycle 10,.braid 0 0 0,.cycle 7,.cycle
      13,.braid 0 0 0,.cycle 4
    ],
    .fixed 3 [
      .cycle 13,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13,.insert 2 .negative
    ],
    .fixed 3 [
      .cycle 1,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1,.cancel 0 0,.cycle 12,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual16_checked : acceptsLong residual16 = true := by decide +kernel

private def residual18 : LongReplay :=
  ([1, 1, -2, 1, -2, 3, 3, -4, 3, -2, -4, -3], [
    .fixed 4 [
      .cycle 9,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 1,.insert 2 .negative
    ],
    .fixed 4 [
      .cycle 12,.insert 3 .negative
    ],
    .fixed 4 [
      .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12
    ],
    .fixed 4 [
      .cycle 12
    ],
    .flype 0 2 3 false,
    .fixed 4 [
      .cycle 14
    ],
    .fixed 4 [
      .cycle 2,.insert 3 .negative,.cycle 14
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 5,.insert 1 .negative
    ],
    .fixed 4 [
      .cycle 7,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12
    ],
    .fixed 4 [
      .cycle 1,.insert 3 .negative
    ],
    .fixed 4 [
      .cycle 7,.insert 1 .negative
    ],
    .fixed 4 [
      .cycle 15,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 14,.insert 2 .negative
    ],
    .fixed 4 [
      .cycle 15,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 14
    ],
    .fixed 4 [
      .cycle 14
    ],
    .flype 0 2 3 false,
    .fixed 4 [
      .cycle 16
    ],
    .fixed 4 [
      .cycle 2,.insert 3 .negative,.cycle 16
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 12,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12
    ],
    .fixed 4 [
      .cycle 13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 11,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12,.cycle 1,.exposeCycle 1,.cycle 13,.cycle
      13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 11,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12,.cycle 1,.exposeCycle 1,.cycle 13,.cycle
      13,.exposeCycle 1,.cycle 13
    ],
    .fixed 4 [
      .cycle 11,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12,.cycle 4,.insert 2
      .positive,.cycle 12,.cycle 5,.insert 1 .positive,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 15,.cycle
      1,.braid 0 0 0,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 17,.cycle
      1,.braid 0 0 0,.cycle 17
    ],
    .fixed 4 [
      .cycle 17,.cancel 0 0,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 15,.cycle 14,.cycle 4,.insert 2
      .positive,.cycle 14,.cycle 5,.insert 1 .positive,.cycle 15,.cycle 3,.braid 0 0 0,.cycle 17,.cycle
      1,.braid 0 0 0,.cycle 19,.cycle 3,.exposeCycle 1,.cycle 19,.cycle 17,.exposeCycle 1,.cycle 19,.cycle
      1,.braid 0 0 0,.cycle 19
    ],
    .fixed 4 [
      .cycle 1,.braid 0 0 0,.cycle 19,.exposeCycle 1,.cycle 19,.cycle 3,.exposeCycle 1,.cycle 19,.cycle
      17,.cycle 1,.braid 0 0 0,.cycle 19,.cycle 5,.insert 2 .positive,.cycle 17,.cycle 3,.braid 0 0
      0,.cycle 19,.cycle 2,.exposeCycle 1,.cycle 21,.cycle 20,.braid 0 0 0,.cycle 4
    ],
    .trim 21 false,
    .fixed 3 [
      .cycle 3,.cycle 17,.cancel 0 0,.cycle 2,.cycle 16,.cancel 0 0,.cycle 1,.cycle 15,.cancel 0 0
    ],
    .fixed 3 [
      .cycle 13,.cycle 2,.insert 1 .positive,.cycle 15,.braid 0 0 0
    ],
    .fixed 3 [
      .cycle 4,.braid 0 0 0,.cycle 3,.braid 0 0 0,.cycle 14,.cycle 13,.braid 0 0 0,.cycle 4,.cycle
      2,.cancel 0 0,.cycle 13,.cycle 1
    ],
    .flype 0 2 11 false,
    .fixed 3 [
      .cycle 14,.cycle 12,.insert 1 .positive,.cycle 5,.braid 0 0 0,.cycle 10,.braid 0 0 0,.cycle 7,.cycle
      13,.braid 0 0 0,.cycle 4
    ],
    .fixed 3 [
      .cycle 13,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13,.insert 2 .negative
    ],
    .fixed 3 [
      .cycle 1,.cycle 2,.cancel 0 0,.cycle 13,.cycle 1,.cancel 0 0,.cycle 12,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual18_checked : acceptsLong residual18 = true := by decide +kernel

def part0 : List LongReplay := [residual1, residual2, residual7, residual13, residual16, residual18]

theorem part0_checked : part0.all acceptsLong = true := by
  simp only [part0, List.all_cons, List.all_nil, Bool.true_and,
    residual1_checked, residual2_checked, residual7_checked, residual13_checked, residual16_checked, residual18_checked]

end Jones.FiveStrandTwelve.FullOrder
