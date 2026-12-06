import Proofs.FiveStrandTwelveFullOrderResiduals.Replay

namespace Jones.FiveStrandTwelve.FullOrder

private def residual8 : LongReplay :=
  ([1, 1, -4, 3, -2, 1, -2, -2, 3, -4, 3, 2], [
    .fixed 4 [
      .cycle 7,.cycle 2,.insert 1 .positive,.cycle 12,.braid 0 0 0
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
      .cycle 3,.cycle 2,.insert 2 .negative,.cycle 14
    ],
    .fixed 4 [
      .cycle 3,.exposeCycle 1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.insert 2 .negative,.cycle 16
    ],
    .fixed 4 [
      .cycle 18,.insert 3 .positive,.cycle 2,.cycle 19,.insert 2 .positive,.cycle 3,.cycle 20,.insert 1
      .positive,.cycle 4,.cycle 21,.insert 0 .positive,.cycle 5,.cycle 22,.cycle 21,.exposeCycle 1,.cycle
      25,.cycle 5,.cycle 22,.exposeCycle 1,.cycle 25,.cycle 4,.cycle 23,.braid 0 0 0,.cycle 3,.cycle
      20,.braid 0 0 0,.cycle 6,.cycle 19,.exposeCycle 1,.cycle 25,.cycle 7,.cycle 22,.exposeCycle 1,.cycle
      25,.cycle 4,.cycle 20,.braid 0 0 0,.cycle 6,.cycle 18,.braid 0 0 0,.cycle 8,.cycle 23,.exposeCycle
      1,.cycle 25,.cycle 3,.cycle 22,.exposeCycle 1,.cycle 25,.cycle 4,.cycle 20,.exposeCycle 1,.cycle
      25,.cycle 6,.cycle 21,.exposeCycle 1,.cycle 25,.cycle 5,.cycle 17,.cancel 0 0,.cycle 7,.cycle
      20,.insert 3 .positive,.cycle 6,.cycle 21,.insert 2 .positive,.cycle 7,.cycle 22,.insert 1
      .positive,.cycle 8,.cycle 23,.insert 0 .positive,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 31,.cycle
      13,.cycle 20,.exposeCycle 1,.cycle 31,.cycle 12,.cycle 21,.braid 0 0 0,.cycle 11,.cycle
      18,.exposeCycle 1,.cycle 31,.cycle 14,.cycle 19,.braid 0 0 0,.cycle 13,.cycle 21,.exposeCycle
      1,.cycle 31,.cycle 11,.cycle 17,.braid 0 0 0,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 31,.cycle
      13,.cycle 20,.exposeCycle 1,.cycle 31,.cycle 12,.cycle 16,.exposeCycle 1,.cycle 31,.cycle 16,.cycle
      17,.exposeCycle 1,.cycle 31,.cycle 15,.cycle 18,.braid 0 0 0,.cycle 14,.cycle 15,.exposeCycle
      1,.cycle 31,.cycle 17,.cycle 16,.exposeCycle 1,.cycle 31,.cycle 16,.cycle 17,.braid 0 0 0,.cycle
      15,.cycle 14,.braid 0 0 0,.cycle 18,.cycle 13,.exposeCycle 1,.cycle 31,.cycle 19,.cycle
      16,.exposeCycle 1,.cycle 31,.cycle 16,.cycle 14,.braid 0 0 0,.cycle 18,.cycle 12,.braid 0 0 0,.cycle
      20,.cycle 17,.exposeCycle 1,.cycle 31,.cycle 15,.cycle 16,.exposeCycle 1,.cycle 31,.cycle 16,.cycle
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
      0,.cycle 4,.cycle 36,.exposeCycle 1,.cycle 37,.cycle 2,.cycle 32,.cancel 0 0,.cycle 4,.cycle
      31,.cancel 0 0,.cycle 3,.cycle 33,.insert 2 .positive,.cycle 3,.cycle 34,.insert 1 .positive,.cycle
      4,.cycle 35,.insert 0 .positive,.cycle 5,.cycle 32,.exposeCycle 1,.cycle 39,.cycle 8,.cycle
      33,.braid 0 0 0,.cycle 7,.cycle 31,.braid 0 0 0,.cycle 9,.cycle 33,.exposeCycle 1,.cycle 39,.cycle
      7,.cycle 29,.cancel 0 0,.cycle 9,.cycle 28,.cancel 0 0,.cycle 8,.cycle 27,.cancel 0 0,.cycle
      7,.cycle 26,.cancel 0 0,.cycle 6,.cycle 26,.insert 0 .positive,.cycle 8,.cycle 22,.exposeCycle
      1,.cycle 33,.cycle 12,.cycle 23,.braid 0 0 0,.cycle 11,.cycle 25,.exposeCycle 1,.cycle 33,.cycle
      9,.cycle 21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle 22,.braid 0 0 0,.cycle 12,.cycle
      24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle 20,.cancel 0 0,.cycle 12,.cycle 23,.insert 2
      .positive,.cycle 11,.cycle 24,.insert 1 .positive,.cycle 12,.cycle 22,.exposeCycle 1,.cycle
      35,.cycle 14,.cycle 20,.braid 0 0 0,.cycle 16,.cycle 22,.braid 0 0 0,.cycle 14,.cycle
      21,.exposeCycle 1,.cycle 35,.cycle 15,.cycle 17,.cancel 0 0,.cycle 17,.cycle 16,.cancel 0 0,.cycle
      16,.cycle 15,.cancel 0 0,.cycle 15,.cycle 14,.cancel 0 0,.cycle 14,.cycle 14,.insert 0
      .positive,.cycle 16,.cycle 10,.cancel 0 0,.cycle 18,.cycle 13,.insert 2 .positive,.cycle 17,.cycle
      14,.insert 1 .positive,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 31,.cycle 20,.cycle 10,.braid 0 0
      0,.cycle 22,.cycle 12,.braid 0 0 0,.cycle 20,.cycle 11,.exposeCycle 1,.cycle 31,.cycle 21,.cycle
      12,.insert 3 .positive,.cycle 22,.cycle 13,.insert 2 .positive,.cycle 23,.cycle 14,.insert 1
      .positive,.cycle 24,.cycle 11,.exposeCycle 1,.cycle 37,.cycle 27,.cycle 12,.exposeCycle 1,.cycle
      37,.cycle 26,.cycle 10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle 8,.braid 0 0 0,.cycle 30,.cycle
      10,.braid 0 0 0,.cycle 28,.cycle 12,.braid 0 0 0,.cycle 26,.cycle 11,.exposeCycle 1,.cycle 37,.cycle
      27,.cycle 9,.exposeCycle 1,.cycle 37,.cycle 29,.cycle 10,.exposeCycle 1,.cycle 37,.cycle 28,.cycle
      6,.cancel 0 0,.cycle 30,.cycle 5,.cancel 0 0,.cycle 29,.cycle 7,.insert 2 .positive,.cycle 29,.cycle
      8,.insert 1 .positive,.cycle 30,.cycle 9,.insert 0 .positive,.cycle 31,.cycle 6,.exposeCycle
      1,.cycle 39,.cycle 34,.cycle 7,.braid 0 0 0,.cycle 33,.cycle 5,.braid 0 0 0,.cycle 35,.cycle
      7,.exposeCycle 1,.cycle 39,.cycle 33,.cycle 3,.cancel 0 0,.cycle 35,.cycle 2,.cancel 0 0,.cycle
      34,.cycle 1,.cancel 0 0,.cycle 33,.cancel 0 0,.cycle 5,.cycle 2,.braid 0 0 0,.cycle 30,.cycle
      1,.exposeCycle 1,.cycle 31,.cycle 31,.exposeCycle 1,.cycle 31,.cycle 4,.exposeCycle 1,.cycle
      31,.cycle 28,.cycle 2,.braid 0 0 0,.cycle 30,.cycle 1,.exposeCycle 1,.cycle 31,.cycle 31,.cycle
      5,.exposeCycle 1,.cycle 31,.cycle 27,.cycle 4,.exposeCycle 1,.cycle 31,.cycle 28,.cycle 2,.braid 0 0
      0,.cycle 30,.cycle 7,.insert 2 .positive,.cycle 27,.cycle 8,.insert 1 .positive,.cycle 28,.cycle
      6,.exposeCycle 1,.cycle 35,.cycle 30,.cycle 4,.braid 0 0 0,.cycle 32,.cycle 6,.braid 0 0 0,.cycle
      30,.cycle 5,.exposeCycle 1,.cycle 35,.cycle 31,.cycle 3,.exposeCycle 1,.cycle 35,.cycle 33,.cycle
      4,.exposeCycle 1,.cycle 35,.cycle 32,.cycle 1,.braid 0 0 0,.cycle 35,.cycle 3,.exposeCycle 1,.cycle
      35,.cycle 33,.exposeCycle 1,.cycle 35,.cycle 1,.braid 0 0 0,.cycle 35,.cycle 6
    ],
    .trim 35 false,
    .fixed 3 [
      .cycle 5,.cycle 29,.cancel 0 0,.cycle 4,.cycle 28,.cancel 0 0,.cycle 3,.cycle 27,.cancel 0 0,.cycle
      2,.cycle 26,.cancel 0 0,.cycle 1,.cycle 25,.cancel 0 0,.cycle 25,.insert 2 .positive,.cycle 2,.cycle
      26,.insert 1 .positive,.cycle 3,.cycle 27,.insert 0 .positive,.cycle 4,.cycle 28,.cycle 27,.cancel 0
      0,.cycle 2,.cycle 26,.cancel 0 0,.cycle 1,.cycle 25,.cancel 0 0,.cycle 25,.insert 0 .positive,.cycle
      2,.cycle 26,.insert 2 .positive,.cycle 3,.cycle 27,.insert 1 .positive,.cycle 4,.cycle
      25,.exposeCycle 1,.cycle 30,.cycle 6,.cycle 23,.braid 0 0 0,.cycle 8,.cycle 25,.braid 0 0 0,.cycle
      6,.cycle 24,.exposeCycle 1,.cycle 30,.cycle 7,.cycle 21,.cancel 0 0,.cycle 8,.cycle 20,.cancel 0
      0,.cycle 7,.cycle 19,.cancel 0 0,.cycle 6,.cycle 19,.insert 0 .positive,.cycle 8,.cycle
      16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 17,.braid 0 0 0,.cycle 10,.cycle 19,.insert 2
      .positive,.cycle 10,.cycle 20,.insert 1 .positive,.cycle 11,.cycle 18,.exposeCycle 1,.cycle
      30,.cycle 13,.cycle 16,.braid 0 0 0,.cycle 15,.cycle 18,.braid 0 0 0,.cycle 13,.cycle
      17,.exposeCycle 1,.cycle 30,.cycle 14,.cycle 18,.insert 2 .positive,.cycle 15,.cycle 19,.insert 1
      .positive,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 34,.cycle 18,.cycle 15,.braid 0 0 0,.cycle
      20,.cycle 17,.braid 0 0 0,.cycle 18,.cycle 16,.exposeCycle 1,.cycle 34,.cycle 19,.cycle 13,.cancel 0
      0,.cycle 20,.cycle 12,.cancel 0 0,.cycle 19,.cycle 8,.exposeCycle 1,.cycle 30,.cycle 23,.cycle
      9,.braid 0 0 0,.cycle 22,.cycle 7,.cancel 0 0,.cycle 22,.cycle 6,.cancel 0 0,.cycle 21,.cycle
      2,.cancel 0 0,.cycle 23,.cycle 1,.cancel 0 0,.cycle 22,.cancel 0 0,.cycle 21,.insert 2
      .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle 3,.cycle 23,.insert 0 .positive,.cycle
      4,.cycle 24,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle 24,.braid 0 0 0,.cycle 3,.cycle
      22,.cancel 0 0,.cycle 3,.cycle 21,.cancel 0 0,.cycle 2,.cycle 17,.exposeCycle 1,.cycle 22,.cycle
      6,.cycle 18,.braid 0 0 0,.cycle 5,.cycle 16,.braid 0 0 0,.cycle 7,.cycle 18,.exposeCycle 1,.cycle
      22,.cycle 5,.cycle 15,.cancel 0 0,.cycle 6,.cycle 14,.cancel 0 0,.cycle 5,.cycle 10,.cancel 0
      0,.cycle 7,.cycle 9,.cancel 0 0,.cycle 6,.cycle 5,.exposeCycle 1,.cycle 14,.cycle 10,.cycle 6,.braid
      0 0 0,.cycle 9,.cycle 4,.braid 0 0 0,.cycle 11,.cycle 6,.exposeCycle 1,.cycle 14,.cycle 9,.cycle
      3,.exposeCycle 1,.cycle 14,.cycle 12,.cycle 4,.braid 0 0 0,.cycle 11,.cycle 2,.cancel 0 0,.cycle
      11,.cycle 1,.cancel 0 0,.cycle 10,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual8_checked : acceptsLong residual8 = true := by decide +kernel

private def residual10 : LongReplay :=
  ([1, 1, -2, 1, -2, -2, 3, -4, 3, 2, -4, 3], [
    .fixed 4 [
      .cycle 5,.cycle 2,.insert 1 .positive,.cycle 12,.braid 0 0 0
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
      .cycle 2,.insert 3 .positive,.cycle 14,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 8,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.cycle 2,.insert 2 .positive,.cycle 16,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 1,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 14,.insert 3 .positive,.cycle 2,.cycle 15,.insert 2 .positive,.cycle 3,.cycle 16,.insert 1
      .positive,.cycle 4,.cycle 17,.insert 0 .positive,.cycle 5,.cycle 18,.cycle 17,.exposeCycle 1,.cycle
      21,.cycle 5,.cycle 18,.braid 0 0 0,.cycle 4,.cycle 20,.exposeCycle 1,.cycle 21,.cycle 2,.cycle
      16,.cancel 0 0,.cycle 4,.cycle 15,.cancel 0 0,.cycle 3,.cycle 17,.insert 2 .positive,.cycle 3,.cycle
      18,.insert 1 .positive,.cycle 4,.cycle 19,.insert 0 .positive,.cycle 5,.cycle 16,.exposeCycle
      1,.cycle 23,.cycle 8,.cycle 17,.braid 0 0 0,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 9,.cycle
      17,.exposeCycle 1,.cycle 23,.cycle 7,.cycle 13,.braid 0 0 0,.cycle 11,.cycle 12,.exposeCycle
      1,.cycle 23,.cycle 12,.cycle 15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle 13,.braid 0 0 0,.cycle
      11,.cycle 11,.braid 0 0 0,.cycle 13,.cycle 16,.exposeCycle 1,.cycle 23,.cycle 8,.cycle
      15,.exposeCycle 1,.cycle 23,.cycle 9,.cycle 13,.exposeCycle 1,.cycle 23,.cycle 11,.cycle
      14,.exposeCycle 1,.cycle 23,.cycle 10,.cycle 10,.exposeCycle 1,.cycle 23,.cycle 14,.cycle
      11,.exposeCycle 1,.cycle 23,.cycle 13,.cycle 12,.braid 0 0 0,.cycle 12,.cycle 9,.exposeCycle
      1,.cycle 23,.cycle 15,.cycle 10,.braid 0 0 0,.cycle 14,.cycle 12,.exposeCycle 1,.cycle 23,.cycle
      12,.cycle 8,.exposeCycle 1,.cycle 23,.cycle 16,.cycle 9,.exposeCycle 1,.cycle 23,.cycle 15,.cycle
      10,.braid 0 0 0,.cycle 14,.cycle 7,.exposeCycle 1,.cycle 23,.cycle 17,.cycle 8,.exposeCycle 1,.cycle
      23,.cycle 16,.cycle 9,.braid 0 0 0,.cycle 15,.cycle 6,.cancel 0 0,.cycle 16,.cycle 5,.cancel 0
      0,.cycle 15,.cycle 7,.insert 2 .positive,.cycle 15,.cycle 8,.insert 1 .positive,.cycle 16,.cycle
      9,.insert 0 .positive,.cycle 17,.cycle 6,.exposeCycle 1,.cycle 25,.cycle 20,.cycle 7,.braid 0 0
      0,.cycle 19,.cycle 5,.braid 0 0 0,.cycle 21,.cycle 7,.exposeCycle 1,.cycle 25,.cycle 19,.cycle
      3,.cancel 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 20,.cycle 1,.cancel 0 0,.cycle 19,.cancel 0
      0,.cycle 9,.braid 0 0 0,.cycle 2
    ],
    .trim 17 false,
    .fixed 3 [
      .cycle 1,.cycle 15,.cancel 0 0,.cycle 15,.insert 2 .positive,.cycle 2,.cycle 16,.insert 1
      .positive,.cycle 3,.cycle 17,.insert 0 .positive,.cycle 4,.cycle 18,.cycle 17,.braid 0 0 0,.cycle
      4,.cycle 19,.exposeCycle 1,.cycle 20,.cycle 2,.cycle 16,.cancel 0 0,.cycle 3,.cycle 18,.insert 2
      .positive,.cycle 3,.cycle 19,.insert 1 .positive,.cycle 4,.cycle 20,.insert 0 .positive,.cycle
      5,.cycle 17,.exposeCycle 1,.cycle 24,.cycle 8,.cycle 18,.braid 0 0 0,.cycle 7,.cycle 16,.braid 0 0
      0,.cycle 9,.cycle 18,.exposeCycle 1,.cycle 24,.cycle 7,.cycle 15,.braid 0 0 0,.cycle 10,.cycle
      17,.exposeCycle 1,.cycle 24,.cycle 8,.cycle 14,.braid 0 0 0,.cycle 11,.cycle 16,.exposeCycle
      1,.cycle 24,.cycle 9,.cycle 13,.cancel 0 0,.cycle 10,.cycle 12,.cancel 0 0,.cycle 9,.cycle
      11,.cancel 0 0,.cycle 8,.cycle 11,.insert 0 .positive,.cycle 10,.cycle 12,.insert 2 .positive,.cycle
      11,.cycle 13,.insert 1 .positive,.cycle 12,.cycle 11,.exposeCycle 1,.cycle 24,.cycle 14,.cycle
      9,.braid 0 0 0,.cycle 16,.cycle 11,.braid 0 0 0,.cycle 14,.cycle 10,.exposeCycle 1,.cycle 24,.cycle
      15,.cycle 7,.cancel 0 0,.cycle 16,.cycle 6,.cancel 0 0,.cycle 15,.cycle 5,.cancel 0 0,.cycle
      14,.cycle 5,.insert 0 .positive,.cycle 16,.cycle 2,.cancel 0 0,.cycle 17,.cycle 1,.cancel 0 0,.cycle
      16,.cancel 0 0,.cycle 15,.insert 2 .positive,.cycle 2,.cycle 16,.insert 1 .positive,.cycle 3,.cycle
      17,.insert 0 .positive,.cycle 4,.cycle 18,.cycle 21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1
      .positive,.cycle 3,.cycle 20,.exposeCycle 1,.cycle 24,.cycle 5,.cycle 18,.braid 0 0 0,.cycle
      7,.cycle 20,.braid 0 0 0,.cycle 5,.cycle 19,.exposeCycle 1,.cycle 24,.cycle 6,.cycle 16,.cancel 0
      0,.cycle 7,.cycle 15,.cancel 0 0,.cycle 6,.cycle 14,.cancel 0 0,.cycle 5,.cycle 14,.insert 0
      .positive,.cycle 7,.cycle 15,.insert 2 .positive,.cycle 8,.cycle 16,.insert 1 .positive,.cycle
      9,.cycle 14,.exposeCycle 1,.cycle 24,.cycle 11,.cycle 12,.braid 0 0 0,.cycle 13,.cycle 14,.braid 0 0
      0,.cycle 11,.cycle 13,.exposeCycle 1,.cycle 24,.cycle 12,.cycle 14,.insert 2 .positive,.cycle
      13,.cycle 15,.insert 1 .positive,.cycle 14,.cycle 13,.exposeCycle 1,.cycle 28,.cycle 16,.cycle
      11,.braid 0 0 0,.cycle 18,.cycle 13,.braid 0 0 0,.cycle 16,.cycle 12,.exposeCycle 1,.cycle 28,.cycle
      17,.cycle 9,.exposeCycle 1,.cycle 28,.cycle 20,.cycle 10,.braid 0 0 0,.cycle 19,.cycle 8,.cancel 0
      0,.cycle 19,.cycle 7,.cancel 0 0,.cycle 18,.cycle 3,.exposeCycle 1,.cycle 24,.cycle 22,.cycle
      4,.braid 0 0 0,.cycle 21,.cycle 2,.cancel 0 0,.cycle 21,.cycle 1,.cancel 0 0,.cycle 20,.cancel 0
      0,.cycle 19,.insert 2 .positive,.cycle 2,.cycle 20,.insert 1 .positive,.cycle 3,.cycle 21,.insert 0
      .positive,.cycle 4,.cycle 22,.cycle 21,.cancel 0 0,.cycle 2,.cycle 20,.cancel 0 0,.cycle 1,.cycle
      16,.exposeCycle 1,.cycle 20,.cycle 5,.cycle 17,.braid 0 0 0,.cycle 4,.cycle 15,.cancel 0 0,.cycle
      4,.cycle 14,.cancel 0 0,.cycle 3,.cycle 10,.cancel 0 0,.cycle 5,.cycle 9,.cancel 0 0,.cycle 4,.cycle
      5,.braid 0 0 0,.cycle 8,.cycle 7,.exposeCycle 1,.cycle 12,.cycle 6,.cycle 4,.exposeCycle 1,.cycle
      12,.cycle 9,.cycle 5,.braid 0 0 0,.cycle 8,.cycle 3,.braid 0 0 0,.cycle 10,.cycle 5,.exposeCycle
      1,.cycle 12,.cycle 8,.cycle 2,.cancel 0 0,.cycle 9,.cycle 1,.cancel 0 0,.cycle 8,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual10_checked : acceptsLong residual10 = true := by decide +kernel

private def residual12 : LongReplay :=
  ([1, 1, -2, 3, 3, -4, 3, -2, 1, -4, -3, -2], [
    .fixed 4 [
      .cycle 8,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 1,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 10,.exposeCycle 1,.cycle 11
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
      .cycle 4,.insert 1 .negative
    ],
    .fixed 4 [
      .cycle 8,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12
    ],
    .fixed 4 [
      .cycle 1,.insert 3 .negative
    ],
    .fixed 4 [
      .cycle 4,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 12,.insert 2 .negative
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
      .cycle 10,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 10
    ],
    .fixed 4 [
      .cycle 11,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 11,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 11,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 9,.cycle 2,.exposeCycle 1,.cycle 11,.cycle 10,.cycle 1,.exposeCycle 1,.cycle 11,.cycle
      11,.exposeCycle 1,.cycle 11
    ],
    .fixed 4 [
      .cycle 9,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 11,.cycle 10,.cycle 4,.insert 2
      .positive,.cycle 10,.cycle 5,.insert 1 .positive,.cycle 11,.cycle 3,.braid 0 0 0,.cycle 13,.cycle
      1,.braid 0 0 0,.cycle 15,.cycle 3,.exposeCycle 1,.cycle 15,.cycle 13,.exposeCycle 1,.cycle 15,.cycle
      1,.braid 0 0 0,.cycle 15
    ],
    .fixed 4 [
      .cycle 15,.cancel 0 0,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle 13,.cycle 12,.cycle 4,.insert 2
      .positive,.cycle 12,.cycle 5,.insert 1 .positive,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 15,.cycle
      1,.braid 0 0 0,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 17,.cycle 15,.exposeCycle 1,.cycle 17,.cycle
      1,.braid 0 0 0,.cycle 17
    ],
    .fixed 4 [
      .cycle 1,.braid 0 0 0,.cycle 17,.exposeCycle 1,.cycle 17,.cycle 3,.exposeCycle 1,.cycle 17,.cycle
      15,.cycle 1,.braid 0 0 0,.cycle 17,.cycle 5,.insert 2 .positive,.cycle 15,.cycle 3,.braid 0 0
      0,.cycle 17,.cycle 2,.exposeCycle 1,.cycle 19,.cycle 18,.braid 0 0 0,.cycle 4
    ],
    .trim 19 false,
    .fixed 3 [
      .cycle 3,.cycle 15,.cancel 0 0,.cycle 2,.cycle 14,.cancel 0 0,.cycle 1,.cycle 13,.cancel 0 0
    ],
    .fixed 3 [
      .cycle 12,.cycle 1,.braid 0 0 0,.cycle 12
    ],
    .fixed 3 [
      .cycle 3,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 9
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual12_checked : acceptsLong residual12 = true := by decide +kernel

private def residual20 : LongReplay :=
  ([1, -2, 1, -2, -3, -3, 4, -3, 2, -3, 4, 3], [
    .fixed 4 [
      .cycle 9,.cycle 2,.insert 2 .positive,.cycle 12,.braid 0 0 0
    ],
    .fixed 4 [
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 3,.cycle 2,.insert 1 .positive,.cycle 12,.braid 0 0 0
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
      .cycle 3,.cancel 0 0
    ],
    .fixed 4 [
      .cycle 2,.exposeCycle 1,.cycle 15,.cycle 14,.cycle 1,.exposeCycle 1,.cycle 15,.cycle 15,.exposeCycle
      1,.cycle 15
    ],
    .fixed 4 [
      .cycle 1,.cycle 2,.exposeCycle 1,.cycle 15,.cycle 14,.cycle 3,.insert 2 .negative,.cycle 15,.cycle
      4,.insert 3 .negative,.cycle 16
    ],
    .fixed 4 [
      .cycle 20,.insert 3 .positive,.cycle 2,.cycle 21,.insert 2 .positive,.cycle 3,.cycle 22,.insert 1
      .positive,.cycle 4,.cycle 23,.insert 0 .positive,.cycle 5,.cycle 24,.cycle 23,.exposeCycle 1,.cycle
      27,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 27,.cycle 4,.cycle 25,.braid 0 0 0,.cycle 3,.cycle
      22,.braid 0 0 0,.cycle 6,.cycle 21,.exposeCycle 1,.cycle 27,.cycle 7,.cycle 24,.exposeCycle 1,.cycle
      27,.cycle 4,.cycle 22,.braid 0 0 0,.cycle 6,.cycle 20,.braid 0 0 0,.cycle 8,.cycle 25,.exposeCycle
      1,.cycle 27,.cycle 3,.cycle 24,.exposeCycle 1,.cycle 27,.cycle 4,.cycle 22,.exposeCycle 1,.cycle
      27,.cycle 6,.cycle 23,.exposeCycle 1,.cycle 27,.cycle 5,.cycle 24,.insert 3 .positive,.cycle
      6,.cycle 25,.insert 2 .positive,.cycle 7,.cycle 26,.insert 1 .positive,.cycle 8,.cycle
      23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle 24,.exposeCycle 1,.cycle 33,.cycle 10,.cycle
      22,.exposeCycle 1,.cycle 33,.cycle 12,.cycle 20,.braid 0 0 0,.cycle 14,.cycle 22,.braid 0 0 0,.cycle
      12,.cycle 24,.braid 0 0 0,.cycle 10,.cycle 23,.exposeCycle 1,.cycle 33,.cycle 11,.cycle
      21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle 22,.exposeCycle 1,.cycle 33,.cycle 12,.cycle 18,.braid
      0 0 0,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 33,.cycle 17,.cycle 20,.exposeCycle 1,.cycle
      33,.cycle 14,.cycle 18,.braid 0 0 0,.cycle 16,.cycle 16,.braid 0 0 0,.cycle 18,.cycle
      21,.exposeCycle 1,.cycle 33,.cycle 13,.cycle 20,.exposeCycle 1,.cycle 33,.cycle 14,.cycle
      18,.exposeCycle 1,.cycle 33,.cycle 16,.cycle 19,.exposeCycle 1,.cycle 33,.cycle 15,.cycle 15,.braid
      0 0 0,.cycle 19,.cycle 14,.exposeCycle 1,.cycle 33,.cycle 20,.cycle 17,.exposeCycle 1,.cycle
      33,.cycle 17,.cycle 15,.braid 0 0 0,.cycle 19,.cycle 13,.braid 0 0 0,.cycle 21,.cycle
      18,.exposeCycle 1,.cycle 33,.cycle 16,.cycle 17,.exposeCycle 1,.cycle 33,.cycle 17,.cycle
      15,.exposeCycle 1,.cycle 33,.cycle 19,.cycle 16,.exposeCycle 1,.cycle 33,.cycle 18,.cycle
      12,.exposeCycle 1,.cycle 33,.cycle 22,.cycle 13,.exposeCycle 1,.cycle 33,.cycle 21,.cycle 14,.braid
      0 0 0,.cycle 20,.cycle 11,.cancel 0 0,.cycle 21,.cycle 14,.insert 2 .positive,.cycle 20,.cycle
      15,.insert 1 .positive,.cycle 21,.cycle 13,.exposeCycle 1,.cycle 35,.cycle 23,.cycle 11,.braid 0 0
      0,.cycle 25,.cycle 13,.braid 0 0 0,.cycle 23,.cycle 12,.exposeCycle 1,.cycle 35,.cycle 24,.cycle
      8,.cancel 0 0,.cycle 26,.cycle 7,.cancel 0 0,.cycle 25,.cycle 6,.cancel 0 0,.cycle 24,.cycle
      7,.insert 1 .positive,.cycle 25,.cycle 8,.insert 0 .positive,.cycle 26,.cycle 6,.braid 0 0 0,.cycle
      28,.cycle 3,.cancel 0 0,.cycle 29,.cycle 2,.cancel 0 0,.cycle 28,.cycle 1,.cancel 0 0,.cycle
      27,.cancel 0 0,.cycle 26,.insert 3 .positive,.cycle 2,.cycle 27,.insert 2 .positive,.cycle 3,.cycle
      28,.insert 1 .positive,.cycle 4,.cycle 29,.insert 0 .positive,.cycle 5,.cycle 30,.cycle
      29,.exposeCycle 1,.cycle 33,.cycle 5,.cycle 30,.braid 0 0 0,.cycle 4,.cycle 32,.exposeCycle 1,.cycle
      33,.cycle 2,.cycle 28,.cancel 0 0,.cycle 4,.cycle 27,.cancel 0 0,.cycle 3,.cycle 29,.insert 2
      .positive,.cycle 3,.cycle 30,.insert 1 .positive,.cycle 4,.cycle 31,.insert 0 .positive,.cycle
      5,.cycle 28,.exposeCycle 1,.cycle 35,.cycle 8,.cycle 29,.braid 0 0 0,.cycle 7,.cycle 27,.braid 0 0
      0,.cycle 9,.cycle 29,.exposeCycle 1,.cycle 35,.cycle 7,.cycle 25,.cancel 0 0,.cycle 9,.cycle
      24,.cancel 0 0,.cycle 8,.cycle 23,.cancel 0 0,.cycle 7,.cycle 18,.cancel 0 0,.cycle 10,.cycle
      17,.cancel 0 0,.cycle 9,.cycle 19,.insert 2 .positive,.cycle 9,.cycle 20,.insert 1 .positive,.cycle
      10,.cycle 21,.insert 0 .positive,.cycle 11,.cycle 18,.exposeCycle 1,.cycle 31,.cycle 14,.cycle
      19,.braid 0 0 0,.cycle 13,.cycle 17,.braid 0 0 0,.cycle 15,.cycle 19,.exposeCycle 1,.cycle 31,.cycle
      13,.cycle 15,.cancel 0 0,.cycle 15,.cycle 14,.cancel 0 0,.cycle 14,.cycle 16,.insert 2
      .positive,.cycle 14,.cycle 17,.insert 1 .positive,.cycle 15,.cycle 18,.insert 0 .positive,.cycle
      16,.cycle 15,.exposeCycle 1,.cycle 33,.cycle 19,.cycle 16,.braid 0 0 0,.cycle 18,.cycle 14,.braid 0
      0 0,.cycle 20,.cycle 16,.exposeCycle 1,.cycle 33,.cycle 18,.cycle 12,.exposeCycle 1,.cycle 33,.cycle
      22,.cycle 13,.braid 0 0 0,.cycle 21,.cycle 15,.exposeCycle 1,.cycle 33,.cycle 19,.cycle 11,.braid 0
      0 0,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 33,.cycle 24,.cycle 9,.exposeCycle 1,.cycle 33,.cycle
      25,.cycle 8,.exposeCycle 1,.cycle 33,.cycle 26,.cycle 13,.exposeCycle 1,.cycle 33,.cycle 21,.cycle
      11,.braid 0 0 0,.cycle 23,.cycle 10,.exposeCycle 1,.cycle 33,.cycle 24,.cycle 14,.exposeCycle
      1,.cycle 33,.cycle 20,.cycle 13,.exposeCycle 1,.cycle 33,.cycle 21,.cycle 11,.braid 0 0 0,.cycle
      23,.cycle 9,.braid 0 0 0,.cycle 25,.cycle 11,.exposeCycle 1,.cycle 33,.cycle 23,.cycle 7,.braid 0 0
      0,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 33,.cycle 25,.cycle 10,.exposeCycle 1,.cycle 33,.cycle
      24,.cycle 6,.exposeCycle 1,.cycle 33,.cycle 28,.cycle 5,.exposeCycle 1,.cycle 33,.cycle 29,.cycle
      7,.braid 0 0 0,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 33,.cycle 25,.cycle 6,.exposeCycle 1,.cycle
      33,.cycle 28,.cycle 7,.braid 0 0 0,.cycle 27,.cycle 4,.exposeCycle 1,.cycle 33,.cycle 30,.cycle
      5,.braid 0 0 0,.cycle 29,.cycle 7,.exposeCycle 1,.cycle 33,.cycle 27,.cycle 3,.cancel 0 0,.cycle
      29,.cycle 2,.cancel 0 0,.cycle 28,.cycle 1,.cancel 0 0,.cycle 27,.cancel 0 0,.cycle 3,.cycle
      1,.braid 0 0 0,.cycle 25,.exposeCycle 1,.cycle 25,.cycle 3,.exposeCycle 1,.cycle 25,.cycle 23,.cycle
      1,.braid 0 0 0,.cycle 25,.cycle 5,.insert 2 .positive,.cycle 23,.cycle 3,.braid 0 0 0,.cycle
      25,.cycle 2,.exposeCycle 1,.cycle 27,.cycle 26,.braid 0 0 0,.cycle 4
    ],
    .trim 27 false,
    .fixed 3 [
      .cycle 3,.cycle 23,.cancel 0 0,.cycle 2,.cycle 22,.cancel 0 0,.cycle 1,.cycle 21,.cancel 0 0,.cycle
      21,.insert 2 .positive,.cycle 2,.cycle 22,.insert 1 .positive,.cycle 3,.cycle 23,.insert 0
      .positive,.cycle 4,.cycle 24,.cycle 23,.cancel 0 0,.cycle 2,.cycle 22,.cancel 0 0,.cycle 1,.cycle
      23,.insert 1 .positive,.cycle 2,.cycle 24,.insert 0 .positive,.cycle 3,.cycle 22,.braid 0 0 0,.cycle
      5,.cycle 24,.insert 2 .positive,.cycle 5,.cycle 25,.insert 1 .positive,.cycle 6,.cycle
      23,.exposeCycle 1,.cycle 30,.cycle 8,.cycle 21,.braid 0 0 0,.cycle 10,.cycle 23,.braid 0 0 0,.cycle
      8,.cycle 22,.exposeCycle 1,.cycle 30,.cycle 9,.cycle 19,.cancel 0 0,.cycle 10,.cycle 18,.cancel 0
      0,.cycle 9,.cycle 17,.cancel 0 0,.cycle 8,.cycle 17,.insert 0 .positive,.cycle 10,.cycle
      14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle 15,.braid 0 0 0,.cycle 12,.cycle 13,.cancel 0 0,.cycle
      12,.cycle 12,.cancel 0 0,.cycle 11,.cycle 11,.cancel 0 0,.cycle 10,.cycle 11,.insert 0
      .positive,.cycle 12,.cycle 8,.cancel 0 0,.cycle 13,.cycle 7,.cancel 0 0,.cycle 12,.cycle 6,.cancel 0
      0,.cycle 11,.cycle 6,.insert 0 .positive,.cycle 13,.cycle 7,.insert 2 .positive,.cycle 14,.cycle
      8,.insert 1 .positive,.cycle 15,.cycle 6,.exposeCycle 1,.cycle 22,.cycle 17,.cycle 4,.braid 0 0
      0,.cycle 19,.cycle 6,.braid 0 0 0,.cycle 17,.cycle 5,.exposeCycle 1,.cycle 22,.cycle 18,.cycle
      2,.cancel 0 0,.cycle 19,.cycle 1,.cancel 0 0,.cycle 18,.cancel 0 0,.cycle 17,.insert 2
      .positive,.cycle 2,.cycle 18,.insert 1 .positive,.cycle 3,.cycle 19,.insert 0 .positive,.cycle
      4,.cycle 20,.cycle 19,.braid 0 0 0,.cycle 4,.cycle 18,.exposeCycle 1,.cycle 22,.cycle 5,.cycle
      21,.exposeCycle 1,.cycle 22,.cycle 2,.cycle 19,.braid 0 0 0,.cycle 4,.cycle 17,.braid 0 0 0,.cycle
      6,.cycle 19,.exposeCycle 1,.cycle 22,.cycle 4,.cycle 16,.cancel 0 0,.cycle 5,.cycle 15,.cancel 0
      0,.cycle 4,.cycle 11,.exposeCycle 1,.cycle 18,.cycle 8,.cycle 12,.braid 0 0 0,.cycle 7,.cycle
      10,.braid 0 0 0,.cycle 9,.cycle 12,.exposeCycle 1,.cycle 18,.cycle 7,.cycle 9,.exposeCycle 1,.cycle
      18,.cycle 10,.cycle 10,.braid 0 0 0,.cycle 9,.cycle 8,.exposeCycle 1,.cycle 18,.cycle 11,.cycle
      9,.braid 0 0 0,.cycle 10,.cycle 7,.cancel 0 0,.cycle 10,.cycle 6,.cancel 0 0,.cycle 9,.cycle
      2,.cancel 0 0,.cycle 11,.cycle 1,.cancel 0 0,.cycle 10,.cancel 0 0
    ]
  ])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem residual20_checked : acceptsLong residual20 = true := by decide +kernel

def part1 : List LongReplay := [residual8, residual10, residual12, residual20]

theorem part1_checked : part1.all acceptsLong = true := by
  simp only [part1, List.all_cons, List.all_nil, Bool.true_and,
    residual8_checked, residual10_checked, residual12_checked, residual20_checked]

end Jones.FiveStrandTwelve.FullOrder
