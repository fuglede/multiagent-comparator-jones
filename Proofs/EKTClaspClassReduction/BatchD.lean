import Proofs.EKTClaspClassReduction.Certificate

namespace Jones.EKT

open GaussReidemeister

private def certificate16 : ClaspCertificate :=
  ⟨[-1, -1, -1, -1, -1, 2, 3, 2, 2, 2, 1, 3, 2],
    [0, 33, 64, 97, 128, 161, 194, 227, 259, 291, 323, 355, 386, 417, 479, 476, 473, 474, 471, 468,
     450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 384, 352, 321, 290,
     257, 226, 195, 163, 131, 99, 67, 35, 3, 502, 501, 499, 496, 493, 494, 491, 488, 485, 486, 483,
     480, 2, 34, 66, 98, 130, 162, 193, 225, 258, 289, 322, 354, 387, 419, 511, 508, 505, 506, 503,
     500, 482, 481, 484, 487, 490, 489, 492, 495, 498, 497, 504, 507, 510, 509, 418, 385, 353, 320,
     288, 256, 224, 192, 160, 129, 96, 65, 32, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [3, 5, 11, 13, 19, 21, 24, 47, 50, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 43, 38, 32, 30, 26,
     107, 101, 99, 93, 91, 85, 23, 28, 34, 36, 45, 113, 111, 105, 87, 89, 95, 97, 103, 109, 115,
     48, 41, 17, 15, 9, 7, 1, 72, 70, 64, 62, 56, 54],
    [.rotate 45, .move (.triangle 21 0 31), .move (.triangle 30 0 22),
     .insertBigon 0 7 false true true, .move (.triangle 11 2 33), .move (.triangle 32 2 12),
     .move (.triangle 13 2 31), .move (.triangle 30 2 14), .move (.triangle 15 2 29),
     .move (.triangle 28 1 9), .move (.triangle 16 2 8), .move (.triangle 7 2 17),
     .move (.triangle 18 2 6), .move (.triangle 5 2 19), .move (.bigon 30 4), .move (.bigon 12 10),
     .move (.curl 29), .rotate 40, .insertBigon 2 25 false true false, .move (.triangle 13 2 27),
     .move (.triangle 26 2 14), .move (.triangle 15 2 25), .move (.triangle 32 0 42),
     .move (.triangle 24 2 16), .move (.triangle 41 0 33), .move (.triangle 34 1 17),
     .move (.triangle 23 2 35), .move (.triangle 36 2 22), .move (.triangle 21 2 37),
     .move (.triangle 38 2 20), .move (.triangle 18 1 39), .move (.bigon 28 29),
     .move (.bigon 11 9), .rotate 37, .move (.triangle 0 35 8), .move (.triangle 1 7 13),
     .move (.triangle 1 14 6), .move (.triangle 1 5 15), .move (.triangle 1 16 4),
     .move (.triangle 1 3 17), .move (.curl 7), .rotate 21, .move (.triangle 6 0 16),
     .move (.triangle 17 0 5), .move (.triangle 4 0 18), .move (.triangle 19 0 3),
     .move (.triangle 2 0 20), .move (.curl 0), .rotate 39, .insertCurl 2 false true false,
     .move (.triangle 44 0 30), .move (.triangle 31 0 43), .move (.triangle 42 0 32),
     .move (.triangle 33 0 41), .move (.triangle 40 0 34), .move (.bigon 27 31), .rotate 33,
     .move (.triangle 1 23 35), .move (.triangle 0 36 8), .move (.triangle 0 7 37),
     .move (.triangle 0 38 6), .move (.triangle 0 5 39), .move (.triangle 0 40 4),
     .move (.triangle 1 3 22), .move (.curl 26), .move (.curl 8), .rotate 29,
     .insertCurl 2 true true true, .move (.triangle 0 38 20), .move (.triangle 0 21 37),
     .move (.triangle 0 36 22), .move (.triangle 0 23 35), .move (.triangle 0 34 24),
     .move (.bigon 31 19), .rotate 23, .move (.triangle 30 0 12), .move (.triangle 11 0 31),
     .move (.triangle 32 0 10), .move (.triangle 9 0 33), .move (.triangle 34 0 8), .move (.curl 1),
     .rotate 26, .insertCurl 2 true true false, .move (.triangle 0 34 24),
     .move (.triangle 0 25 33), .move (.triangle 0 32 26), .move (.triangle 0 27 31),
     .move (.triangle 1 11 28), .move (.triangle 0 30 12), .move (.bigon 31 25), .rotate 19,
     .insertCurl 2 false true true, .move (.triangle 32 0 16), .move (.triangle 17 0 31),
     .move (.triangle 30 0 18), .move (.triangle 19 0 29), .move (.triangle 28 0 20),
     .move (.bigon 20 31), .rotate 23, .move (.triangle 8 0 18), .move (.triangle 17 0 9),
     .move (.triangle 10 0 16), .move (.triangle 15 0 11), .insertCurl 2 false true true,
     .move (.triangle 30 0 15), .move (.triangle 14 0 29), .move (.bigon 6 3), .rotate 23,
     .move (.triangle 0 22 10), .move (.triangle 0 9 23), .move (.triangle 0 24 8),
     .move (.triangle 0 7 25), .move (.triangle 0 26 6), .move (.bigon 17 31), .move (.curl 2),
     .move (.bigon 16 24), .move (.bigon 23 15), .move (.bigon 14 22), .move (.bigon 21 13),
     .rotate 4, .move (.bigon 30 18), .move (.curl 5)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate16_checked : certificate16.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate17 : ClaspCertificate :=
  ⟨[1, -2, -2, -2, -2, -2, 3, 2, 1, 2, 1, 3, 2],
    [0, 33, 66, 97, 130, 161, 194, 227, 259, 291, 323, 355, 386, 417, 479, 476, 473, 474, 471, 468,
     450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 384, 352, 321, 290,
     258, 225, 193, 162, 129, 98, 65, 34, 2, 480, 483, 486, 485, 488, 491, 494, 493, 496, 499, 501,
     502, 3, 35, 67, 99, 131, 163, 195, 226, 257, 288, 320, 353, 385, 418, 509, 510, 507, 504, 497,
     498, 495, 492, 489, 490, 487, 484, 481, 482, 500, 503, 506, 505, 508, 511, 419, 387, 354, 322,
     289, 256, 224, 192, 160, 128, 96, 64, 32, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [0, 7, 9, 15, 17, 23, 25, 46, 51, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 42, 39, 28, 21, 19,
     13, 11, 5, 85, 91, 93, 99, 101, 107, 27, 30, 34, 40, 49, 115, 109, 103, 97, 95, 89, 87, 105,
     111, 113, 44, 37, 32, 2, 72, 70, 64, 62, 56, 54],
    [.rotate 47, .move (.triangle 30 2 46), .move (.triangle 18 1 47), .move (.bigon 8 28),
     .move (.triangle 17 0 27), .move (.triangle 26 0 18), .insertBigon 0 3 false true true,
     .move (.triangle 7 2 29), .move (.triangle 28 2 8), .move (.triangle 9 2 27),
     .move (.triangle 26 2 10), .move (.triangle 11 2 25), .move (.triangle 24 1 5),
     .move (.bigon 11 9), .move (.triangle 2 0 10), .move (.curl 28), .rotate 42,
     .insertBigon 2 19 false true false, .move (.triangle 21 2 11), .move (.triangle 30 0 40),
     .move (.triangle 39 0 31), .move (.triangle 12 2 20), .move (.triangle 32 1 13),
     .move (.triangle 19 2 33), .move (.triangle 34 2 18), .move (.triangle 17 2 35),
     .move (.triangle 36 2 16), .move (.triangle 14 1 37), .move (.bigon 27 30),
     .move (.bigon 12 10), .rotate 45, .move (.triangle 1 37 25), .move (.triangle 1 24 38),
     .move (.triangle 1 39 23), .move (.triangle 1 22 40), .move (.triangle 1 41 21),
     .move (.triangle 0 42 8), .move (.triangle 0 7 43), .move (.triangle 0 44 6),
     .move (.triangle 0 5 45), .move (.triangle 0 46 4), .move (.triangle 1 3 20), .move (.curl 26),
     .move (.curl 7), .move (.bigon 5 20), .move (.bigon 19 4), .rotate 30,
     .insertCurl 2 false false false, .move (.triangle 3 1 13), .move (.triangle 12 1 4),
     .move (.triangle 5 1 11), .move (.triangle 10 1 6), .move (.triangle 26 0 9),
     .move (.triangle 8 0 25), .move (.bigon 32 21), .rotate 25, .move (.triangle 0 6 22),
     .move (.triangle 0 23 5), .move (.triangle 0 4 24), .move (.triangle 0 25 3),
     .move (.triangle 0 2 26), .move (.curl 3), .rotate 27, .move (.triangle 0 22 12),
     .move (.triangle 0 13 21), .move (.triangle 0 20 14), .move (.triangle 0 15 19),
     .insertCurl 2 true false true, .move (.triangle 1 3 18), .move (.triangle 0 20 4),
     .move (.bigon 29 1), .rotate 28, .insertCurl 2 false true true, .move (.triangle 30 0 8),
     .move (.triangle 9 0 29), .move (.triangle 28 0 10), .move (.triangle 11 0 27),
     .move (.triangle 26 0 12), .move (.bigon 0 33), .rotate 11, .move (.triangle 0 22 16),
     .move (.triangle 0 15 23), .move (.triangle 0 24 14), .move (.triangle 0 13 25),
     .move (.triangle 0 26 12), .move (.bigon 18 22), .move (.curl 2), .move (.bigon 13 32),
     .move (.bigon 23 17), .move (.bigon 16 24), .move (.bigon 25 15), .rotate 4,
     .move (.bigon 14 6), .move (.curl 31)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate17_checked : certificate17.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate18 : ClaspCertificate :=
  ⟨[1, 3, -2, -2, -2, -2, -2, 3, 2, 2, 1, 3, 2],
    [0, 33, 65, 98, 129, 162, 193, 226, 259, 291, 323, 355, 386, 417, 479, 476, 473, 474, 471, 468,
     450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 384, 352, 321, 290,
     257, 225, 194, 161, 130, 97, 66, 35, 3, 502, 501, 499, 496, 493, 494, 491, 488, 485, 486, 483,
     480, 2, 34, 67, 99, 131, 163, 195, 227, 258, 289, 322, 354, 387, 419, 511, 508, 505, 506, 503,
     500, 482, 481, 484, 487, 490, 489, 492, 495, 498, 497, 504, 507, 510, 509, 418, 385, 353, 320,
     288, 256, 224, 192, 160, 128, 96, 64, 32, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [0, 11, 13, 19, 21, 27, 29, 47, 50, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 43, 38, 32, 25, 23,
     17, 15, 9, 6, 107, 101, 99, 93, 91, 85, 4, 31, 34, 36, 45, 113, 111, 105, 87, 89, 95, 97, 103,
     109, 115, 48, 41, 2, 72, 70, 64, 62, 56, 54],
    [.rotate 37, .insertCurl 3 false true true, .move (.triangle 58 0 42),
     .move (.triangle 57 1 28), .move (.triangle 27 0 43), .move (.triangle 44 0 26),
     .move (.triangle 25 0 45), .move (.triangle 46 0 24), .move (.triangle 23 0 47),
     .insertCurl 4 false false false, .move (.triangle 5 3 13), .move (.triangle 50 1 58),
     .move (.triangle 51 2 6), .move (.triangle 12 3 52), .move (.triangle 53 3 11),
     .move (.triangle 10 3 54), .move (.triangle 55 3 9), .move (.triangle 7 2 56),
     .move (.bigon 30 28), .move (.bigon 9 29), .rotate 44, .move (.triangle 0 6 12),
     .move (.triangle 0 13 5), .move (.triangle 0 4 14), .move (.triangle 0 15 3),
     .move (.triangle 0 2 16), .move (.curl 1), .rotate 15, .insertCurl 4 false true false,
     .move (.triangle 52 0 38), .move (.triangle 39 0 51), .move (.triangle 50 0 40),
     .move (.triangle 41 0 49), .move (.triangle 48 0 42), .move (.bigon 27 28),
     .move (.triangle 41 0 17), .move (.triangle 42 1 29), .move (.triangle 16 0 30),
     .move (.triangle 31 0 15), .move (.triangle 14 0 32), .move (.triangle 33 0 13),
     .move (.triangle 12 0 34), .move (.triangle 11 1 43), .insertCurl 3 false true false,
     .move (.triangle 50 0 36), .move (.triangle 37 0 49), .move (.triangle 48 0 38),
     .move (.triangle 39 0 47), .move (.triangle 45 1 40), .move (.bigon 26 27), .rotate 39,
     .move (.triangle 1 37 25), .move (.triangle 1 24 38), .move (.triangle 1 39 23),
     .move (.triangle 1 22 40), .move (.triangle 1 41 21), .move (.triangle 0 42 8),
     .move (.triangle 0 7 43), .move (.triangle 0 44 6), .move (.triangle 0 5 45),
     .move (.triangle 0 46 4), .move (.triangle 1 3 20), .move (.curl 10), .move (.curl 8),
     .move (.bigon 6 20), .move (.bigon 19 5), .rotate 30, .insertCurl 2 false false false,
     .move (.triangle 3 1 13), .move (.triangle 12 1 4), .move (.triangle 5 1 11),
     .move (.triangle 10 1 6), .move (.triangle 26 0 9), .move (.triangle 8 0 25),
     .move (.bigon 26 25), .rotate 25, .move (.triangle 0 6 22), .move (.triangle 0 23 5),
     .move (.triangle 0 4 24), .move (.triangle 0 25 3), .move (.triangle 0 2 26), .move (.curl 4),
     .rotate 27, .move (.triangle 0 22 12), .move (.triangle 0 13 21), .move (.triangle 0 20 14),
     .move (.triangle 0 15 19), .insertCurl 2 true false true, .move (.triangle 1 3 18),
     .move (.triangle 0 20 4), .move (.bigon 12 2), .rotate 28, .insertCurl 2 false true true,
     .move (.triangle 30 0 8), .move (.triangle 9 0 29), .move (.triangle 28 0 10),
     .move (.triangle 11 0 27), .move (.triangle 26 0 12), .move (.bigon 0 26), .rotate 11,
     .move (.triangle 0 22 16), .move (.triangle 0 15 23), .move (.triangle 0 24 14),
     .move (.triangle 0 13 25), .move (.triangle 0 26 12), .move (.bigon 18 24), .move (.curl 3),
     .move (.bigon 13 25), .move (.bigon 23 17), .move (.bigon 16 22), .move (.bigon 21 15),
     .rotate 4, .move (.bigon 14 7), .move (.curl 11)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate18_checked : certificate18.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate19 : ClaspCertificate :=
  ⟨[2, 1, 2, 1, 2, 1, 3, 2, -1, -1, -1, -1, -1],
    [0, 32, 65, 98, 130, 161, 192, 224, 256, 289, 320, 353, 384, 417, 479, 476, 473, 474, 471, 468,
     450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 385, 352, 321, 288,
     257, 226, 195, 163, 131, 99, 67, 35, 3, 502, 501, 499, 496, 493, 494, 491, 488, 485, 486, 483,
     480, 2, 33, 64, 96, 129, 162, 194, 227, 259, 291, 323, 355, 387, 419, 511, 508, 505, 506, 503,
     500, 482, 481, 484, 487, 490, 489, 492, 495, 498, 497, 504, 507, 510, 509, 418, 386, 354, 322,
     290, 258, 225, 193, 160, 128, 97, 66, 34, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [5, 8, 19, 22, 35, 37, 43, 45, 51, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 49, 47, 41, 39, 33,
     31, 26, 107, 101, 99, 93, 91, 85, 2, 7, 12, 17, 24, 113, 111, 105, 87, 89, 95, 97, 103, 109,
     115, 29, 20, 14, 10, 0, 72, 70, 64, 62, 56, 54],
    [.move (.bigon 12 20), .move (.bigon 19 11), .rotate 26, .move (.triangle 26 0 14),
     .move (.triangle 40 1 13), .move (.triangle 27 0 39), .move (.bigon 28 3), .rotate 22,
     .move (.triangle 0 34 14), .move (.triangle 1 33 25), .move (.triangle 0 26 15),
     .move (.triangle 1 16 32), .move (.triangle 1 31 17), .move (.triangle 1 18 30),
     .move (.triangle 1 29 19), .move (.triangle 0 20 27), .move (.bigon 4 5), .rotate 10,
     .move (.triangle 1 20 12), .move (.bigon 6 26), .rotate 8, .move (.triangle 0 18 10),
     .move (.bigon 0 27), .move (.triangle 0 32 15), .move (.curl 21), .rotate 25,
     .insertCurl 2 true false false, .move (.triangle 1 3 13), .move (.triangle 1 12 4),
     .move (.triangle 1 5 11), .move (.triangle 1 10 6), .move (.triangle 0 24 9),
     .move (.triangle 0 8 23), .move (.bigon 7 26), .rotate 22, .move (.triangle 0 6 20),
     .move (.triangle 0 21 5), .move (.triangle 0 4 22), .move (.triangle 0 23 3),
     .move (.triangle 0 2 24), .move (.curl 10), .rotate 23, .move (.triangle 22 1 10),
     .move (.triangle 9 1 23), .move (.triangle 24 1 8), .move (.triangle 7 1 25),
     .move (.triangle 26 0 5), .move (.bigon 18 9), .move (.curl 2), .move (.bigon 25 17),
     .move (.bigon 16 24), .move (.bigon 23 15), .move (.bigon 14 22), .rotate 4,
     .move (.bigon 13 8), .move (.curl 1)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate19_checked : certificate19.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate20 : ClaspCertificate :=
  ⟨[2, 1, 3, 2, 2, 2, 3, 2, -1, -1, -1, -1, -1],
    [0, 32, 65, 97, 130, 161, 194, 227, 259, 291, 323, 355, 387, 419, 511, 508, 505, 506, 503, 500,
     482, 481, 484, 487, 490, 489, 492, 495, 498, 497, 504, 507, 510, 509, 418, 386, 354, 322, 290,
     258, 225, 193, 162, 129, 98, 67, 35, 3, 502, 501, 499, 496, 493, 494, 491, 488, 485, 486, 483,
     480, 2, 33, 64, 96, 128, 160, 192, 224, 256, 289, 320, 353, 384, 417, 479, 476, 473, 474, 471,
     468, 450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 385, 352, 321,
     288, 257, 226, 195, 163, 131, 99, 66, 34, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [5, 12, 18, 20, 24, 113, 111, 105, 87, 89, 95, 97, 103, 109, 115, 29, 22, 16, 14, 11, 107, 101,
     99, 93, 91, 85, 2, 7, 35, 37, 43, 45, 51, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 49, 47, 41,
     39, 33, 31, 26, 9, 0, 72, 70, 64, 62, 56, 54],
    [.move (.bigon 12 20), .move (.bigon 19 11), .move (.triangle 40 3 15), .move (.bigon 28 5),
     .move (.triangle 36 11 3), .move (.bigon 4 27), .move (.triangle 22 28 36),
     .move (.triangle 22 37 27), .move (.triangle 32 1 9), .move (.triangle 19 0 31),
     .move (.triangle 22 26 38), .move (.triangle 30 0 20), .move (.triangle 22 39 25),
     .move (.triangle 21 24 41), .move (.bigon 1 18), .move (.curl 10), .move (.triangle 26 20 0),
     .move (.triangle 26 35 21), .move (.triangle 26 22 34), .move (.triangle 26 33 23),
     .move (.triangle 26 24 32), .move (.curl 9), .move (.triangle 18 29 25),
     .move (.triangle 26 28 10), .move (.curl 6), .move (.triangle 8 2 12),
     .move (.triangle 9 11 26), .move (.curl 25), .move (.triangle 16 22 26),
     .move (.triangle 16 27 21), .move (.triangle 16 20 28), .move (.triangle 16 29 19),
     .move (.triangle 16 18 0), .move (.curl 8), .move (.triangle 23 21 9), .move (.curl 17),
     .move (.triangle 11 2 7), .move (.triangle 6 2 12), .move (.triangle 13 2 5),
     .move (.triangle 4 1 15), .move (.bigon 26 0), .move (.curl 3), .move (.bigon 13 21),
     .move (.bigon 22 14), .move (.bigon 15 23), .move (.bigon 24 16), .move (.curl 2),
     .move (.curl 7)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate20_checked : certificate20.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel


def claspCertificatesD : List ClaspCertificate :=
  [certificate16, certificate17, certificate18, certificate19, certificate20]

theorem claspCertificatesD_checked : claspCertificatesD.all ClaspCertificate.check = true := by
  simp only [claspCertificatesD, List.all_cons, List.all_nil,
    certificate16_checked, certificate17_checked, certificate18_checked,
    certificate19_checked, certificate20_checked, Bool.and_self]

end Jones.EKT
