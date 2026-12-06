import Proofs.EKTClaspClassReduction.Certificate

namespace Jones.EKT

open GaussReidemeister

private def certificate11 : ClaspCertificate :=
  ⟨[2, 1, 3, 2, 2, 3, -2, -2, -2, -2, 3],
    [0, 32, 65, 97, 130, 161, 193, 226, 257, 290, 321, 353, 415, 412, 409, 410, 407, 404, 386, 385,
     388, 391, 394, 393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 256, 224, 192, 160,
     128, 96, 64, 33, 2, 416, 419, 422, 421, 424, 427, 430, 429, 432, 435, 437, 438, 3, 35, 67, 98,
     129, 162, 195, 227, 259, 291, 323, 354, 445, 446, 443, 440, 433, 434, 431, 428, 425, 426, 423,
     420, 417, 418, 436, 439, 442, 441, 444, 447, 355, 322, 289, 258, 225, 194, 163, 131, 99, 66,
     34, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [4, 13, 19, 27, 29, 35, 37, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 6, 3, 77, 83, 85, 91, 93,
     99, 10, 15, 17, 20, 42, 107, 101, 95, 89, 87, 81, 79, 97, 103, 105, 40, 39, 33, 31, 25, 22, 8,
     1, 64, 62, 56, 54, 48, 46],
    [.move (.bigon 10 26), .rotate 27, .move (.triangle 25 0 13), .move (.triangle 12 0 26),
     .move (.triangle 27 0 11), .move (.triangle 10 0 28), .move (.bigon 25 5), .rotate 43,
     .move (.triangle 1 13 23), .move (.triangle 1 24 12), .move (.triangle 1 11 25),
     .move (.triangle 0 26 9), .move (.bigon 24 2), .rotate 35, .insertBigon 0 34 true false true,
     .move (.triangle 0 38 26), .move (.triangle 0 25 39), .move (.triangle 0 40 24),
     .move (.triangle 0 23 41), .move (.triangle 2 20 36), .move (.triangle 1 42 21),
     .move (.bigon 1 0), .move (.triangle 0 31 39), .move (.triangle 0 40 30), .move (.curl 24),
     .rotate 16, .move (.triangle 6 0 16), .move (.triangle 17 0 5), .move (.triangle 4 0 18),
     .move (.triangle 19 0 3), .move (.triangle 2 0 20), .move (.curl 6), .rotate 34,
     .insertCurl 2 true true false, .move (.triangle 0 38 28), .move (.triangle 0 29 37),
     .move (.triangle 0 36 30), .move (.triangle 0 31 35), .move (.triangle 1 13 32),
     .move (.triangle 0 34 14), .move (.bigon 26 19), .rotate 22, .insertCurl 2 true true true,
     .move (.triangle 0 36 18), .move (.triangle 0 19 35), .move (.triangle 0 34 20),
     .move (.triangle 0 21 33), .move (.triangle 0 32 22), .move (.bigon 26 17), .rotate 26,
     .move (.triangle 10 0 20), .move (.triangle 19 0 11), .move (.triangle 12 0 18),
     .move (.triangle 17 0 13), .insertCurl 2 false true true, .move (.triangle 34 0 17),
     .move (.triangle 16 0 33), .move (.bigon 25 9), .rotate 28, .insertBigon 0 18 true false false,
     .move (.triangle 2 20 5), .move (.triangle 2 4 19), .move (.triangle 1 18 22),
     .move (.triangle 1 23 17), .move (.triangle 1 16 24), .move (.triangle 0 26 15),
     .move (.bigon 8 27), .move (.curl 26), .rotate 28, .move (.triangle 24 0 10),
     .move (.triangle 9 0 25), .move (.triangle 26 0 8), .move (.triangle 7 0 27),
     .move (.triangle 28 0 6), .move (.curl 7), .rotate 10, .move (.triangle 22 1 18),
     .move (.triangle 17 1 23), .move (.triangle 24 1 16), .move (.triangle 15 1 25),
     .move (.triangle 26 0 13), .move (.bigon 15 28), .move (.curl 18), .move (.bigon 14 20),
     .move (.bigon 21 13), .move (.bigon 12 22), .move (.bigon 23 11), .rotate 4,
     .move (.bigon 16 3), .move (.curl 4)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate11_checked : certificate11.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate12 : ClaspCertificate :=
  ⟨[3, -2, -2, -2, -2, 3, 2, 2, 1, 3, 2],
    [0, 32, 64, 96, 128, 160, 192, 224, 256, 289, 321, 354, 445, 446, 443, 440, 433, 434, 431, 428,
     425, 426, 423, 420, 417, 418, 436, 439, 442, 441, 444, 447, 355, 323, 290, 258, 225, 194, 163,
     131, 99, 67, 35, 2, 416, 419, 422, 421, 424, 427, 430, 429, 432, 435, 437, 438, 3, 34, 65, 98,
     129, 162, 195, 227, 259, 291, 322, 353, 415, 412, 409, 410, 407, 404, 386, 385, 388, 391, 394,
     393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 257, 226, 193, 161, 130, 97, 66,
     33, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [32, 41, 107, 101, 95, 89, 87, 81, 79, 97, 103, 105, 36, 29, 27, 22, 0, 77, 83, 85, 91, 93, 99,
     2, 5, 11, 13, 19, 20, 38, 43, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 34, 31, 25, 17, 15, 9,
     7, 64, 62, 56, 54, 48, 46],
    [.rotate 11, .move (.triangle 18 0 44), .move (.triangle 30 1 43),
     .insertBigon 1 23 false false false, .move (.triangle 46 3 25), .move (.triangle 27 2 45),
     .move (.triangle 44 2 28), .move (.triangle 29 2 43), .move (.triangle 42 2 30),
     .move (.triangle 24 3 41), .move (.triangle 31 2 23), .move (.triangle 22 1 33),
     .move (.bigon 27 7), .move (.bigon 9 28), .rotate 40, .move (.triangle 26 0 36),
     .move (.triangle 35 0 27), .insertBigon 49 45 false false true, .move (.triangle 47 1 36),
     .move (.triangle 35 0 49), .move (.triangle 50 0 34), .move (.triangle 33 0 51),
     .move (.triangle 52 0 32), .move (.triangle 31 1 46), .move (.bigon 10 8), .move (.curl 27),
     .rotate 39, .insertBigon 1 37 true false true, .move (.triangle 3 39 10),
     .move (.triangle 2 9 41), .move (.triangle 2 42 8), .move (.triangle 2 7 43),
     .move (.triangle 2 44 6), .move (.triangle 3 5 38), .move (.triangle 2 37 45),
     .move (.triangle 2 46 36), .move (.triangle 1 47 20), .move (.triangle 2 35 21),
     .move (.triangle 1 48 34), .move (.triangle 1 33 49), .move (.triangle 0 50 31),
     .move (.bigon 1 30), .move (.curl 28), .move (.curl 29), .rotate 39, .move (.triangle 20 0 34),
     .move (.bigon 4 18), .rotate 30, .move (.triangle 28 0 10), .move (.bigon 17 3), .rotate 23,
     .insertBigon 0 24 true false false, .move (.triangle 2 21 26), .move (.triangle 1 28 20),
     .move (.triangle 1 19 29), .move (.triangle 1 30 18), .move (.triangle 1 17 31),
     .move (.triangle 2 25 16), .move (.bigon 6 5), .move (.bigon 25 27), .rotate 8,
     .move (.triangle 1 25 9), .move (.triangle 1 10 24), .move (.bigon 2 16), .move (.bigon 24 0),
     .move (.bigon 11 23), .move (.bigon 22 12), .move (.bigon 13 21), .move (.bigon 20 14),
     .rotate 6, .move (.bigon 15 19), .move (.curl 26), .move (.curl 28)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate12_checked : certificate12.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate13 : ClaspCertificate :=
  ⟨[-1, -1, -1, -1, -1, 2, 1, 3, 2, 1, 2, 1, 2],
    [0, 33, 64, 97, 128, 161, 194, 226, 259, 291, 323, 355, 387, 419, 511, 508, 505, 506, 503, 500,
     482, 481, 484, 487, 490, 489, 492, 495, 498, 497, 504, 507, 510, 509, 418, 385, 352, 320, 289,
     258, 227, 195, 163, 131, 99, 67, 35, 3, 502, 501, 499, 496, 493, 494, 491, 488, 485, 486, 483,
     480, 2, 34, 66, 98, 130, 162, 193, 224, 256, 288, 321, 354, 386, 417, 479, 476, 473, 474, 471,
     468, 450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 384, 353, 322,
     290, 257, 225, 192, 160, 129, 96, 65, 32, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [3, 5, 11, 13, 19, 21, 28, 113, 111, 105, 87, 89, 95, 97, 103, 109, 115, 48, 45, 38, 35, 30,
     107, 101, 99, 93, 91, 85, 23, 26, 36, 40, 50, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 47, 42,
     33, 24, 17, 15, 9, 7, 1, 72, 70, 64, 62, 56, 54],
    [.rotate 5, .insertCurl 3 false false false, .move (.triangle 4 2 12), .move (.triangle 18 1 5),
     .move (.triangle 11 2 19), .move (.triangle 20 2 10), .move (.triangle 9 2 21),
     .move (.triangle 22 2 8), .move (.triangle 6 1 23), .move (.bigon 29 28), .move (.bigon 7 5),
     .rotate 34, .insertBigon 0 19 false true false, .move (.triangle 23 2 39),
     .move (.triangle 38 2 24), .move (.triangle 25 2 37), .move (.triangle 36 2 26),
     .move (.triangle 27 2 35), .move (.triangle 34 1 21), .move (.triangle 20 2 28),
     .move (.bigon 4 28), .move (.bigon 8 6), .rotate 26, .move (.triangle 0 6 38),
     .move (.triangle 0 39 5), .move (.triangle 0 4 40), .move (.triangle 0 41 3),
     .move (.triangle 0 2 42), .move (.curl 9), .rotate 41, .insertCurl 2 false true false,
     .move (.triangle 46 0 6), .move (.triangle 7 0 45), .move (.triangle 44 0 8),
     .move (.triangle 9 0 43), .move (.triangle 42 0 10), .move (.bigon 27 30), .rotate 28,
     .move (.triangle 6 0 30), .move (.triangle 31 0 5), .move (.triangle 4 0 32),
     .move (.triangle 33 0 3), .move (.triangle 2 0 34), .move (.curl 0), .rotate 33,
     .insertCurl 2 true true true, .move (.triangle 0 42 10), .move (.triangle 0 11 41),
     .move (.triangle 0 40 12), .move (.triangle 0 13 39), .move (.triangle 0 38 14),
     .move (.bigon 30 19), .rotate 24, .move (.triangle 18 0 8), .move (.triangle 7 1 37),
     .move (.triangle 38 0 19), .move (.curl 25), .rotate 28, .move (.triangle 32 0 24),
     .move (.triangle 23 0 33), .move (.triangle 34 0 22), .move (.triangle 21 0 35),
     .move (.triangle 36 0 20), .move (.curl 1), .rotate 24, .insertCurl 2 false true true,
     .move (.triangle 36 0 8), .move (.triangle 9 0 35), .move (.triangle 34 0 10),
     .move (.triangle 11 0 33), .move (.triangle 32 0 12), .move (.bigon 20 30), .rotate 26,
     .move (.triangle 0 25 29), .move (.triangle 0 30 24), .move (.triangle 0 23 31),
     .move (.triangle 0 32 22), .move (.curl 12), .rotate 20, .insertCurl 2 false false false,
     .move (.triangle 3 1 13), .move (.triangle 12 1 4), .move (.triangle 5 1 11),
     .move (.triangle 10 1 6), .move (.triangle 24 0 9), .move (.triangle 8 0 23),
     .move (.bigon 30 26), .rotate 28, .move (.triangle 0 24 18), .move (.triangle 0 17 25),
     .move (.triangle 0 26 16), .move (.triangle 0 15 27), .move (.triangle 0 28 14),
     .move (.curl 2), .rotate 18, .move (.triangle 1 22 10), .move (.triangle 1 9 23),
     .move (.triangle 1 24 8), .move (.triangle 1 7 25), .move (.triangle 0 26 5),
     .move (.bigon 16 3), .move (.curl 10), .move (.bigon 17 21), .move (.bigon 22 18),
     .move (.bigon 13 23), .move (.bigon 24 14), .rotate 4, .move (.bigon 11 15), .move (.curl 29)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate13_checked : certificate13.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate14 : ClaspCertificate :=
  ⟨[-1, -1, -1, -1, -1, 2, 1, 3, 2, 1, 2, 1, 3],
    [0, 33, 64, 97, 128, 161, 194, 226, 259, 291, 323, 355, 387, 418, 509, 510, 507, 504, 497, 498,
     495, 492, 489, 490, 487, 484, 481, 482, 500, 503, 506, 505, 508, 511, 419, 386, 354, 321, 288,
     256, 224, 193, 162, 130, 98, 66, 34, 2, 480, 483, 486, 485, 488, 491, 494, 493, 496, 499, 501,
     502, 3, 35, 67, 99, 131, 163, 195, 227, 258, 289, 320, 352, 385, 417, 479, 476, 473, 474, 471,
     468, 450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 384, 353, 322,
     290, 257, 225, 192, 160, 129, 96, 65, 32, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [3, 5, 11, 13, 19, 20, 29, 50, 115, 109, 103, 97, 95, 89, 87, 105, 111, 113, 48, 41, 36, 27,
     22, 85, 91, 93, 99, 101, 107, 31, 34, 38, 44, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 46, 43,
     32, 25, 17, 15, 9, 7, 1, 72, 70, 64, 62, 56, 54],
    [.move (.bigon 12 28), .rotate 5, .move (.triangle 19 1 8), .move (.triangle 7 0 13),
     .move (.triangle 14 0 6), .move (.triangle 5 0 15), .move (.triangle 16 0 4),
     .move (.triangle 3 0 17), .move (.bigon 5 7), .move (.curl 27), .rotate 30,
     .insertBigon 0 22 false false true, .move (.triangle 24 2 30), .move (.triangle 31 2 23),
     .move (.triangle 22 2 32), .move (.triangle 33 2 21), .move (.triangle 20 2 34),
     .move (.triangle 35 1 26), .move (.bigon 6 8), .move (.bigon 4 28), .rotate 29,
     .move (.triangle 0 38 34), .move (.triangle 0 33 39), .move (.triangle 0 40 32),
     .move (.triangle 0 31 41), .move (.triangle 0 42 30), .move (.curl 9), .rotate 36,
     .move (.triangle 40 0 19), .move (.curl 21), .rotate 33, .insertCurl 2 false false false,
     .move (.triangle 3 1 13), .move (.triangle 12 1 4), .move (.triangle 5 1 11),
     .move (.triangle 10 1 6), .move (.triangle 28 0 9), .move (.triangle 8 0 27),
     .move (.bigon 28 26), .rotate 28, .move (.triangle 6 0 24), .move (.triangle 25 0 5),
     .move (.triangle 4 0 26), .move (.triangle 27 0 3), .move (.triangle 2 0 28), .move (.curl 0),
     .rotate 30, .move (.triangle 0 24 14), .move (.triangle 0 15 23), .move (.triangle 0 22 16),
     .move (.triangle 0 17 21), .insertCurl 2 true false true, .move (.triangle 1 3 20),
     .move (.triangle 0 22 4), .move (.bigon 11 3), .rotate 31, .insertCurl 2 true true true,
     .move (.triangle 0 34 10), .move (.triangle 0 11 33), .move (.triangle 0 32 12),
     .move (.triangle 0 13 31), .move (.triangle 0 30 14), .move (.bigon 29 19), .rotate 15,
     .insertBigon 31 18 true true true, .move (.triangle 1 26 22), .insertCurl 4 true false false,
     .move (.triangle 3 5 13), .move (.triangle 3 12 6), .move (.triangle 3 7 11),
     .move (.triangle 2 25 8), .move (.triangle 2 9 26), .move (.bigon 31 25), .move (.bigon 2 30),
     .rotate 28, .move (.triangle 24 0 16), .move (.triangle 15 0 25), .move (.triangle 26 0 14),
     .move (.triangle 13 0 27), .move (.triangle 28 0 12), .move (.curl 1), .rotate 16,
     .move (.triangle 22 1 12), .move (.triangle 11 1 23), .move (.triangle 24 1 10),
     .move (.triangle 9 1 25), .move (.triangle 26 0 7), .move (.bigon 17 29), .move (.curl 20),
     .move (.bigon 24 18), .move (.bigon 13 23), .move (.bigon 22 14), .move (.bigon 16 28),
     .rotate 4, .move (.bigon 10 15), .move (.curl 27)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate14_checked : certificate14.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate15 : ClaspCertificate :=
  ⟨[-1, -1, -1, -1, -1, 2, 1, 3, 2, 2, 1, 3, 3],
    [0, 33, 64, 97, 128, 161, 194, 226, 259, 291, 323, 355, 386, 419, 511, 508, 505, 506, 503, 500,
     482, 481, 484, 487, 490, 489, 492, 495, 498, 497, 504, 507, 510, 509, 418, 387, 354, 322, 289,
     258, 227, 195, 163, 131, 99, 67, 35, 3, 502, 501, 499, 496, 493, 494, 491, 488, 485, 486, 483,
     480, 2, 34, 66, 98, 130, 162, 193, 224, 256, 288, 320, 353, 385, 417, 479, 476, 473, 474, 471,
     468, 450, 449, 452, 455, 458, 457, 460, 463, 466, 465, 472, 475, 478, 477, 416, 384, 352, 321,
     290, 257, 225, 192, 160, 129, 96, 65, 32, 1, 470, 469, 467, 464, 461, 462, 459, 456, 453, 454,
     451, 448],
    [3, 5, 11, 13, 19, 21, 28, 46, 48, 113, 111, 105, 87, 89, 95, 97, 103, 109, 115, 50, 44, 37,
     35, 30, 107, 101, 99, 93, 91, 85, 23, 26, 40, 82, 76, 74, 52, 58, 60, 66, 68, 78, 80, 42, 39,
     33, 24, 17, 15, 9, 7, 1, 72, 70, 64, 62, 56, 54],
    [.move (.bigon 28 12), .move (.bigon 11 27), .move (.bigon 7 26), .rotate 33,
     .move (.triangle 31 1 17), .move (.triangle 18 1 30), .move (.triangle 29 1 19),
     .move (.triangle 20 1 28), .move (.triangle 27 1 21), .move (.triangle 22 0 25),
     .move (.bigon 8 6), .rotate 22, .move (.triangle 40 0 19), .move (.curl 25), .rotate 33,
     .insertCurl 2 false false false, .move (.triangle 3 1 13), .move (.triangle 12 1 4),
     .move (.triangle 5 1 11), .move (.triangle 10 1 6), .move (.triangle 28 0 9),
     .move (.triangle 8 0 27), .move (.bigon 25 5), .rotate 28, .move (.triangle 6 0 24),
     .move (.triangle 25 0 5), .move (.triangle 4 0 26), .move (.triangle 27 0 3),
     .move (.triangle 2 0 28), .move (.curl 0), .rotate 30, .move (.triangle 0 24 14),
     .move (.triangle 0 15 23), .move (.triangle 0 22 16), .move (.triangle 0 17 21),
     .insertCurl 2 true false true, .move (.triangle 1 3 20), .move (.triangle 0 22 4),
     .move (.bigon 10 3), .rotate 31, .insertCurl 2 true true true, .move (.triangle 0 34 10),
     .move (.triangle 0 11 33), .move (.triangle 0 32 12), .move (.triangle 0 13 31),
     .move (.triangle 0 30 14), .move (.bigon 26 19), .rotate 15, .insertBigon 31 18 true true true,
     .move (.triangle 1 26 22), .insertCurl 4 true false false, .move (.triangle 3 5 13),
     .move (.triangle 3 12 6), .move (.triangle 3 7 11), .move (.triangle 2 25 8),
     .move (.triangle 2 9 26), .move (.bigon 28 21), .move (.bigon 2 27), .rotate 28,
     .move (.triangle 24 0 16), .move (.triangle 15 0 25), .move (.triangle 26 0 14),
     .move (.triangle 13 0 27), .move (.triangle 28 0 12), .move (.curl 1), .rotate 16,
     .move (.triangle 22 1 12), .move (.triangle 11 1 23), .move (.triangle 24 1 10),
     .move (.triangle 9 1 25), .move (.triangle 26 0 7), .move (.bigon 17 26), .move (.curl 20),
     .move (.bigon 22 18), .move (.bigon 13 23), .move (.bigon 24 14), .move (.bigon 16 25),
     .rotate 4, .move (.bigon 9 15), .move (.curl 4)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate15_checked : certificate15.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

def claspCertificatesC : List ClaspCertificate :=
  [certificate11, certificate12, certificate13, certificate14, certificate15]

theorem claspCertificatesC_checked : claspCertificatesC.all ClaspCertificate.check = true := by
  simp only [claspCertificatesC, List.all_cons, List.all_nil,
    certificate11_checked, certificate12_checked, certificate13_checked,
    certificate14_checked, certificate15_checked, Bool.and_self]

end Jones.EKT
