import Proofs.EKTClaspClassReduction.Certificate

namespace Jones.EKT

open GaussReidemeister

private def certificate1 : ClaspCertificate :=
  ⟨[2, 1, -2, -2, -2, 1, 2, 3, 2],
    [0, 32, 65, 98, 129, 162, 194, 225, 257, 290, 381, 382, 379, 376, 369, 370, 367, 364, 361, 362,
     359, 356, 353, 354, 372, 375, 378, 377, 380, 383, 291, 259, 226, 193, 160, 128, 96, 64, 33, 2,
     352, 355, 358, 357, 360, 363, 366, 365, 368, 371, 373, 374, 3, 35, 67, 99, 131, 163, 195, 227,
     258, 289, 351, 348, 345, 346, 343, 340, 322, 321, 324, 327, 330, 329, 332, 335, 338, 337, 344,
     347, 350, 349, 288, 256, 224, 192, 161, 130, 97, 66, 34, 1, 342, 341, 339, 336, 333, 334, 331,
     328, 325, 326, 323, 320],
    [4, 11, 13, 19, 26, 33, 99, 93, 87, 81, 79, 73, 71, 89, 95, 97, 28, 24, 21, 6, 3, 69, 75, 77,
     83, 85, 91, 30, 35, 66, 60, 58, 36, 42, 44, 50, 52, 62, 64, 23, 17, 15, 9, 1, 56, 54, 48, 46,
     40, 38],
    [.rotate 26, .move (.triangle 1 39 29), .move (.triangle 0 30 37), .move (.bigon 22 7),
     .move (.bigon 6 24), .rotate 32, .insertCurl 2 true true false, .move (.triangle 0 42 6),
     .move (.triangle 0 7 41), .move (.triangle 0 40 8), .move (.triangle 0 9 39),
     .move (.triangle 0 38 10), .move (.bigon 24 23), .rotate 23, .move (.triangle 19 0 8),
     .move (.triangle 7 1 29), .move (.triangle 30 1 6), .move (.triangle 5 1 31),
     .move (.triangle 32 1 4), .move (.triangle 3 1 33), .move (.curl 2), .rotate 32,
     .insertCurl 2 true true true, .move (.triangle 0 38 8), .move (.triangle 0 9 37),
     .move (.triangle 0 36 10), .move (.triangle 0 11 35), .move (.triangle 0 34 12),
     .move (.bigon 22 15), .rotate 22, .insertCurl 3 true false false, .move (.triangle 2 4 34),
     .move (.triangle 2 33 5), .move (.triangle 2 6 32), .move (.triangle 2 31 7),
     .move (.triangle 0 28 20), .move (.triangle 1 19 30), .move (.bigon 1 18), .rotate 25,
     .move (.triangle 28 0 22), .move (.triangle 21 0 29), .move (.triangle 30 0 20),
     .move (.triangle 19 0 31), .move (.triangle 32 0 18), .move (.curl 3), .rotate 22,
     .insertCurl 2 false true true, .move (.triangle 32 0 6), .move (.triangle 7 0 31),
     .move (.triangle 30 0 8), .move (.triangle 9 0 29), .move (.triangle 28 0 10),
     .move (.bigon 16 23), .rotate 23, .move (.triangle 21 0 25), .move (.triangle 26 0 20),
     .move (.triangle 19 0 27), .move (.triangle 28 0 18), .move (.curl 22), .rotate 15,
     .move (.triangle 0 22 18), .move (.triangle 0 17 23), .move (.triangle 0 24 16),
     .move (.triangle 0 15 25), .move (.triangle 0 26 14), .move (.bigon 13 17), .move (.curl 4),
     .move (.bigon 8 14), .move (.bigon 9 21), .move (.bigon 20 10), .move (.bigon 11 19),
     .rotate 4, .move (.bigon 0 12), .move (.curl 5)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate1_checked : certificate1.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate2 : ClaspCertificate :=
  ⟨[2, 1, 3, -2, -2, -2, 1, 2, 3],
    [0, 32, 65, 97, 130, 161, 194, 226, 257, 289, 351, 348, 345, 346, 343, 340, 322, 321, 324, 327,
     330, 329, 332, 335, 338, 337, 344, 347, 350, 349, 288, 256, 224, 193, 162, 129, 98, 67, 35, 3,
     374, 373, 371, 368, 365, 366, 363, 360, 357, 358, 355, 352, 2, 33, 64, 96, 128, 160, 192, 225,
     258, 291, 383, 380, 377, 378, 375, 372, 354, 353, 356, 359, 362, 361, 364, 367, 370, 369, 376,
     379, 382, 381, 290, 259, 227, 195, 163, 131, 99, 66, 34, 1, 342, 341, 339, 336, 333, 334, 331,
     328, 325, 326, 323, 320],
    [5, 15, 17, 23, 31, 66, 60, 58, 36, 42, 44, 50, 52, 62, 64, 26, 21, 19, 13, 11, 91, 85, 83, 77,
     75, 69, 2, 7, 24, 29, 32, 97, 95, 89, 71, 73, 79, 81, 87, 93, 99, 34, 9, 0, 56, 54, 48, 46,
     40, 38],
    [.move (.bigon 24 8), .move (.triangle 19 37 30), .move (.triangle 31 38 25),
     .move (.triangle 24 38 32), .move (.triangle 33 38 23), .move (.triangle 22 38 34),
     .move (.triangle 35 37 20), .move (.curl 23), .move (.bigon 2 0), .move (.triangle 4 26 14),
     .move (.bigon 5 16), .move (.triangle 12 22 2), .move (.bigon 15 4), .move (.triangle 1 18 9),
     .move (.bigon 6 22), .move (.triangle 2 8 22), .move (.bigon 21 13), .move (.triangle 2 18 8),
     .move (.bigon 12 20), .move (.triangle 2 6 16), .move (.bigon 19 11), .move (.triangle 2 12 6),
     .move (.bigon 10 18), .move (.triangle 2 4 10), .move (.curl 3), .move (.bigon 17 9),
     .move (.bigon 7 14), .move (.curl 1)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate2_checked : certificate2.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate3 : ClaspCertificate :=
  ⟨[3, 2, 1, -2, -2, -2, 1, 3, 2],
    [0, 32, 64, 97, 130, 161, 194, 226, 259, 291, 383, 380, 377, 378, 375, 372, 354, 353, 356, 359,
     362, 361, 364, 367, 370, 369, 376, 379, 382, 381, 290, 257, 225, 192, 160, 128, 96, 65, 34, 3,
     374, 373, 371, 368, 365, 366, 363, 360, 357, 358, 355, 352, 2, 35, 67, 99, 131, 163, 195, 227,
     258, 289, 351, 348, 345, 346, 343, 340, 322, 321, 324, 327, 330, 329, 332, 335, 338, 337, 344,
     347, 350, 349, 288, 256, 224, 193, 162, 129, 98, 66, 33, 1, 342, 341, 339, 336, 333, 334, 331,
     328, 325, 326, 323, 320],
    [8, 15, 17, 23, 29, 97, 95, 89, 71, 73, 79, 81, 87, 93, 99, 32, 25, 10, 7, 2, 91, 85, 83, 77,
     75, 69, 0, 31, 34, 66, 60, 58, 36, 42, 44, 50, 52, 62, 64, 27, 21, 19, 13, 5, 56, 54, 48, 46,
     40, 38],
    [.rotate 42, .move (.triangle 25 0 8), .move (.triangle 7 1 39), .move (.triangle 40 1 6),
     .move (.triangle 5 1 41), .move (.triangle 42 1 4), .move (.triangle 3 1 43), .move (.curl 3),
     .rotate 42, .insertCurl 2 true true true, .move (.triangle 0 48 8), .move (.triangle 0 9 47),
     .move (.triangle 0 46 10), .move (.triangle 0 11 45), .move (.triangle 0 44 12),
     .move (.bigon 25 15), .rotate 38, .move (.triangle 0 23 33), .move (.triangle 0 32 24),
     .insertBigon 0 39 true true false, .move (.triangle 2 43 33), .move (.triangle 2 32 44),
     .move (.triangle 2 45 31), .move (.triangle 2 30 46), .move (.triangle 2 47 29),
     .move (.triangle 1 28 41), .move (.bigon 7 8), .move (.triangle 0 44 36), .move (.curl 26),
     .rotate 36, .move (.triangle 0 6 32), .move (.triangle 0 33 5), .move (.triangle 0 4 34),
     .move (.triangle 0 35 3), .move (.triangle 0 2 36), .move (.curl 0), .rotate 35,
     .insertCurl 2 false true false, .move (.triangle 42 0 8), .move (.triangle 9 0 41),
     .move (.triangle 40 0 10), .move (.triangle 11 0 39), .move (.triangle 38 0 12),
     .move (.bigon 23 26), .rotate 30, .move (.triangle 13 1 33), .move (.triangle 34 0 28),
     .move (.triangle 27 0 35), .move (.triangle 36 0 26), .move (.triangle 25 0 37),
     .move (.triangle 38 0 24), .move (.curl 4), .rotate 20, .move (.triangle 0 32 26),
     .move (.triangle 0 25 33), .move (.triangle 0 34 24), .move (.triangle 0 23 35),
     .move (.triangle 0 36 22), .move (.curl 25), .insertCurl 3 true false true,
     .move (.triangle 2 4 18), .move (.triangle 2 17 5), .move (.triangle 2 6 16),
     .move (.triangle 2 15 7), .move (.triangle 1 9 14), .move (.bigon 16 25), .rotate 8,
     .move (.triangle 19 0 8), .move (.triangle 7 1 27), .move (.triangle 28 1 6),
     .move (.triangle 5 1 29), .move (.triangle 30 1 4), .move (.triangle 3 1 31),
     .move (.triangle 32 0 18), .move (.curl 5), .move (.curl 14), .rotate 6,
     .move (.triangle 7 0 11), .move (.triangle 12 0 6), .move (.triangle 5 0 13),
     .move (.triangle 14 0 4), .move (.triangle 3 0 15), .move (.bigon 2 22), .move (.curl 24),
     .move (.bigon 9 17), .move (.bigon 18 10), .move (.bigon 11 19), .move (.bigon 20 12),
     .rotate 7, .move (.bigon 13 21), .move (.curl 1), .move (.curl 6)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate3_checked : certificate3.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate4 : ClaspCertificate :=
  ⟨[3, 2, 1, 3, -2, -2, -2, 1, 2],
    [0, 32, 64, 97, 129, 162, 193, 226, 258, 289, 351, 348, 345, 346, 343, 340, 322, 321, 324, 327,
     330, 329, 332, 335, 338, 337, 344, 347, 350, 349, 288, 256, 225, 194, 161, 130, 99, 67, 35, 2,
     352, 355, 358, 357, 360, 363, 366, 365, 368, 371, 373, 374, 3, 34, 65, 96, 128, 160, 192, 224,
     257, 290, 381, 382, 379, 376, 369, 370, 367, 364, 361, 362, 359, 356, 353, 354, 372, 375, 378,
     377, 380, 383, 291, 259, 227, 195, 163, 131, 98, 66, 33, 1, 342, 341, 339, 336, 333, 334, 331,
     328, 325, 326, 323, 320],
    [9, 19, 21, 27, 35, 66, 60, 58, 36, 42, 44, 50, 52, 62, 64, 30, 25, 23, 17, 15, 0, 69, 75, 77,
     83, 85, 91, 2, 6, 11, 28, 33, 99, 93, 87, 81, 79, 73, 71, 89, 95, 97, 13, 4, 56, 54, 48, 46,
     40, 38],
    [.move (.triangle 4 30 14), .move (.bigon 6 16), .move (.triangle 12 26 2), .move (.bigon 15 5),
     .move (.triangle 18 12 30), .move (.triangle 18 29 13), .move (.triangle 18 14 28),
     .move (.triangle 18 27 15), .move (.triangle 18 16 26), .move (.curl 0),
     .move (.triangle 1 20 9), .move (.triangle 10 31 21), .move (.triangle 29 22 11),
     .move (.triangle 12 22 28), .move (.triangle 27 22 13), .move (.triangle 14 22 26),
     .move (.triangle 25 22 15), .move (.bigon 7 22), .move (.curl 23), .move (.triangle 19 26 15),
     .move (.triangle 14 26 20), .move (.triangle 21 26 13), .move (.triangle 12 26 22),
     .move (.triangle 23 25 10), .move (.curl 24), .move (.bigon 3 1), .move (.triangle 2 8 22),
     .move (.bigon 17 13), .move (.triangle 2 18 8), .move (.bigon 12 18), .move (.triangle 2 6 16),
     .move (.bigon 19 11), .move (.triangle 2 12 6), .move (.bigon 10 20), .move (.triangle 2 4 10),
     .move (.curl 4), .move (.bigon 21 9), .move (.bigon 8 14), .move (.curl 2)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate4_checked : certificate4.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate5 : ClaspCertificate :=
  ⟨[-1, -1, -1, -1, 3, 3, 2, 2, 1, 3, 2],
    [0, 33, 64, 97, 128, 160, 192, 224, 256, 289, 321, 354, 445, 446, 443, 440, 433, 434, 431, 428,
     425, 426, 423, 420, 417, 418, 436, 439, 442, 441, 444, 447, 355, 323, 290, 258, 225, 194, 163,
     130, 98, 66, 34, 2, 416, 419, 422, 421, 424, 427, 430, 429, 432, 435, 437, 438, 3, 35, 67, 99,
     131, 162, 195, 227, 259, 291, 322, 353, 415, 412, 409, 410, 407, 404, 386, 385, 388, 391, 394,
     393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 257, 226, 193, 161, 129, 96, 65,
     32, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [3, 5, 11, 13, 32, 41, 107, 101, 95, 89, 87, 81, 79, 97, 103, 105, 36, 29, 27, 22, 16, 77, 83,
     85, 91, 93, 99, 18, 20, 38, 43, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 34, 31, 25, 15, 9, 7,
     1, 64, 62, 56, 54, 48, 46],
    [.rotate 3, .insertBigon 0 14 false false false, .move (.triangle 42 2 16),
     .move (.triangle 18 1 43), .move (.bigon 8 3), .move (.triangle 28 1 13),
     .insertCurl 3 false false false, .move (.triangle 4 2 14), .move (.triangle 19 0 29),
     .move (.triangle 28 0 20), .move (.triangle 13 2 5), .move (.triangle 27 1 12),
     .move (.triangle 6 2 26), .move (.triangle 25 2 7), .move (.triangle 8 2 24),
     .move (.triangle 23 2 9), .move (.triangle 11 1 22), .move (.bigon 29 28),
     .move (.bigon 27 10), .rotate 9, .insertBigon 47 26 false true true, .move (.triangle 42 1 30),
     .move (.triangle 31 1 41), .move (.triangle 40 1 32), .move (.triangle 16 3 26),
     .move (.triangle 25 3 17), .move (.triangle 18 2 33), .move (.triangle 34 3 24),
     .move (.triangle 23 3 35), .move (.triangle 36 3 22), .move (.triangle 21 3 37),
     .move (.triangle 38 2 19), .move (.bigon 9 7), .move (.bigon 28 26), .rotate 26,
     .move (.triangle 6 0 32), .move (.triangle 33 0 5), .move (.triangle 4 0 34),
     .move (.triangle 35 0 3), .move (.triangle 2 0 36), .move (.curl 0), .rotate 35,
     .insertCurl 2 true true true, .move (.triangle 0 42 8), .move (.triangle 0 9 41),
     .move (.triangle 0 40 10), .move (.triangle 0 11 39), .move (.triangle 0 38 12),
     .move (.bigon 28 17), .rotate 31, .move (.triangle 0 34 28), .move (.triangle 0 27 35),
     .move (.triangle 0 36 26), .move (.triangle 0 25 37), .move (.triangle 0 38 24),
     .move (.curl 4), .rotate 28, .insertCurl 2 true true false, .move (.triangle 0 38 6),
     .move (.triangle 0 7 37), .move (.triangle 0 36 8), .move (.triangle 0 9 35),
     .move (.triangle 0 34 10), .move (.bigon 28 25), .rotate 28, .move (.triangle 30 0 24),
     .move (.triangle 23 0 31), .move (.triangle 32 0 22), .move (.triangle 21 0 33),
     .move (.triangle 34 0 20), .move (.curl 1), .rotate 24, .insertCurl 3 false true true,
     .move (.triangle 34 0 6), .move (.triangle 7 0 33), .move (.triangle 32 0 8),
     .move (.triangle 9 0 31), .move (.triangle 30 0 10), .move (.bigon 18 28), .rotate 25,
     .move (.triangle 26 0 22), .move (.triangle 21 0 27), .move (.triangle 28 0 20),
     .move (.triangle 19 0 29), .move (.triangle 30 0 18), .move (.curl 5), .rotate 15,
     .move (.triangle 0 24 20), .move (.triangle 0 19 25), .move (.triangle 0 26 18),
     .move (.triangle 0 17 27), .move (.triangle 0 28 16), .move (.bigon 15 19), .move (.curl 2),
     .move (.bigon 24 16), .move (.bigon 11 23), .move (.bigon 22 12), .move (.bigon 13 21),
     .rotate 7, .move (.bigon 20 14), .move (.curl 27), .move (.curl 6)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate5_checked : certificate5.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

def claspCertificatesA : List ClaspCertificate :=
  [certificate1, certificate2, certificate3, certificate4, certificate5]

theorem claspCertificatesA_checked : claspCertificatesA.all ClaspCertificate.check = true := by
  simp only [claspCertificatesA, List.all_cons, List.all_nil,
    certificate1_checked, certificate2_checked, certificate3_checked,
    certificate4_checked, certificate5_checked, Bool.and_self]

end Jones.EKT
