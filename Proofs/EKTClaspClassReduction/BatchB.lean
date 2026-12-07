import Proofs.EKTClaspClassReduction.Certificate

namespace Jones.EKT

open GaussReidemeister

private def certificate6 : ClaspCertificate :=
  ⟨[-2, -2, -2, -2, 1, 3, 2, 1, 1, 3, 2],
    [0, 32, 64, 96, 128, 161, 193, 226, 258, 290, 323, 355, 447, 444, 441, 442, 439, 436, 418, 417,
     420, 423, 426, 425, 428, 431, 434, 433, 440, 443, 446, 445, 354, 321, 289, 256, 225, 194, 163,
     131, 99, 67, 35, 3, 438, 437, 435, 432, 429, 430, 427, 424, 421, 422, 419, 416, 2, 33, 66, 97,
     130, 162, 195, 227, 259, 291, 322, 353, 415, 412, 409, 410, 407, 404, 386, 385, 388, 391, 394,
     393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 257, 224, 192, 160, 129, 98, 65,
     34, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [16, 24, 37, 105, 103, 97, 79, 81, 87, 89, 95, 101, 107, 40, 33, 31, 26, 22, 99, 93, 91, 85,
     83, 77, 1, 7, 9, 15, 20, 39, 42, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 35, 29, 18, 13, 11,
     5, 3, 64, 62, 56, 54, 48, 46],
    [.move (.triangle 15 0 42), .move (.triangle 29 2 12), .move (.triangle 41 0 14),
     .move (.bigon 26 6), .move (.triangle 26 0 36), .move (.triangle 25 10 37),
     .move (.triangle 12 38 24), .move (.bigon 3 18), .move (.triangle 33 0 25),
     .move (.triangle 34 10 24), .move (.triangle 12 22 36), .move (.bigon 17 2),
     .move (.triangle 12 33 21), .move (.triangle 22 10 32), .move (.triangle 23 0 31),
     .move (.triangle 24 30 36), .move (.triangle 24 37 29), .move (.triangle 24 28 38),
     .move (.triangle 24 39 27), .move (.triangle 24 26 40), .move (.curl 1), .move (.bigon 9 16),
     .move (.triangle 27 8 0), .move (.triangle 12 1 28), .move (.triangle 35 9 21),
     .move (.triangle 11 20 0), .move (.triangle 29 18 2), .move (.bigon 11 19),
     .move (.triangle 25 1 15), .move (.triangle 9 0 16), .move (.triangle 17 7 31),
     .move (.bigon 20 12), .move (.triangle 23 14 2), .move (.triangle 9 15 1),
     .move (.triangle 0 7 16), .move (.bigon 13 21), .move (.triangle 15 6 23),
     .move (.triangle 22 5 17), .move (.bigon 10 8), .move (.triangle 16 2 10),
     .move (.triangle 17 9 4), .move (.bigon 4 25), .move (.triangle 4 0 10), .move (.bigon 22 14),
     .move (.bigon 23 5), .move (.curl 24), .move (.bigon 0 15), .move (.curl 7)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate6_checked : certificate6.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate7 : ClaspCertificate :=
  ⟨[2, 1, 1, -3, -3, -3, -3, 2, 1, 3, 2],
    [0, 32, 65, 96, 128, 160, 192, 224, 256, 289, 321, 354, 445, 446, 443, 440, 433, 434, 431, 428,
     425, 426, 423, 420, 417, 418, 436, 439, 442, 441, 444, 447, 355, 323, 290, 258, 225, 193, 161,
     129, 97, 64, 33, 2, 416, 419, 422, 421, 424, 427, 430, 429, 432, 435, 437, 438, 3, 35, 67, 99,
     130, 163, 194, 227, 259, 291, 322, 353, 415, 412, 409, 410, 407, 404, 386, 385, 388, 391, 394,
     393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 257, 226, 195, 162, 131, 98, 66,
     34, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [4, 10, 32, 41, 107, 101, 95, 89, 87, 81, 79, 97, 103, 105, 36, 29, 8, 6, 3, 77, 83, 85, 91,
     93, 99, 13, 19, 21, 27, 38, 43, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 34, 31, 25, 23, 17,
     15, 1, 64, 62, 56, 54, 48, 46],
    [.move (.triangle 28 14 42), .move (.triangle 30 2 40), .move (.bigon 6 18),
     .move (.triangle 37 2 29), .move (.triangle 39 14 27), .move (.bigon 17 5),
     .move (.triangle 26 14 36), .move (.triangle 27 2 35), .move (.triangle 28 34 40),
     .move (.triangle 28 41 33), .move (.triangle 28 32 42), .move (.triangle 28 43 31),
     .move (.triangle 28 30 44), .move (.curl 4), .move (.triangle 26 15 1),
     .move (.triangle 27 43 16), .move (.bigon 10 16), .move (.triangle 30 11 1),
     .move (.bigon 2 26), .move (.triangle 26 35 9), .move (.bigon 25 1), .move (.triangle 23 5 14),
     .move (.bigon 24 9), .move (.triangle 18 12 26), .move (.bigon 11 23),
     .move (.triangle 15 23 9), .move (.bigon 22 12), .move (.triangle 13 9 19),
     .move (.bigon 13 21), .move (.triangle 9 15 5), .move (.bigon 20 14), .move (.triangle 8 4 1),
     .move (.bigon 8 7), .move (.bigon 15 19), .move (.curl 3), .move (.curl 0)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate7_checked : certificate7.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate8 : ClaspCertificate :=
  ⟨[2, 1, 1, 3, 2, 1, 3, -2, -2, -2, -2],
    [0, 32, 65, 96, 128, 160, 193, 225, 258, 289, 322, 353, 415, 412, 409, 410, 407, 404, 386, 385,
     388, 391, 394, 393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 256, 224, 192, 161,
     130, 99, 67, 35, 3, 438, 437, 435, 432, 429, 430, 427, 424, 421, 422, 419, 416, 2, 33, 64, 97,
     129, 162, 194, 227, 259, 291, 323, 355, 447, 444, 441, 442, 439, 436, 418, 417, 420, 423, 426,
     425, 428, 431, 434, 433, 440, 443, 446, 445, 354, 321, 290, 257, 226, 195, 163, 131, 98, 66,
     34, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [5, 11, 20, 31, 33, 39, 41, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 22, 18, 15, 99, 93, 91, 85,
     83, 77, 2, 7, 9, 16, 24, 105, 103, 97, 79, 81, 87, 89, 95, 101, 107, 43, 37, 35, 29, 26, 13,
     0, 64, 62, 56, 54, 48, 46],
    [.rotate 28, .move (.triangle 43 0 27), .move (.triangle 28 1 16), .move (.triangle 15 1 29),
     .move (.triangle 30 1 14), .move (.triangle 13 1 31), .move (.bigon 26 6), .rotate 39,
     .move (.triangle 1 24 34), .move (.triangle 1 35 23), .move (.triangle 1 22 36),
     .move (.triangle 1 37 21), .move (.triangle 2 20 13), .move (.triangle 1 12 38),
     .move (.bigon 4 24), .rotate 21, .move (.triangle 32 0 8), .move (.triangle 7 1 17),
     .move (.triangle 18 1 6), .move (.triangle 5 1 19), .move (.triangle 20 1 4),
     .move (.triangle 3 1 21), .move (.curl 7), .rotate 39, .insertCurl 2 false true false,
     .move (.triangle 44 0 30), .move (.triangle 31 0 43), .move (.triangle 42 0 32),
     .move (.triangle 33 0 41), .move (.triangle 40 0 34), .move (.bigon 25 26), .rotate 33,
     .move (.triangle 1 20 12), .move (.triangle 1 11 21), .move (.triangle 0 22 9),
     .move (.bigon 3 0), .rotate 29, .insertCurl 2 true true true, .move (.triangle 0 38 20),
     .move (.triangle 0 21 37), .move (.triangle 0 36 22), .move (.triangle 0 23 35),
     .move (.triangle 0 34 24), .move (.bigon 24 17), .rotate 23, .move (.triangle 30 0 12),
     .move (.triangle 11 0 31), .move (.triangle 32 0 10), .move (.triangle 9 0 33),
     .move (.triangle 34 0 8), .move (.curl 8), .rotate 26, .insertCurl 2 true true false,
     .move (.triangle 0 34 24), .move (.triangle 0 25 33), .move (.triangle 0 32 26),
     .move (.triangle 0 27 31), .move (.triangle 1 11 28), .move (.triangle 0 30 12),
     .move (.bigon 24 23), .rotate 19, .insertCurl 2 false true true, .move (.triangle 32 0 16),
     .move (.triangle 17 0 31), .move (.triangle 30 0 18), .move (.triangle 19 0 29),
     .move (.triangle 28 0 20), .move (.bigon 18 23), .rotate 23, .move (.triangle 8 0 18),
     .move (.triangle 17 0 9), .move (.triangle 10 0 16), .move (.triangle 15 0 11),
     .insertCurl 2 false true true, .move (.triangle 30 0 15), .move (.triangle 14 0 29),
     .move (.bigon 5 10), .rotate 23, .move (.triangle 0 22 10), .move (.triangle 0 9 23),
     .move (.triangle 0 24 8), .move (.triangle 0 7 25), .move (.triangle 0 26 6),
     .move (.bigon 15 23), .move (.curl 9), .move (.bigon 14 22), .move (.bigon 21 13),
     .move (.bigon 12 20), .move (.bigon 19 11), .rotate 4, .move (.bigon 2 16), .move (.curl 1)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate8_checked : certificate8.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate9 : ClaspCertificate :=
  ⟨[2, 1, 3, 2, 1, 1, -3, -3, -3, -3, 2],
    [0, 32, 65, 97, 130, 162, 194, 227, 258, 291, 322, 353, 415, 412, 409, 410, 407, 404, 386, 385,
     388, 391, 394, 393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 256, 224, 192, 161,
     128, 96, 64, 33, 2, 416, 419, 422, 421, 424, 427, 430, 429, 432, 435, 437, 438, 3, 35, 67, 98,
     129, 160, 193, 225, 257, 289, 321, 354, 445, 446, 443, 440, 433, 434, 431, 428, 425, 426, 423,
     420, 417, 418, 436, 439, 442, 441, 444, 447, 355, 323, 290, 259, 226, 195, 163, 131, 99, 66,
     34, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [4, 13, 27, 29, 35, 37, 43, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 22, 16, 6, 3, 77, 83, 85,
     91, 93, 99, 10, 15, 18, 20, 41, 107, 101, 95, 89, 87, 81, 79, 97, 103, 105, 39, 33, 31, 25, 8,
     1, 64, 62, 56, 54, 48, 46],
    [.rotate 45, .move (.triangle 36 0 10), .move (.triangle 28 1 9), .move (.triangle 37 0 27),
     .move (.triangle 26 0 38), .move (.triangle 8 2 18), .move (.triangle 19 2 7),
     .move (.triangle 6 2 20), .move (.triangle 21 2 5), .move (.triangle 4 2 22), .move (.curl 6),
     .rotate 33, .move (.triangle 1 27 45), .move (.triangle 0 46 12), .move (.triangle 0 11 47),
     .move (.triangle 0 48 10), .move (.triangle 0 9 49), .move (.triangle 0 50 8), .move (.curl 4),
     .rotate 42, .move (.triangle 1 34 9), .insertBigon 0 42 true false true,
     .move (.triangle 2 44 35), .move (.triangle 1 34 46), .move (.triangle 1 47 33),
     .move (.triangle 1 32 48), .move (.triangle 1 49 31), .move (.triangle 0 29 50),
     .move (.bigon 0 1), .move (.triangle 0 39 47), .move (.triangle 0 48 38), .move (.curl 27),
     .rotate 45, .insertCurl 2 true true true, .move (.triangle 0 48 30), .move (.triangle 0 31 47),
     .move (.triangle 0 46 32), .move (.triangle 0 33 45), .move (.triangle 0 44 34),
     .move (.bigon 29 17), .rotate 33, .move (.triangle 24 1 39), .move (.triangle 40 0 12),
     .move (.triangle 11 0 41), .move (.triangle 42 0 10), .move (.triangle 9 0 43),
     .move (.triangle 44 0 8), .move (.curl 7), .rotate 33, .insertCurl 2 true true false,
     .move (.triangle 0 44 28), .move (.triangle 0 29 43), .move (.triangle 0 42 30),
     .move (.triangle 0 31 41), .move (.triangle 0 40 32), .move (.bigon 29 25), .rotate 31,
     .move (.triangle 36 0 10), .move (.triangle 9 0 37), .move (.triangle 38 0 8),
     .move (.triangle 7 0 39), .move (.triangle 40 0 6), .move (.curl 5), .rotate 32,
     .insertCurl 2 false true true, .move (.triangle 40 0 24), .move (.triangle 25 0 39),
     .move (.triangle 38 0 26), .move (.triangle 27 0 37), .move (.triangle 36 0 28),
     .move (.bigon 18 29), .rotate 17, .insertCurl 2 false true false, .move (.triangle 38 0 24),
     .move (.triangle 25 0 37), .move (.triangle 36 0 26), .move (.triangle 27 0 35),
     .move (.triangle 34 0 28), .move (.bigon 26 29), .rotate 27, .move (.triangle 1 11 19),
     .move (.triangle 0 20 9), .move (.bigon 20 2), .rotate 14, .move (.triangle 0 26 10),
     .move (.triangle 0 9 27), .move (.triangle 0 28 8), .move (.triangle 0 7 29),
     .move (.triangle 0 30 6), .move (.curl 8), .rotate 23, .insertCurl 2 true true false,
     .move (.triangle 0 30 20), .move (.triangle 0 21 29), .move (.triangle 0 28 22),
     .move (.triangle 0 23 27), .move (.triangle 1 9 24), .move (.triangle 0 26 10),
     .move (.bigon 29 21), .rotate 9, .move (.triangle 7 0 19), .move (.triangle 20 0 6),
     .move (.triangle 5 0 21), .move (.triangle 22 0 4), .move (.triangle 3 0 23),
     .move (.bigon 9 15), .move (.curl 28), .move (.bigon 14 22), .move (.bigon 23 13),
     .move (.bigon 12 24), .move (.bigon 19 11), .rotate 5, .move (.bigon 16 3), .move (.curl 10)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate9_checked : certificate9.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

private def certificate10 : ClaspCertificate :=
  ⟨[2, 1, 3, 2, 2, -1, -1, -1, -1, 3, 3],
    [0, 32, 65, 97, 130, 161, 192, 225, 256, 289, 321, 353, 415, 412, 409, 410, 407, 404, 386, 385,
     388, 391, 394, 393, 396, 399, 402, 401, 408, 411, 414, 413, 352, 320, 288, 257, 224, 193, 160,
     128, 96, 64, 33, 2, 416, 419, 422, 421, 424, 427, 430, 429, 432, 435, 437, 438, 3, 35, 67, 98,
     129, 162, 194, 226, 258, 290, 323, 354, 445, 446, 443, 440, 433, 434, 431, 428, 425, 426, 423,
     420, 417, 418, 436, 439, 442, 441, 444, 447, 355, 322, 291, 259, 227, 195, 163, 131, 99, 66,
     34, 1, 406, 405, 403, 400, 397, 398, 395, 392, 389, 390, 387, 384],
    [4, 13, 19, 21, 27, 29, 35, 74, 68, 66, 44, 50, 52, 58, 60, 70, 72, 33, 31, 25, 23, 6, 3, 77,
     83, 85, 91, 93, 99, 10, 15, 17, 36, 42, 107, 101, 95, 89, 87, 81, 79, 97, 103, 105, 40, 38, 8,
     1, 64, 62, 56, 54, 48, 46],
    [.move (.bigon 8 18), .move (.bigon 17 7), .move (.bigon 10 26), .move (.bigon 25 9),
     .move (.bigon 24 2), .move (.triangle 4 10 28), .move (.triangle 4 29 9),
     .move (.triangle 4 8 30), .move (.triangle 4 31 7), .move (.triangle 4 6 32), .move (.curl 6),
     .move (.triangle 10 31 3), .move (.triangle 10 4 30), .move (.triangle 10 29 5),
     .move (.triangle 10 6 28), .move (.triangle 10 27 7), .move (.triangle 11 8 25),
     .move (.bigon 1 0), .move (.curl 5), .move (.bigon 19 15), .move (.bigon 14 20),
     .move (.bigon 21 13), .move (.bigon 12 22), .move (.bigon 23 11), .move (.bigon 4 16),
     .move (.curl 3)]⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem certificate10_checked : certificate10.check = true := by
  apply ClaspCertificate.certify <;> decide +kernel

def claspCertificatesB : List ClaspCertificate :=
  [certificate6, certificate7, certificate8, certificate9, certificate10]

theorem claspCertificatesB_checked : claspCertificatesB.all ClaspCertificate.check = true := by
  simp only [claspCertificatesB, List.all_cons, List.all_nil,
    certificate6_checked, certificate7_checked, certificate8_checked,
    certificate9_checked, certificate10_checked, Bool.and_self]

end Jones.EKT
