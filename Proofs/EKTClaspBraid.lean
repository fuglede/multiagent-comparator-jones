import Proofs.EKTClaspUnitCandidate
import Proofs.EKTClaspUnknotReduction
import Proofs.GaussBraidClosure

/-! A braid realization of the 31-crossing EKT clasp diagram. The stored
Vogel insertions are checked in reverse as Reidemeister II deletions. -/

namespace Jones.EKT

open GaussReidemeister

def unitCandidateCode : Code := claspGaussCode unitCandidateClaspWord unitCandidateCircuit

private def signedWord : List Int :=
  [-1, 2, 3, 4, 5, 6, 7, 8, 9, 10, -11, 12, 13, 14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, 1, 7, -6, -5, -4,
   -3, 8, -7, -6, -5, -11, 12, 13, -14, 15, 14, -13, -12, -11, -10, 9, 8, -7, -6, -11, 10, 9, -8, -7, 10, -9, -8, 12, 13,
   -14, -15, 16, 15, 14, -13, -12, 11, -10, -9, 10, 11, 12, 13, -12, 11, -10, 9, 8, 7, 6, 5, 4, 11, 12, 11, 10, 9, 8, 7,
   6, 5, -10, -11, -14, -17, 16, -15, 14, -13, 12, -11, 10, -18, 17, -16, 15, -14, 13, 12, -11, -10, -9, -8, 7, 6, -7, 8,
   -10, 9, 11, 10, -12, 11, -19, 18, -17, 16, -15, 14, -13, -12, 11, -20, 19, -18, 17, -16, 15, -14, 13, -12, 11, -10, -9,
   -8, 7, -6, -5, -4, 3, 2, 4, 3, 5, 4, 6, 5, 10, 11, -10, -9, -8, -7, 6, 8, 9, 10, 12, 11, -21, 20, -19, 18, -17, 16,
   -15, -14, -13, 12, 11, -10, -9, -8, 7, 9, 10, 11, -12, 13, 14, -13, 12, 11, -10, -9, 8, 10, 9, 15, 14, 13, -16, -15,
   -14, -13, -12, -11, 10, -11, 17, 16, 15, 14, 13, -18, -17, -16, -15, -14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4,
   -3, -2, 19, 18, 17, 16, 15, -20, -19, -18, -17, -16, -15, 21, 20, 19, 18, 17, -16]

private theorem signedWord_valid : (ofSignedWord 21 signedWord).isSome := by decide +kernel

def unitCandidateBraid : Braid := (ofSignedWord 21 signedWord).get signedWord_valid

def unitCandidateBraidLabels : List Nat :=
  [248, 235, 233, 231, 229, 227, 121, 119, 117, 115, 17, 36, 52, 56, 53, 37, 18, 116, 118, 120, 122, 228, 230, 232, 234,
   236, 247, 113, 162, 164, 166, 174, 109, 144, 146, 148, 19, 38, 54, 55, 62, 60, 57, 39, 21, 80, 87, 137, 140, 142, 22,
   12, 131, 134, 136, 8, 46, 50, 40, 58, 59, 61, 70, 68, 66, 63, 41, 6, 34, 48, 31, 5, 42, 64, 43, 4, 32, 47, 49, 135,
   141, 147, 171, 3, 44, 2, 33, 45, 133, 139, 145, 169, 7, 1, 65, 105, 104, 101, 100, 97, 96, 0, 9, 159, 158, 155, 154,
   151, 150, 76, 73, 10, 132, 138, 143, 167, 112, 89, 11, 77, 74, 71, 75, 28, 191, 190, 187, 186, 183, 182, 179, 177, 27,
   209, 208, 205, 204, 201, 200, 197, 196, 85, 29, 72, 78, 90, 111, 168, 170, 172, 173, 245, 165, 243, 163, 241, 161, 239,
   13, 30, 14, 88, 110, 114, 237, 107, 93, 83, 86, 26, 225, 224, 221, 220, 217, 216, 213, 211, 193, 176, 25, 84, 94, 108,
   129, 91, 81, 24, 175, 194, 212, 195, 178, 23, 82, 92, 127, 79, 125, 214, 198, 180, 215, 199, 181, 149, 95, 20, 123, 15,
   218, 202, 184, 152, 98, 219, 203, 185, 153, 99, 51, 35, 16, 124, 126, 128, 130, 238, 240, 242, 244, 246, 222, 206, 188,
   156, 102, 223, 207, 189, 157, 103, 67, 226, 210, 192, 160, 106, 69]

-- Each entry packs a crossing label, the overpass flag, and the sign.
private def encodedClosure : List Nat :=
  [11, 135, 183, 535, 559, 583, 679, 682, 655, 967, 970, 927, 930, 658, 586, 562, 538, 186, 138, 127, 130, 13, 177, 390,
   606, 734, 806, 870, 875, 811, 739, 611, 395, 206, 211, 214, 219, 230, 235, 254, 259, 172, 19, 128, 191, 199, 543, 567,
   591, 687, 690, 663, 975, 978, 935, 938, 666, 594, 570, 546, 202, 194, 125, 21, 169, 257, 262, 406, 622, 750, 822, 886,
   891, 827, 755, 627, 411, 270, 278, 283, 275, 267, 252, 164, 27, 136, 192, 189, 133, 28, 37, 294, 299, 287, 290, 55, 58,
   335, 338, 327, 330, 319, 503, 506, 471, 474, 322, 90, 161, 233, 238, 246, 281, 422, 638, 766, 838, 902, 907, 843, 771,
   643, 427, 276, 251, 243, 228, 156, 84, 320, 351, 551, 560, 568, 565, 557, 554, 359, 362, 354, 375, 378, 367, 370, 317,
   82, 60, 66, 68, 74, 76, 86, 88, 51, 527, 536, 544, 541, 533, 530, 46, 297, 302, 718, 790, 854, 859, 795, 723, 598, 609,
   614, 625, 630, 641, 636, 635, 620, 619, 604, 603, 307, 292, 40, 528, 552, 575, 671, 674, 647, 959, 962, 919, 922, 650,
   578, 549, 525, 33, 25, 23, 17, 15, 9, 4, 2, 305, 300, 115, 109, 342, 347, 107, 101, 99, 93, 382, 393, 398, 409, 414,
   425, 420, 419, 404, 403, 388, 387, 0, 39, 42, 44, 311, 314, 53, 121, 345, 774, 779, 782, 793, 798, 809, 814, 825, 830,
   841, 836, 835, 820, 819, 804, 803, 788, 787, 340, 119, 288, 312, 360, 447, 672, 680, 688, 695, 983, 986, 943, 946, 698,
   685, 677, 669, 450, 357, 309, 285, 113, 710, 785, 846, 851, 780, 715, 95, 328, 368, 511, 514, 479, 482, 439, 576, 584,
   592, 589, 581, 573, 448, 445, 442, 431, 434, 365, 325, 97, 702, 777, 849, 857, 862, 873, 878, 889, 894, 905, 900, 899,
   884, 883, 868, 867, 852, 844, 772, 707, 103, 336, 376, 432, 519, 522, 487, 490, 455, 648, 656, 664, 696, 693, 661, 653,
   645, 458, 429, 373, 333, 105, 705, 700, 713, 721, 726, 737, 742, 753, 758, 769, 764, 763, 748, 747, 732, 731, 716, 708,
   111, 117, 123, 56, 352, 440, 456, 951, 954, 911, 914, 453, 437, 349, 49, 35, 184, 200, 197, 181, 30, 6, 385, 601, 729,
   801, 865, 860, 796, 724, 596, 380, 80, 495, 498, 463, 466, 78, 153, 217, 222, 249, 244, 273, 417, 633, 761, 833, 897,
   892, 828, 756, 628, 412, 268, 227, 212, 148, 72, 464, 472, 480, 488, 912, 920, 928, 936, 944, 991, 994, 941, 933, 925,
   917, 909, 485, 477, 469, 461, 70, 145, 209, 225, 220, 241, 236, 265, 260, 401, 617, 745, 817, 881, 876, 812, 740, 612,
   396, 204, 140, 64, 496, 504, 512, 520, 952, 960, 968, 976, 984, 992, 989, 981, 973, 965, 957, 949, 517, 509, 501, 493,
   62, 142, 147, 150, 155, 158, 163, 166, 171, 174, 179]

/-- The labelled closure code cut at the first event of the EKT diagram. -/
def unitCandidateBraidCode : Code := encodedClosure.map fun n => ⟨n/4,n%4 ≥ 2,n%2 == 1⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem closure_checked :
    (braidCode unitCandidateBraid unitCandidateBraidLabels).map (startAt unitCandidateCode.head!) = some unitCandidateBraidCode := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem nested_checked :
    (List.range 109).all (fun i => nestedBigonAt unitCandidateBraidCode (31+2*i)) = true := by
  decide +kernel

theorem unitCandidateBraidCode_ends : below unitCandidateBraidCode 249 = unitCandidateBraidCode ∧
    below unitCandidateBraidCode 31 = unitCandidateCode := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The oriented closure Gauss code of the 22-strand braid reduces by 109
bigon deletions to the Gauss code of the original clasp. -/
theorem unitCandidateBraid_realizes :
    ∃ (crossingLabels : List Nat) (code : Code), braidCode unitCandidateBraid crossingLabels = some code ∧
      Reduces (startAt unitCandidateCode.head! code) unitCandidateCode := by
  have checked := closure_checked
  cases found : braidCode unitCandidateBraid unitCandidateBraidLabels with
  | none => simp [found] at checked
  | some code =>
    have eq : startAt unitCandidateCode.head! code = unitCandidateBraidCode := by simpa [found] using checked
    refine ⟨unitCandidateBraidLabels,code,found,?_⟩
    rw [eq, ← unitCandidateBraidCode_ends.1, ← unitCandidateBraidCode_ends.2]
    exact nestedBigons_sound unitCandidateBraidCode 31 109 fun i hi =>
      List.all_eq_true.mp nested_checked i (List.mem_range.mpr hi)

theorem unitCandidateBraid_size : unitCandidateBraid.gaps = 21 ∧ unitCandidateBraid.word.length = 249 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem unitCandidateBraid_isKnot : IsKnot unitCandidateBraid := by
  rw [IsKnot, ClosurePermutation.componentCount_eq_cycleCount, ← ClosurePermutation.cycleCountByUnion_eq]
  decide +kernel

end Jones.EKT
