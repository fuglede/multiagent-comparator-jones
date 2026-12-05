import Proofs.FourStrandElevenCover

/-!
# Checked shortening certificates for eleven-crossing words

The table stores each word in base six and shares replay scripts among
words. Each accepted replay reaches at most nine crossings or exposes
a singleton generator.
-/

namespace Jones.FourStrandEleven

open FourStrandNine (Word)
open BraidReduction

/-- Decode a base-six word of fixed length, including leading zero digits. -/
def decodeSignedWord : Nat → Nat → Word
  | 0, _ => []
  | k+1, packed =>
    let sign := if packed % 2 = 0 then Sign.positive else Sign.negative
    decodeSignedWord k (packed / 6) ++ [⟨Fin.ofNat 3 (packed / 2 % 3), sign⟩]

private def replayTarget (w : Word) : Bool :=
  w.length ≤ 9 || (List.finRange 3).any (fun i => (w.map Crossing.index).count i == 1)

private def recipes : Array (List (Edit 3)) := #[
  [.cycle 4, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 9, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 5, .braid 0 0 0, .cycle 5, .braid 0 0 4, .cycle 10, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0 0],
  [.insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 1, .cycle 7, .cancel 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .exposeCycle 1, .braid 0 0 3, .cycle 9, .exposeCycle 1, .braid 0 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 9, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 5, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 4, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 3],
  [.cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 4, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 1, .cycle 9, .exposeCycle 1, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0 0],
  [.cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 2, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 1, .cycle 6, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 7, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 5, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 10, .braid 0 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 9, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 9, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 4, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 3, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 2],
  [.cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 8, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 1, .cycle 9, .exposeCycle 1, .braid 0 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 2, .cancel 0 2],
  [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 2],
  [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.cycle 3, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 7, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .braid 0 0 0, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0 0],
  [.cycle 5, .insert 0 .negative, .cycle 8, .cycle 6, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 5, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.cycle 5, .insert 1 .negative, .cycle 8, .cycle 6, .braid 0 0 0, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 5, .cancel 0 0],
  [.cycle 2, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.cycle 3, .exposeCycle 1, .braid 0 0 0, .cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 3, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 1, .braid 0 0 0],
  [.cycle 6, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 6, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 3, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 4, .exposeCycle 1, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 2],
  [.cycle 1, .insert 1 .positive, .cycle 12, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 5, .cancel 0 0],
  [.cycle 4, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 2],
  [.cycle 9, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 1],
  [.cycle 3, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 2],
  [.cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 2],
  [.braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 1],
  [.cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3],
  [.braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 7, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.braid 0 0 0, .cycle 10, .exposeCycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.braid 0 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.braid 0 0 0, .cycle 7, .exposeCycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .braid 0 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 4, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3],
  [.cycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 1]
]

private def batches : List (List (Nat × Nat)) := [
  [(133032992, 0), (133040614, 1), (133035557, 2), (120962663, 3), (120963323, 4), (133068580, 5), (121087247, 6), (133069913, 7), (133070176, 8), (133069931, 7), (133068902, 7), (133124450, 7), (133115572, 9), (133117216, 10), (121080010, 10), (133070561, 7), (133069091, 7), (133115782, 11), (133082032, 12), (121100512, 12), (121102798, 13), (133096900, 14), (133143556, 14), (133151354, 15)],
  [(133144726, 16), (121114205, 17), (121114223, 17), (133106356, 18), (133151536, 19), (121115800, 19), (133104851, 18), (133104893, 12), (133108781, 12), (133099961, 12), (133146661, 20), (121118843, 21), (133586693, 22), (121550957, 22), (121831456, 23), (133587653, 22), (133590848, 24), (133555253, 25), (121802638, 13), (133559812, 26), (121802752, 26), (121853942, 24), (121861718, 24), (121853948, 24)],
  [(121861724, 24), (133619032, 27), (121861727, 24), (121853965, 24), (133285310, 28), (133618136, 28), (133291606, 29), (133285373, 28), (133285346, 28), (133619714, 29), (133283876, 28), (133618244, 28), (133612070, 28), (133572112, 10), (133292218, 28), (133285481, 28), (133613087, 24), (121864847, 24), (133575352, 30), (121818298, 30), (133295426, 28), (133286606, 28), (133622024, 28), (133613204, 28)],
  [(121925740, 25), (133676404, 31), (133677088, 10), (133350538, 10), (133675654, 32), (133693798, 33), (121940501, 34), (133703428, 25), (133711204, 25), (133703429, 25), (133711205, 25), (121955026, 35), (121955566, 36), (133378516, 37), (121947796, 37), (133377011, 19), (121946291, 37), (133378600, 34), (121947880, 34), (133706398, 38), (133388716, 34), (121957996, 34), (133379896, 34), (121949176, 34)],
  [(122029478, 39), (133733404, 40), (121976099, 40), (133780130, 41), (133780189, 42), (122022932, 43), (133499536, 10), (133779472, 10), (122022202, 44), (122023499, 44), (122023562, 43), (122023580, 43), (133781210, 45), (133781212, 46), (133734406, 44), (133781278, 47), (122033038, 47), (133454501, 47), (122033042, 47), (133463588, 47), (133781392, 48), (122033368, 48), (133501936, 34), (122033638, 49)],
  [(133464533, 49), (133505608, 34), (133465181, 34), (133750084, 25), (122047204, 25), (122048338, 50), (133804813, 51), (122049013, 51), (133753189, 52), (134189666, 53), (134190302, 54), (134190305, 54), (134190410, 54), (122497577, 55), (134201015, 56), (134201267, 37), (134203901, 57), (133985048, 58), (134224595, 37), (134339342, 59), (134339360, 59), (134341277, 34), (134341925, 34), (134364290, 60)],
  [(134364605, 34), (134626598, 61), (134859929, 62), (134621027, 63), (134583904, 64), (134583940, 64), (134574695, 64), (134630728, 64), (134864224, 65), (134630944, 64), (134855194, 66), (134584330, 64), (134575043, 64), (134575259, 64), (134575325, 64), (134575343, 64), (134585200, 64), (134625760, 64), (134871512, 58), (134591674, 64), (134591710, 64), (134928320, 67), (134648440, 64), (134592970, 64)],
  [(134649088, 64), (134970947, 68), (134971052, 68), (134971055, 68), (134972632, 69), (135021632, 70), (135065362, 71), (135058126, 72), (135065902, 72), (135058127, 72), (135065903, 72), (135186544, 73), (135140098, 74), (125063698, 75), (135143662, 72), (135190318, 72), (135143663, 72), (135190319, 72), (135144958, 72), (135144959, 72), (135633878, 76), (135913814, 76), (137553256, 76), (135634954, 76)],
  [(137314570, 77), (125565034, 76), (127244650, 78), (127471450, 79), (135634960, 76), (125565040, 76), (137556928, 76), (135634715, 76), (125564795, 80), (135869920, 10), (137549536, 76), (125800000, 78), (127479616, 76), (135635170, 76), (125565250, 76), (127471882, 79), (135653162, 81), (135653180, 81), (127535128, 82), (137612824, 82), (127536424, 82), (137614120, 82), (135653488, 82), (125855728, 79)],
  [(127535344, 79), (137613040, 79), (125577088, 82), (127536640, 79), (137614336, 79), (137278498, 79), (127480738, 82), (137558434, 82), (135653314, 81), (135933250, 74), (127202098, 79), (127482034, 82), (137559730, 82), (125576914, 81), (125856850, 83), (135599098, 82), (127480954, 79), (137558650, 79), (125575834, 82), (127255450, 10), (125522698, 82), (127482250, 79), (137559946, 79), (137559689, 82)],
  [(135653315, 81), (125576915, 81), (125521403, 82), (137558651, 79), (127482251, 79), (135653318, 81), (135653350, 81), (137612902, 82), (137559766, 82), (125576950, 84), (127536502, 82), (135599165, 82), (125522765, 82), (135599183, 82), (135656374, 85), (137560414, 86), (125578894, 87), (137560229, 87), (127482749, 85), (135656380, 88), (135600695, 86), (135656884, 89), (135937948, 90), (135939244, 90)],
  [(135659560, 22), (135659314, 22), (135605134, 22), (135603833, 91), (135605129, 22), (135605525, 22), (135664660, 89), (135908140, 90), (136020550, 92), (127622470, 87), (135703030, 92), (125943070, 92), (125625550, 87), (135703624, 90), (135703840, 90), (136044220, 90), (135711400, 90), (136048108, 90), (140056322, 93), (129978842, 94), (128572946, 95), (129980444, 95)]
]

private def verified (entry : Nat × Nat) : Bool :=
  recipes[entry.2]?.any fun moves => checkTo (decodeSignedWord 11 entry.1) replayTarget moves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem batches_verified (batch : List (Nat × Nat)) (listed : batch ∈ batches) :
    batch.all verified = true := by
  simp only [batches, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Braid words with kernel-checked Markov shortening certificates. -/
def recordedWords : List Word := batches.flatten.map (fun entry => decodeSignedWord 11 entry.1)

/-- The base-six codes of the words covered by the shortening table. -/
def recordedCodes : List Nat := batches.flatten.map Prod.fst

theorem decode_mem_recordedWords (code : Nat) (listed : code ∈ recordedCodes) :
    decodeSignedWord 11 code ∈ recordedWords := by
  obtain ⟨entry,member,rfl⟩ := List.mem_map.mp listed
  exact List.mem_map_of_mem member

theorem recordedWords_length : recordedWords.length = 286 := by
  decide +kernel

theorem recordedWords_detected (w : Word) (recorded : w ∈ recordedWords)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  obtain ⟨⟨packed,recipe⟩,member,equal⟩ := List.mem_map.mp recorded
  change decodeSignedWord 11 packed = w at equal
  obtain ⟨batch,known,entry⟩ := List.mem_flatten.mp member
  have good := List.all_eq_true.mp (batches_verified batch known) _ entry
  cases h : recipes[recipe]? with
  | none => simp [verified,h] at good
  | some edits =>
    have accepted : checkTo w replayTarget edits = true := by
      simpa [verified,h,equal] using good
    obtain ⟨v,move,goal⟩ := checkTo_sound accepted
    have vKnot := SingletonCut.isKnot_of_markov move knot
    have vUnit := (jonesCoefficient_markov move).symm.trans unit
    simp only [replayTarget, Bool.or_eq_true, decide_eq_true_eq] at goal
    rcases goal with length | singleton
    · exact move.trans (detectsUnknot_of_word_length_le_nine ⟨3,v⟩ vKnot vUnit length)
    · obtain ⟨i,_,once⟩ := List.any_eq_true.mp singleton
      obtain ⟨small,gaps,_,collapse⟩ :=
        SingletonCut.collapse_singleton_at ⟨3,v⟩ i (beq_iff_eq.mp once)
      have narrow : small.gaps ≤ 2 := by change small.gaps+1 = 3 at gaps; omega
      exact move.trans (collapse.trans (TL₃.detectsUnknot_of_gaps_le_two small narrow
        ((jonesCoefficient_markov collapse).symm.trans vUnit)))

/-- The cover after removing the words with checked shortening certificates. -/
def unresolved : List Word := candidates.filter fun w => !(recordedWords.contains w)

/-- It suffices to decide the words absent from the checked shortening table. -/
theorem reduce_eleven_crossings_to_unresolved (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨ ∃ v ∈ unresolved, IsKnot ⟨3,v⟩ ∧
      jonesCoefficient ⟨3,v⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨3,v⟩) := by
  rcases reduce_eleven_crossings_to_candidates b length knot unit with done |
    ⟨v,listed,vKnot,vUnit,equiv⟩
  · exact .inl done
  by_cases known : v ∈ recordedWords
  · exact .inl (equiv.mpr (recordedWords_detected v known vKnot vUnit))
  · have member : v ∈ unresolved := List.mem_filter.mpr ⟨listed,by simpa using known⟩
    exact .inr ⟨v,member,vKnot,vUnit,equiv⟩

end Jones.FourStrandEleven
