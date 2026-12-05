import Proofs.BraidReductionReplay

/-! Fixed edit recipes for the signed six-excess words. -/

namespace Jones.SixExcessMarkov

open BraidReduction

/-- An unsigned word, with `(sign mask, recipe index)` entries. -/
abbrev Entry := List Nat × List (Nat × Nat)

def recipes4 : List (List (Edit 4)) := [
  [.cycle 4,.exposeCycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3],
  [.cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 2,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3],
  [.cycle 4,.braid 0 0 0,.cycle 9,.exposeCycle 1,.braid 0 0 4,.cycle 1,.braid 0 0 4],
  [.cycle 1,.braid 0 0 0,.cycle 8,.braid 1 1 1],
  [.cycle 5,.exposeCycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 2,.cycle 1,.braid 0 0 2],
  [.cycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 8,.exposeCycle 1,.braid 0 0 0],
  [.cycle 4,.exposeCycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3],
  [.cycle 5,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 2,.braid 0 0 0,.cycle 9,.exposeCycle 1,.braid 0 0 1,.cycle 8,.exposeCycle 1,.braid 0 0 0],
  [.cycle 2,.braid 0 0 0,.cycle 2,.braid 0 1 1,.cycle 5,.braid 0 2 3,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 7,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 6,.braid 0 0 0,.cycle 2,.cancel 0 1],
  [.cycle 3,.exposeCycle 1,.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 2,.cycle 1,.braid 0 0 4],
  [.cycle 7,.braid 0 0 0],
  [.cycle 3,.exposeCycle 1,.braid 0 0 4,.cycle 1,.braid 0 0 4],
  [.cycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 5,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 9,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 7,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3],
  [.cycle 6,.braid 0 0 0],
  [.cycle 1,.braid 0 0 0,.cycle 9,.braid 0 0 0],
  [.cycle 4,.exposeCycle 1,.braid 1 1 2],
  [.cycle 4,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 2,.braid 0 0 1,.cycle 7,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 2],
  [.cycle 4,.braid 1 1 1],
  [.cycle 4,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 8,.braid 0 0 2,.cycle 9,.exposeCycle 1,.braid 0 0 5],
  [.cycle 6,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 2 4,.cycle 1,.braid 0 0 4],
  [.cycle 6,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 1,.braid 0 0 0,.cycle 7,.braid 2 2 2],
  [.cycle 3,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3],
  [.cycle 3,.braid 1 1 2,.cycle 1,.braid 0 0 2],
  [.braid 0 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 5,.braid 0 1 1,.cycle 4,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 5,.exposeCycle 1,.braid 0 0 0,.cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 2,.cycle 1,.braid 0 0 2],
  [.cycle 3,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 4,.cycle 1,.braid 0 0 4],
  [.cycle 6,.braid 0 0 1],
  [.cycle 8,.braid 0 1 1,.cycle 4,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 5,.braid 0 0 0],
  [.cycle 9,.braid 0 0 0,.cycle 3,.exposeCycle 1,.braid 0 0 4,.cycle 8,.exposeCycle 1,.braid 0 0 0],
  [.cycle 6,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 1 2,.cycle 1,.braid 0 0 2],
  [.cycle 5,.braid 0 0 1],
  [.cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 2,.cycle 1,.braid 0 0 2],
  [.cycle 4,.braid 0 0 0,.cycle 4,.braid 0 0 4,.cycle 8,.exposeCycle 1,.braid 0 0 0],
  [.cycle 4,.braid 0 0 0],
  [.cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 5,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 4,.cycle 1,.braid 0 0 4],
  [.cycle 6,.exposeCycle 1,.braid 0 0 0,.cycle 5,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 2,.exposeCycle 1,.braid 1 1 2],
  [.cycle 3,.braid 0 0 0,.cycle 4,.braid 0 0 4,.cycle 8,.exposeCycle 1,.braid 0 0 0],
  [.cycle 2,.braid 1 1 1],
  [.cycle 6,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 4,.braid 0 0 0,.cycle 8,.exposeCycle 1,.exposeCycle 1,.braid 0 0 4],
  [.cycle 3,.braid 0 0 0,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 2],
  [.cycle 5,.exposeCycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 2,.braid 1 1 2],
  [.cycle 5,.exposeCycle 1,.braid 0 0 0,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 2],
  [.cycle 7,.braid 0 0 0,.cycle 9,.exposeCycle 1,.braid 0 0 4],
  [.cycle 3,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 9,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 5,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 9,.exposeCycle 1,.braid 0 0 5],
  [.cycle 4,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 8,.braid 0 0 4,.cycle 9,.braid 0 0 0],
  [.cycle 3,.exposeCycle 1,.braid 0 0 0,.cycle 8,.exposeCycle 1,.exposeCycle 1,.braid 0 0 4],
  [.cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3],
  [.cycle 5,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 4,.exposeCycle 1,.braid 0 0 0,.cycle 4,.exposeCycle 1,.exposeCycle 1,.braid 0 1 1,.cycle 2,.cancel 0 1],
  [.cycle 4,.exposeCycle 1,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3],
  [.cycle 2,.braid 1 1 2,.cycle 1,.braid 0 0 2],
  [.cycle 7,.braid 0 0 4,.cycle 9,.braid 0 0 0],
  [.cycle 5,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0,.cycle 5,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 3,.braid 0 0 0,.cycle 4,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 9,.exposeCycle 1,.braid 0 0 1,.cycle 5,.braid 0 0 0,.cycle 3,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 5,.braid 0 0 0,.cycle 2,.cancel 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 8,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 4,.cycle 1,.braid 0 0 4],
  [.cycle 5,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 9,.exposeCycle 1,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 7,.braid 0 0 1,.cycle 5,.exposeCycle 1,.exposeCycle 1,.braid 0 2 2],
  [.cycle 9,.exposeCycle 1,.braid 0 0 1,.cycle 8,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3,.cycle 7,.exposeCycle 1,.exposeCycle 1,.braid 0 0 0],
  [.cycle 7,.braid 0 0 0,.cycle 9,.braid 0 0 0],
  [.cycle 3,.braid 0 0 0,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 1,.braid 0 0 1],
  [.cycle 9,.exposeCycle 1,.braid 0 0 1,.cycle 8,.exposeCycle 1,.exposeCycle 1,.braid 0 0 3,.cycle 1,.braid 0 0 3],
  [.cycle 7,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.braid 0 1 2,.cycle 1,.braid 0 0 2,.cycle 1,.braid 0 0 2],
  [.cycle 4,.braid 0 0 1,.cycle 8,.braid 1 1 1],
  [.cycle 5,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0]
]

def batches4 : List (List Entry) := [
  [
    ([0, 0, 0, 1, 0, 2, 1, 3, 2, 3], [(376, 0)]),
    ([0, 0, 1, 0, 1, 2, 1, 3, 2, 3], [(312, 1), (364, 2), (368, 1), (660, 3)]),
    ([0, 0, 1, 0, 2, 1, 3, 2, 1, 3], [(188, 4), (408, 5), (432, 4), (836, 5)]),
    ([0, 0, 2, 1, 0, 3, 2, 1, 1, 3], [(952, 6)]),
    ([0, 0, 1, 1, 0, 2, 1, 3, 2, 3], [(732, 7)]),
    ([0, 0, 1, 2, 1, 0, 3, 2, 1, 3], [(156, 8), (172, 9), (440, 8), (836, 10)]),
    ([0, 0, 2, 1, 3, 2, 1, 0, 1, 3], [(108, 11), (228, 12), (428, 11), (848, 13)]),
    ([0, 0, 1, 0, 2, 1, 2, 3, 2, 3], [(88, 14), (92, 14), (108, 15), (120, 15), (124, 15), (300, 15), (316, 15), (332, 16), (340, 15), (360, 15), (368, 16), (692, 17), (708, 15), (736, 16), (748, 15), (764, 15), (904, 14), (908, 14), (916, 15), (936, 15), (940, 15), (944, 14), (956, 15), (960, 15), (972, 14), (980, 15), (1000, 15), (1008, 14)])
  ],
  [
    ([0, 0, 1, 0, 2, 1, 3, 2, 3, 2], [(172, 15), (188, 15), (372, 18), (456, 19), (460, 19), (468, 19), (488, 19), (492, 19), (496, 19), (508, 19), (536, 19), (540, 19), (556, 19), (568, 19), (572, 19), (652, 20), (660, 15), (680, 15), (688, 20), (836, 15), (864, 20), (876, 15), (892, 15), (960, 19), (972, 19), (980, 19), (1000, 19), (1008, 19)]),
    ([0, 0, 2, 1, 0, 2, 3, 2, 1, 3], [(52, 21), (60, 21), (172, 22), (184, 6), (308, 21), (312, 21), (316, 21), (408, 22), (412, 22), (420, 6), (432, 22), (616, 22), (716, 21), (720, 21), (728, 21), (736, 21), (748, 21), (760, 21), (844, 23), (864, 6), (888, 22), (892, 22), (964, 21), (976, 21), (984, 21), (988, 21), (996, 21), (1008, 21)])
  ],
  [
    ([0, 0, 2, 1, 0, 3, 2, 3, 2, 1], [(236, 24), (240, 24), (248, 24), (276, 24), (284, 24), (332, 25), (344, 6), (424, 25), (480, 24), (492, 24), (504, 24), (600, 25), (604, 25), (684, 26), (740, 24), (752, 24), (760, 24), (764, 24), (788, 24), (792, 24), (796, 24), (836, 6), (848, 25), (928, 27), (952, 25), (956, 25), (996, 24), (1008, 24)]),
    ([0, 0, 1, 0, 2, 1, 3, 2, 3, 3], [(108, 15), (124, 15), (216, 28), (220, 28), (236, 15), (248, 15), (252, 15), (776, 28), (780, 28), (788, 15), (808, 15), (812, 15), (816, 28), (828, 15), (848, 15), (860, 29), (888, 15), (900, 15), (928, 29), (940, 15), (956, 15), (960, 15), (972, 28), (980, 15), (1000, 15), (1008, 28)])
  ],
  [
    ([0, 0, 1, 0, 3, 2, 1, 3, 3, 2], [(92, 30), (124, 31), (392, 31), (396, 31), (420, 30), (432, 31), (444, 31), (456, 31), (460, 31), (480, 20), (492, 30), (504, 31), (568, 31), (572, 31), (604, 30), (632, 31), (636, 31), (900, 31), (912, 30), (924, 20), (948, 31), (960, 31), (972, 31), (984, 30), (1004, 30), (1008, 31)]),
    ([0, 1, 0, 1, 1, 2, 1, 3, 2, 3], [(356, 32), (358, 32), (668, 32), (670, 32)]),
    ([0, 1, 0, 1, 2, 1, 3, 2, 1, 3], [(154, 33), (180, 32), (182, 32), (184, 32), (402, 34), (432, 32), (844, 32), (846, 32)]),
    ([0, 1, 0, 2, 1, 3, 2, 1, 1, 3], [(92, 32), (94, 32), (932, 32), (934, 32)]),
    ([0, 1, 0, 1, 2, 1, 1, 3, 2, 3], [(284, 32), (286, 32), (740, 32), (742, 32), (744, 32)]),
    ([0, 1, 0, 2, 1, 1, 3, 2, 1, 3], [(396, 32), (398, 32), (628, 32), (630, 32), (880, 32)])
  ],
  [
    ([0, 1, 0, 1, 2, 1, 2, 3, 2, 3], [(58, 35), (74, 14), (82, 14), (88, 32), (104, 32), (114, 35), (120, 32), (282, 35), (296, 32), (312, 32), (328, 32), (354, 35), (368, 32), (736, 32), (744, 32), (760, 32), (898, 14), (904, 32), (930, 14), (936, 32), (944, 32), (952, 32), (960, 32), (968, 32), (994, 35), (1008, 32)]),
    ([0, 1, 0, 1, 2, 1, 3, 2, 3, 2], [(58, 19), (154, 36), (168, 32), (184, 32), (450, 19), (456, 32), (482, 19), (488, 32), (496, 32), (504, 32), (522, 19), (530, 19), (536, 32), (552, 32), (562, 19), (568, 32), (648, 32), (674, 37), (688, 32), (864, 32), (872, 32), (888, 32), (960, 32), (968, 32), (994, 19), (1008, 32)])
  ],
  [
    ([0, 1, 0, 2, 1, 2, 3, 2, 1, 3], [(42, 38), (58, 38), (178, 39), (184, 32), (282, 38), (290, 38), (296, 32), (304, 32), (312, 32), (394, 40), (400, 32), (408, 32), (416, 32), (624, 32), (706, 38), (722, 38), (728, 32), (736, 32), (754, 38), (760, 32), (880, 32), (888, 32), (960, 32), (976, 32), (984, 32), (992, 32)]),
    ([0, 1, 0, 2, 1, 3, 2, 3, 2, 1], [(226, 41), (242, 41), (248, 32), (266, 41), (282, 41), (338, 42), (344, 32), (432, 32), (480, 32), (498, 41), (504, 32), (538, 41), (586, 43), (592, 32), (600, 32), (736, 32), (752, 32), (760, 32), (770, 41), (776, 32), (784, 32), (792, 32), (832, 32), (944, 32), (952, 32), (992, 32)])
  ],
  [
    ([0, 1, 0, 1, 2, 3, 2, 1, 3, 2], [(26, 44), (88, 32), (152, 32), (200, 32), (210, 45), (354, 44), (360, 32), (368, 32), (376, 32), (432, 32), (440, 32), (482, 44), (488, 32), (498, 44), (530, 44), (536, 32), (586, 46), (650, 44), (658, 44), (664, 32), (712, 32), (720, 32), (952, 32), (992, 32), (1000, 32), (1008, 32)]),
    ([0, 1, 0, 1, 3, 2, 3, 2, 1, 2], [(114, 47), (120, 32), (138, 47), (168, 32), (240, 32), (248, 32), (296, 32), (370, 47), (376, 32), (392, 32), (418, 48), (464, 32), (472, 32), (498, 47), (554, 49), (642, 47), (648, 32), (778, 47), (808, 32), (880, 32), (888, 32), (898, 47), (904, 32), (928, 32), (984, 32), (1008, 32)])
  ],
  [
    ([0, 1, 0, 2, 3, 2, 1, 3, 2, 1], [(106, 50), (178, 51), (184, 32), (216, 32), (242, 51), (250, 51), (266, 51), (330, 51), (360, 32), (496, 32), (504, 32), (522, 51), (552, 32), (584, 32), (608, 32), (688, 32), (696, 32), (728, 32), (752, 32), (776, 32), (802, 52), (834, 51), (840, 32), (864, 32), (984, 32), (1008, 32)]),
    ([0, 1, 0, 3, 2, 3, 2, 1, 2, 1], [(58, 53), (120, 32), (186, 53), (210, 54), (232, 32), (250, 53), (322, 53), (440, 32), (450, 53), (464, 32), (504, 32), (568, 32), (578, 53), (592, 32), (632, 32), (656, 32), (696, 32), (704, 32), (744, 32), (786, 54), (832, 32), (898, 53), (912, 32), (952, 32), (960, 32), (1000, 32)])
  ],
  [
    ([0, 1, 0, 2, 1, 2, 1, 3, 2, 3], [(26, 35), (56, 32), (112, 32), (266, 35), (322, 35), (352, 32), (658, 55), (666, 35), (688, 32), (696, 32), (730, 56), (752, 32), (906, 35), (928, 32), (962, 35), (970, 14), (992, 32), (1000, 32)]),
    ([0, 1, 0, 3, 2, 1, 3, 2, 1, 2], [(50, 57), (122, 58), (176, 32), (216, 32), (248, 32), (330, 59), (416, 32), (456, 32), (488, 32), (530, 57), (602, 58), (634, 58), (760, 32), (770, 58), (842, 57), (874, 60), (896, 32), (968, 32)]),
    ([0, 1, 0, 1, 2, 1, 3, 2, 3, 3], [(58, 28), (90, 61), (104, 32), (120, 32), (170, 62), (202, 28), (210, 28), (216, 32), (232, 32), (242, 37), (248, 32), (770, 28), (776, 32), (802, 37), (808, 32), (816, 32), (824, 32), (842, 63), (848, 32), (856, 32), (882, 37), (928, 32), (936, 32), (952, 32), (960, 32), (968, 32), (994, 37), (1008, 32)])
  ],
  [
    ([0, 1, 0, 1, 3, 2, 1, 3, 3, 2], [(58, 64), (88, 32), (106, 65), (120, 32), (386, 64), (392, 32), (410, 66), (432, 32), (440, 32), (450, 64), (456, 32), (480, 32), (488, 32), (498, 64), (538, 66), (562, 64), (568, 32), (586, 64), (600, 32), (626, 64), (632, 32), (912, 32), (920, 32), (960, 32), (968, 32), (978, 67), (1000, 32), (1008, 32)]),
    ([0, 1, 0, 2, 1, 3, 2, 1, 3, 3], [(106, 68), (122, 68), (154, 68), (170, 69), (176, 32), (184, 32), (210, 69), (226, 68), (232, 32), (240, 32), (248, 32), (770, 68), (786, 68), (792, 32), (808, 32), (826, 69), (848, 32), (864, 32), (882, 68), (888, 32), (896, 32), (912, 32), (920, 32), (930, 70), (936, 32), (976, 32), (984, 32), (992, 32)])
  ],
  [
    ([0, 1, 0, 3, 2, 1, 3, 3, 2, 1], [(194, 71), (216, 32), (226, 71), (240, 32), (250, 71), (282, 71), (314, 71), (456, 32), (480, 32), (490, 72), (504, 32), (538, 71), (552, 32), (562, 72), (568, 32), (704, 32), (714, 73), (728, 32), (736, 32), (752, 32), (778, 72), (792, 32), (802, 71), (808, 32), (824, 32), (968, 32), (992, 32), (1008, 32)]),
    ([0, 1, 0, 2, 1, 2, 2, 3, 2, 3], [(154, 14), (410, 14), (538, 14), (794, 14)]),
    ([0, 1, 0, 2, 1, 2, 3, 2, 3, 2], [(58, 19), (90, 19), (178, 74), (218, 19), (282, 19), (410, 19), (538, 19), (658, 75)]),
    ([0, 1, 0, 2, 1, 3, 2, 3, 2, 2], [(58, 41), (122, 41), (154, 41), (218, 41)]),
    ([0, 1, 0, 2, 2, 1, 2, 3, 2, 3], [(226, 14), (482, 14), (610, 14), (866, 14), (930, 14)]),
    ([0, 1, 0, 2, 2, 1, 3, 2, 3, 2], [(482, 19), (610, 19), (738, 19), (802, 19), (930, 19)]),
    ([0, 1, 0, 2, 1, 2, 3, 2, 3, 3], [(58, 28), (114, 76), (218, 28), (858, 77)]),
    ([0, 1, 0, 2, 1, 3, 2, 3, 3, 2], [(122, 78), (442, 79), (538, 78), (562, 80)]),
    ([0, 1, 0, 3, 2, 1, 3, 3, 2, 2], [(226, 71)])
  ],
  [
    ([0, 1, 0, 2, 1, 2, 3, 3, 2, 3], [(58, 81), (562, 82), (730, 82), (794, 82)]),
    ([0, 1, 0, 2, 1, 3, 3, 2, 3, 2], [(378, 83), (410, 84), (538, 54), (786, 54)]),
    ([0, 1, 0, 3, 3, 2, 1, 3, 2, 2], [(90, 85)]),
    ([0, 1, 0, 2, 1, 3, 2, 3, 3, 3], [(122, 86)])
  ]
]

def recipes5 : List (List (Edit 5)) := [
  [.cycle 1,.braid 0 0 0,.cycle 7,.braid 3 3 3],
  [.cycle 3,.exposeCycle 1,.braid 0 0 5,.cycle 1,.braid 0 0 5],
  [.cycle 3,.braid 0 0 0,.cycle 7,.exposeCycle 1,.exposeCycle 1,.exposeCycle 2,.braid 1 1 6],
  [.braid 0 0 0],
  [.cycle 1,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 5,.cycle 1,.braid 0 0 5],
  [.cycle 4,.exposeCycle 1,.braid 0 0 0,.cycle 8,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 4],
  [.cycle 7,.braid 0 3 3,.cycle 6,.exposeCycle 1,.braid 0 0 2,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 2,.braid 0 1 1],
  [.cycle 3,.braid 0 0 0,.cycle 7,.exposeCycle 1,.braid 1 1 1,.cycle 2,.exposeCycle 2,.braid 0 1 5,.cycle 1,.braid 0 0 5],
  [.cycle 5,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 3,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 1 2,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 2,.braid 0 1 1],
  [.cycle 9,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 8,.braid 0 0 1,.cycle 5,.exposeCycle 1,.exposeCycle 1,.braid 0 3 3],
  [.cycle 6,.exposeCycle 1,.braid 0 0 0,.cycle 9,.braid 0 0 0,.cycle 2,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 5],
  [.cycle 8,.braid 0 0 0],
  [.cycle 5,.braid 0 0 0,.cycle 5,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1],
  [.cycle 7,.braid 0 0 0,.cycle 3,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 1 2,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 2,.braid 0 1 1],
  [.cycle 7,.braid 0 0 0],
  [.cycle 8,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 2,.braid 0 2 3,.cycle 1,.braid 0 0 3],
  [.cycle 10,.exposeCycle 1,.exposeCycle 1,.braid 0 1 2,.cycle 8,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 4],
  [.cycle 7,.braid 0 0 0,.cycle 1,.braid 0 0 0],
  [.cycle 10,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 1 2,.cycle 6,.exposeCycle 1,.exposeCycle 1,.exposeCycle 2,.braid 0 1 1],
  [.cycle 4,.insert 1 .positive,.cycle 1,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 2,.braid 0 0 0,.cycle 3,.exposeCycle 1,.exposeCycle 1,.braid 1 1 1,.cycle 2,.exposeCycle 2,.braid 0 1 6,.cycle 1,.braid 0 0 6,.cycle 1,.braid 0 0 6,.cycle 2,.braid 1 1 2,.cycle 3,.braid 0 0 2,.cycle 2,.braid 0 0 1,.cycle 2,.braid 0 0 4,.cycle 2,.cancel 0 4],
  [.cycle 5,.insert 4 .negative,.cycle 1,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 2,.exposeCycle 1,.exposeCycle 1,.exposeCycle 1,.braid 0 0 1,.cycle 2,.braid 0 0 0,.cycle 5,.exposeCycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 0,.cycle 1,.braid 0 0 6,.cycle 2,.braid 1 1 2,.cycle 3,.braid 0 0 2,.cycle 2,.braid 0 0 1,.cycle 2,.braid 0 0 4,.cycle 2,.cancel 0 4]
]

def batches5 : List (List Entry) := [
  [
    ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 4], [(604, 0), (632, 1), (716, 0), (724, 1), (744, 1), (752, 0), (1332, 19)]),
    ([0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 4], [(586, 2), (600, 3), (626, 4), (712, 3), (738, 4), (752, 3)]),
    ([0, 1, 0, 2, 1, 3, 2, 1, 4, 3, 4], [(570, 5), (626, 6), (632, 3), (674, 5), (680, 3), (736, 3)]),
    ([0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 4], [(602, 7), (722, 8)]),
    ([0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 4], [(314, 9), (370, 10)]),
    ([0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 4], [(122, 11), (154, 11), (210, 11), (570, 12), (626, 13), (658, 12)]),
    ([0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 3], [(122, 14), (314, 15), (370, 15), (1050, 14), (1106, 14), (1298, 16)]),
    ([0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 4], [(122, 17), (186, 18), (242, 18), (346, 18), (410, 17), (466, 17), (1690, 20)])
  ]
]

end Jones.SixExcessMarkov
