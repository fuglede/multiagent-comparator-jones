import Proofs.MatchingTable

/-!
# Verified boundary matching table on 6 strands
-/

namespace Jones.BoundaryMatchingTransfer.Strands6

private def table : MatchingTable :=
  #[
    ⟨[6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5], #[(false, 1), (false, 2), (false, 3), (false, 4), (false, 5)], 6⟩,
    ⟨[1, 0, 8, 9, 10, 11, 7, 6, 2, 3, 4, 5], #[(true, 1), (false, 6), (false, 7), (false, 8), (false, 9)], 5⟩,
    ⟨[6, 2, 1, 9, 10, 11, 0, 8, 7, 3, 4, 5], #[(false, 10), (true, 2), (false, 11), (false, 12), (false, 13)], 5⟩,
    ⟨[6, 7, 3, 2, 10, 11, 0, 1, 9, 8, 4, 5], #[(false, 7), (false, 14), (true, 3), (false, 15), (false, 16)], 5⟩,
    ⟨[6, 7, 8, 4, 3, 11, 0, 1, 2, 10, 9, 5], #[(false, 8), (false, 12), (false, 17), (true, 4), (false, 18)], 5⟩,
    ⟨[6, 7, 8, 9, 5, 4, 0, 1, 2, 3, 11, 10], #[(false, 9), (false, 13), (false, 16), (false, 19), (true, 5)], 5⟩,
    ⟨[1, 0, 6, 9, 10, 11, 2, 8, 7, 3, 4, 5], #[(false, 1), (true, 6), (false, 20), (false, 21), (false, 22)], 4⟩,
    ⟨[1, 0, 3, 2, 10, 11, 7, 6, 9, 8, 4, 5], #[(true, 7), (false, 23), (true, 7), (false, 24), (false, 25)], 4⟩,
    ⟨[1, 0, 8, 4, 3, 11, 7, 6, 2, 10, 9, 5], #[(true, 8), (false, 21), (false, 26), (true, 8), (false, 27)], 4⟩,
    ⟨[1, 0, 8, 9, 5, 4, 7, 6, 2, 3, 11, 10], #[(true, 9), (false, 22), (false, 25), (false, 28), (true, 9)], 4⟩,
    ⟨[8, 2, 1, 9, 10, 11, 7, 6, 0, 3, 4, 5], #[(true, 10), (false, 2), (false, 29), (false, 30), (false, 31)], 4⟩,
    ⟨[6, 2, 1, 7, 10, 11, 0, 3, 9, 8, 4, 5], #[(false, 29), (false, 2), (true, 11), (false, 32), (false, 33)], 4⟩,
    ⟨[6, 2, 1, 4, 3, 11, 0, 8, 7, 10, 9, 5], #[(false, 30), (true, 12), (false, 34), (true, 12), (false, 35)], 4⟩,
    ⟨[6, 2, 1, 9, 5, 4, 0, 8, 7, 3, 11, 10], #[(false, 31), (true, 13), (false, 33), (false, 36), (true, 13)], 4⟩,
    ⟨[6, 9, 3, 2, 10, 11, 0, 8, 7, 1, 4, 5], #[(false, 37), (true, 14), (false, 3), (false, 38), (false, 39)], 4⟩,
    ⟨[6, 7, 3, 2, 8, 11, 0, 1, 4, 10, 9, 5], #[(false, 24), (false, 38), (false, 3), (true, 15), (false, 40)], 4⟩,
    ⟨[6, 7, 3, 2, 5, 4, 0, 1, 9, 8, 11, 10], #[(false, 25), (false, 39), (true, 16), (false, 41), (true, 16)], 4⟩,
    ⟨[6, 7, 10, 4, 3, 11, 0, 1, 9, 8, 2, 5], #[(false, 26), (false, 42), (true, 17), (false, 4), (false, 43)], 4⟩,
    ⟨[6, 7, 8, 4, 3, 9, 0, 1, 2, 5, 11, 10], #[(false, 27), (false, 35), (false, 43), (false, 4), (true, 18)], 4⟩,
    ⟨[6, 7, 8, 11, 5, 4, 0, 1, 2, 10, 9, 3], #[(false, 28), (false, 36), (false, 44), (true, 19), (false, 5)], 4⟩,
    ⟨[1, 0, 6, 7, 10, 11, 2, 3, 9, 8, 4, 5], #[(false, 7), (false, 6), (true, 20), (false, 45), (false, 46)], 3⟩,
    ⟨[1, 0, 6, 4, 3, 11, 2, 8, 7, 10, 9, 5], #[(false, 8), (true, 21), (false, 47), (true, 21), (false, 48)], 3⟩,
    ⟨[1, 0, 6, 9, 5, 4, 2, 8, 7, 3, 11, 10], #[(false, 9), (true, 22), (false, 46), (false, 49), (true, 22)], 3⟩,
    ⟨[1, 0, 3, 2, 10, 11, 9, 8, 7, 6, 4, 5], #[(false, 7), (true, 23), (false, 7), (false, 50), (false, 51)], 3⟩,
    ⟨[1, 0, 3, 2, 8, 11, 7, 6, 4, 10, 9, 5], #[(true, 24), (false, 50), (false, 7), (true, 24), (false, 52)], 3⟩,
    ⟨[1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10], #[(true, 25), (false, 51), (true, 25), (false, 53), (true, 25)], 3⟩,
    ⟨[1, 0, 10, 4, 3, 11, 7, 6, 9, 8, 2, 5], #[(true, 26), (false, 54), (true, 26), (false, 8), (false, 55)], 3⟩,
    ⟨[1, 0, 8, 4, 3, 9, 7, 6, 2, 5, 11, 10], #[(true, 27), (false, 48), (false, 55), (false, 8), (true, 27)], 3⟩,
    ⟨[1, 0, 8, 11, 5, 4, 7, 6, 2, 10, 9, 3], #[(true, 28), (false, 49), (false, 56), (true, 28), (false, 9)], 3⟩,
    ⟨[3, 2, 1, 0, 10, 11, 7, 6, 9, 8, 4, 5], #[(true, 29), (false, 57), (true, 29), (false, 58), (false, 59)], 3⟩,
    ⟨[8, 2, 1, 4, 3, 11, 7, 6, 0, 10, 9, 5], #[(true, 30), (false, 12), (false, 60), (true, 30), (false, 61)], 3⟩,
    ⟨[8, 2, 1, 9, 5, 4, 7, 6, 0, 3, 11, 10], #[(true, 31), (false, 13), (false, 59), (false, 62), (true, 31)], 3⟩,
    ⟨[6, 2, 1, 7, 8, 11, 0, 3, 4, 10, 9, 5], #[(false, 58), (false, 12), (false, 11), (true, 32), (false, 63)], 3⟩,
    ⟨[6, 2, 1, 7, 5, 4, 0, 3, 9, 8, 11, 10], #[(false, 59), (false, 13), (true, 33), (false, 64), (true, 33)], 3⟩,
    ⟨[6, 2, 1, 4, 3, 11, 0, 10, 9, 8, 7, 5], #[(false, 60), (false, 12), (true, 34), (false, 12), (false, 65)], 3⟩,
    ⟨[6, 2, 1, 4, 3, 9, 0, 8, 7, 5, 11, 10], #[(false, 61), (true, 35), (false, 65), (false, 12), (true, 35)], 3⟩,
    ⟨[6, 2, 1, 11, 5, 4, 0, 8, 7, 10, 9, 3], #[(false, 62), (true, 36), (false, 66), (true, 36), (false, 13)], 3⟩,
    ⟨[8, 9, 3, 2, 10, 11, 7, 6, 0, 1, 4, 5], #[(true, 37), (false, 14), (false, 7), (false, 67), (false, 68)], 3⟩,
    ⟨[6, 4, 3, 2, 1, 11, 0, 8, 7, 10, 9, 5], #[(false, 67), (true, 38), (false, 69), (true, 38), (false, 70)], 3⟩,
    ⟨[6, 9, 3, 2, 5, 4, 0, 8, 7, 1, 11, 10], #[(false, 68), (true, 39), (false, 16), (false, 71), (true, 39)], 3⟩,
    ⟨[6, 7, 3, 2, 8, 9, 0, 1, 4, 5, 11, 10], #[(false, 52), (false, 70), (false, 16), (false, 15), (true, 40)], 3⟩,
    ⟨[6, 7, 3, 2, 5, 4, 0, 1, 11, 10, 9, 8], #[(false, 53), (false, 71), (false, 16), (true, 41), (false, 16)], 3⟩,
    ⟨[6, 9, 10, 4, 3, 11, 0, 8, 7, 1, 2, 5], #[(false, 72), (true, 42), (false, 17), (false, 12), (false, 73)], 3⟩,
    ⟨[6, 7, 5, 4, 3, 2, 0, 1, 9, 8, 11, 10], #[(false, 55), (false, 73), (true, 43), (false, 74), (true, 43)], 3⟩,
    ⟨[6, 7, 10, 11, 5, 4, 0, 1, 9, 8, 2, 3], #[(false, 56), (false, 75), (true, 44), (false, 19), (false, 16)], 3⟩,
    ⟨[1, 0, 6, 7, 8, 11, 2, 3, 4, 10, 9, 5], #[(false, 24), (false, 21), (false, 20), (true, 45), (false, 76)], 2⟩,
    ⟨[1, 0, 6, 7, 5, 4, 2, 3, 9, 8, 11, 10], #[(false, 25), (false, 22), (true, 46), (false, 77), (true, 46)], 2⟩,
    ⟨[1, 0, 6, 4, 3, 11, 2, 10, 9, 8, 7, 5], #[(false, 26), (false, 21), (true, 47), (false, 21), (false, 78)], 2⟩,
    ⟨[1, 0, 6, 4, 3, 9, 2, 8, 7, 5, 11, 10], #[(false, 27), (true, 48), (false, 78), (false, 21), (true, 48)], 2⟩,
    ⟨[1, 0, 6, 11, 5, 4, 2, 8, 7, 10, 9, 3], #[(false, 28), (true, 49), (false, 79), (true, 49), (false, 22)], 2⟩,
    ⟨[1, 0, 3, 2, 6, 11, 4, 8, 7, 10, 9, 5], #[(false, 24), (true, 50), (false, 80), (true, 50), (false, 81)], 2⟩,
    ⟨[1, 0, 3, 2, 5, 4, 9, 8, 7, 6, 11, 10], #[(false, 25), (true, 51), (false, 25), (false, 82), (true, 51)], 2⟩,
    ⟨[1, 0, 3, 2, 8, 9, 7, 6, 4, 5, 11, 10], #[(true, 52), (false, 81), (false, 25), (false, 24), (true, 52)], 2⟩,
    ⟨[1, 0, 3, 2, 5, 4, 7, 6, 11, 10, 9, 8], #[(true, 53), (false, 82), (false, 25), (true, 53), (false, 25)], 2⟩,
    ⟨[1, 0, 10, 4, 3, 11, 9, 8, 7, 6, 2, 5], #[(false, 26), (true, 54), (false, 26), (false, 21), (false, 83)], 2⟩,
    ⟨[1, 0, 5, 4, 3, 2, 7, 6, 9, 8, 11, 10], #[(true, 55), (false, 83), (true, 55), (false, 84), (true, 55)], 2⟩,
    ⟨[1, 0, 10, 11, 5, 4, 7, 6, 9, 8, 2, 3], #[(true, 56), (false, 85), (true, 56), (false, 28), (false, 25)], 2⟩,
    ⟨[3, 2, 1, 0, 10, 11, 9, 8, 7, 6, 4, 5], #[(false, 29), (true, 57), (false, 29), (false, 86), (false, 87)], 4⟩,
    ⟨[3, 2, 1, 0, 8, 11, 7, 6, 4, 10, 9, 5], #[(true, 58), (false, 86), (false, 29), (true, 58), (false, 88)], 2⟩,
    ⟨[3, 2, 1, 0, 5, 4, 7, 6, 9, 8, 11, 10], #[(true, 59), (false, 87), (true, 59), (false, 89), (true, 59)], 2⟩,
    ⟨[10, 2, 1, 4, 3, 11, 7, 6, 9, 8, 0, 5], #[(true, 60), (false, 90), (true, 60), (false, 30), (false, 91)], 2⟩,
    ⟨[8, 2, 1, 4, 3, 9, 7, 6, 0, 5, 11, 10], #[(true, 61), (false, 35), (false, 91), (false, 30), (true, 61)], 2⟩,
    ⟨[8, 2, 1, 11, 5, 4, 7, 6, 0, 10, 9, 3], #[(true, 62), (false, 36), (false, 92), (true, 62), (false, 31)], 2⟩,
    ⟨[6, 2, 1, 7, 8, 9, 0, 3, 4, 5, 11, 10], #[(false, 88), (false, 35), (false, 33), (false, 32), (true, 63)], 2⟩,
    ⟨[6, 2, 1, 7, 5, 4, 0, 3, 11, 10, 9, 8], #[(false, 89), (false, 36), (false, 33), (true, 64), (false, 33)], 2⟩,
    ⟨[6, 2, 1, 4, 3, 7, 0, 5, 9, 8, 11, 10], #[(false, 91), (false, 35), (true, 65), (false, 93), (true, 65)], 2⟩,
    ⟨[6, 2, 1, 11, 5, 4, 0, 10, 9, 8, 7, 3], #[(false, 92), (false, 36), (true, 66), (false, 36), (false, 33)], 2⟩,
    ⟨[8, 4, 3, 2, 1, 11, 7, 6, 0, 10, 9, 5], #[(true, 67), (false, 38), (false, 94), (true, 67), (false, 95)], 2⟩,
    ⟨[8, 9, 3, 2, 5, 4, 7, 6, 0, 1, 11, 10], #[(true, 68), (false, 39), (false, 25), (false, 96), (true, 68)], 2⟩,
    ⟨[6, 4, 3, 2, 1, 11, 0, 10, 9, 8, 7, 5], #[(false, 94), (false, 38), (true, 69), (false, 38), (false, 97)], 4⟩,
    ⟨[6, 4, 3, 2, 1, 9, 0, 8, 7, 5, 11, 10], #[(false, 95), (true, 70), (false, 97), (false, 38), (true, 70)], 2⟩,
    ⟨[6, 11, 3, 2, 5, 4, 0, 8, 7, 10, 9, 1], #[(false, 96), (true, 71), (false, 98), (true, 71), (false, 39)], 2⟩,
    ⟨[8, 9, 10, 4, 3, 11, 7, 6, 0, 1, 2, 5], #[(true, 72), (false, 42), (false, 26), (false, 30), (false, 99)], 2⟩,
    ⟨[6, 9, 5, 4, 3, 2, 0, 8, 7, 1, 11, 10], #[(false, 99), (true, 73), (false, 43), (false, 100), (true, 73)], 2⟩,
    ⟨[6, 7, 5, 4, 3, 2, 0, 1, 11, 10, 9, 8], #[(false, 84), (false, 100), (false, 43), (true, 74), (false, 43)], 4⟩,
    ⟨[6, 9, 10, 11, 5, 4, 0, 8, 7, 1, 2, 3], #[(false, 101), (true, 75), (false, 44), (false, 36), (false, 39)], 2⟩,
    ⟨[1, 0, 6, 7, 8, 9, 2, 3, 4, 5, 11, 10], #[(false, 52), (false, 48), (false, 46), (false, 45), (true, 76)], 1⟩,
    ⟨[1, 0, 6, 7, 5, 4, 2, 3, 11, 10, 9, 8], #[(false, 53), (false, 49), (false, 46), (true, 77), (false, 46)], 1⟩,
    ⟨[1, 0, 6, 4, 3, 7, 2, 5, 9, 8, 11, 10], #[(false, 55), (false, 48), (true, 78), (false, 102), (true, 78)], 1⟩,
    ⟨[1, 0, 6, 11, 5, 4, 2, 10, 9, 8, 7, 3], #[(false, 56), (false, 49), (true, 79), (false, 49), (false, 46)], 1⟩,
    ⟨[1, 0, 3, 2, 6, 11, 4, 10, 9, 8, 7, 5], #[(false, 7), (false, 50), (true, 80), (false, 50), (false, 103)], 3⟩,
    ⟨[1, 0, 3, 2, 6, 9, 4, 8, 7, 5, 11, 10], #[(false, 52), (true, 81), (false, 103), (false, 50), (true, 81)], 1⟩,
    ⟨[1, 0, 3, 2, 5, 4, 11, 8, 7, 10, 9, 6], #[(false, 53), (true, 82), (false, 104), (true, 82), (false, 51)], 1⟩,
    ⟨[1, 0, 5, 4, 3, 2, 9, 8, 7, 6, 11, 10], #[(false, 55), (true, 83), (false, 55), (false, 105), (true, 83)], 1⟩,
    ⟨[1, 0, 5, 4, 3, 2, 7, 6, 11, 10, 9, 8], #[(true, 84), (false, 105), (false, 55), (true, 84), (false, 55)], 3⟩,
    ⟨[1, 0, 10, 11, 5, 4, 9, 8, 7, 6, 2, 3], #[(false, 56), (true, 85), (false, 56), (false, 49), (false, 51)], 1⟩,
    ⟨[3, 2, 1, 0, 6, 11, 4, 8, 7, 10, 9, 5], #[(false, 58), (true, 86), (false, 106), (true, 86), (false, 107)], 3⟩,
    ⟨[3, 2, 1, 0, 5, 4, 9, 8, 7, 6, 11, 10], #[(false, 59), (true, 87), (false, 59), (false, 108), (true, 87)], 3⟩,
    ⟨[3, 2, 1, 0, 8, 9, 7, 6, 4, 5, 11, 10], #[(true, 88), (false, 107), (false, 59), (false, 58), (true, 88)], 1⟩,
    ⟨[3, 2, 1, 0, 5, 4, 7, 6, 11, 10, 9, 8], #[(true, 89), (false, 108), (false, 59), (true, 89), (false, 59)], 1⟩,
    ⟨[10, 2, 1, 4, 3, 11, 9, 8, 7, 6, 0, 5], #[(false, 60), (true, 90), (false, 60), (false, 12), (false, 109)], 3⟩,
    ⟨[5, 2, 1, 4, 3, 0, 7, 6, 9, 8, 11, 10], #[(true, 91), (false, 109), (true, 91), (false, 110), (true, 91)], 1⟩,
    ⟨[10, 2, 1, 11, 5, 4, 7, 6, 9, 8, 0, 3], #[(true, 92), (false, 111), (true, 92), (false, 62), (false, 59)], 1⟩,
    ⟨[6, 2, 1, 4, 3, 7, 0, 5, 11, 10, 9, 8], #[(false, 110), (false, 12), (false, 65), (true, 93), (false, 65)], 3⟩,
    ⟨[10, 4, 3, 2, 1, 11, 7, 6, 9, 8, 0, 5], #[(true, 94), (false, 112), (true, 94), (false, 67), (false, 113)], 3⟩,
    ⟨[8, 4, 3, 2, 1, 9, 7, 6, 0, 5, 11, 10], #[(true, 95), (false, 70), (false, 113), (false, 67), (true, 95)], 1⟩,
    ⟨[8, 11, 3, 2, 5, 4, 7, 6, 0, 10, 9, 1], #[(true, 96), (false, 71), (false, 114), (true, 96), (false, 68)], 1⟩,
    ⟨[6, 4, 3, 2, 1, 7, 0, 5, 9, 8, 11, 10], #[(false, 113), (false, 70), (true, 97), (false, 115), (true, 97)], 3⟩,
    ⟨[6, 11, 3, 2, 5, 4, 0, 10, 9, 8, 7, 1], #[(false, 114), (false, 71), (true, 98), (false, 71), (false, 16)], 3⟩,
    ⟨[8, 9, 5, 4, 3, 2, 7, 6, 0, 1, 11, 10], #[(true, 99), (false, 73), (false, 55), (false, 116), (true, 99)], 1⟩,
    ⟨[6, 11, 5, 4, 3, 2, 0, 8, 7, 10, 9, 1], #[(false, 116), (true, 100), (false, 117), (true, 100), (false, 73)], 3⟩,
    ⟨[8, 9, 10, 11, 5, 4, 7, 6, 0, 1, 2, 3], #[(true, 101), (false, 75), (false, 56), (false, 62), (false, 68)], 1⟩,
    ⟨[1, 0, 6, 4, 3, 7, 2, 5, 11, 10, 9, 8], #[(false, 84), (false, 21), (false, 78), (true, 102), (false, 78)], 2⟩,
    ⟨[1, 0, 3, 2, 6, 7, 4, 5, 9, 8, 11, 10], #[(false, 25), (false, 81), (true, 103), (false, 118), (true, 103)], 2⟩,
    ⟨[1, 0, 3, 2, 5, 4, 11, 10, 9, 8, 7, 6], #[(false, 25), (false, 82), (true, 104), (false, 82), (false, 25)], 2⟩,
    ⟨[1, 0, 5, 4, 3, 2, 11, 8, 7, 10, 9, 6], #[(false, 84), (true, 105), (false, 119), (true, 105), (false, 83)], 2⟩,
    ⟨[3, 2, 1, 0, 6, 11, 4, 10, 9, 8, 7, 5], #[(false, 29), (false, 86), (true, 106), (false, 86), (false, 120)], 2⟩,
    ⟨[3, 2, 1, 0, 6, 9, 4, 8, 7, 5, 11, 10], #[(false, 88), (true, 107), (false, 120), (false, 86), (true, 107)], 2⟩,
    ⟨[3, 2, 1, 0, 5, 4, 11, 8, 7, 10, 9, 6], #[(false, 89), (true, 108), (false, 121), (true, 108), (false, 87)], 2⟩,
    ⟨[5, 2, 1, 4, 3, 0, 9, 8, 7, 6, 11, 10], #[(false, 91), (true, 109), (false, 91), (false, 122), (true, 109)], 2⟩,
    ⟨[5, 2, 1, 4, 3, 0, 7, 6, 11, 10, 9, 8], #[(true, 110), (false, 122), (false, 91), (true, 110), (false, 91)], 2⟩,
    ⟨[10, 2, 1, 11, 5, 4, 9, 8, 7, 6, 0, 3], #[(false, 92), (true, 111), (false, 92), (false, 36), (false, 87)], 2⟩,
    ⟨[10, 4, 3, 2, 1, 11, 9, 8, 7, 6, 0, 5], #[(false, 94), (true, 112), (false, 94), (false, 38), (false, 123)], 2⟩,
    ⟨[5, 4, 3, 2, 1, 0, 7, 6, 9, 8, 11, 10], #[(true, 113), (false, 123), (true, 113), (false, 124), (true, 113)], 2⟩,
    ⟨[10, 11, 3, 2, 5, 4, 7, 6, 9, 8, 0, 1], #[(true, 114), (false, 125), (true, 114), (false, 96), (false, 25)], 2⟩,
    ⟨[6, 4, 3, 2, 1, 7, 0, 5, 11, 10, 9, 8], #[(false, 124), (false, 38), (false, 97), (true, 115), (false, 97)], 2⟩,
    ⟨[8, 11, 5, 4, 3, 2, 7, 6, 0, 10, 9, 1], #[(true, 116), (false, 100), (false, 126), (true, 116), (false, 99)], 2⟩,
    ⟨[6, 11, 5, 4, 3, 2, 0, 10, 9, 8, 7, 1], #[(false, 126), (false, 100), (true, 117), (false, 100), (false, 43)], 2⟩,
    ⟨[1, 0, 3, 2, 6, 7, 4, 5, 11, 10, 9, 8], #[(false, 53), (false, 50), (false, 103), (true, 118), (false, 103)], 1⟩,
    ⟨[1, 0, 5, 4, 3, 2, 11, 10, 9, 8, 7, 6], #[(false, 55), (false, 105), (true, 119), (false, 105), (false, 55)], 1⟩,
    ⟨[3, 2, 1, 0, 6, 7, 4, 5, 9, 8, 11, 10], #[(false, 59), (false, 107), (true, 120), (false, 127), (true, 120)], 1⟩,
    ⟨[3, 2, 1, 0, 5, 4, 11, 10, 9, 8, 7, 6], #[(false, 59), (false, 108), (true, 121), (false, 108), (false, 59)], 1⟩,
    ⟨[5, 2, 1, 4, 3, 0, 11, 8, 7, 10, 9, 6], #[(false, 110), (true, 122), (false, 128), (true, 122), (false, 109)], 3⟩,
    ⟨[5, 4, 3, 2, 1, 0, 9, 8, 7, 6, 11, 10], #[(false, 113), (true, 123), (false, 113), (false, 129), (true, 123)], 1⟩,
    ⟨[5, 4, 3, 2, 1, 0, 7, 6, 11, 10, 9, 8], #[(true, 124), (false, 129), (false, 113), (true, 124), (false, 113)], 1⟩,
    ⟨[10, 11, 3, 2, 5, 4, 9, 8, 7, 6, 0, 1], #[(false, 114), (true, 125), (false, 114), (false, 71), (false, 51)], 1⟩,
    ⟨[10, 11, 5, 4, 3, 2, 7, 6, 9, 8, 0, 1], #[(true, 126), (false, 130), (true, 126), (false, 116), (false, 55)], 1⟩,
    ⟨[3, 2, 1, 0, 6, 7, 4, 5, 11, 10, 9, 8], #[(false, 89), (false, 86), (false, 120), (true, 127), (false, 120)], 2⟩,
    ⟨[5, 2, 1, 4, 3, 0, 11, 10, 9, 8, 7, 6], #[(false, 91), (false, 122), (true, 128), (false, 122), (false, 91)], 2⟩,
    ⟨[5, 4, 3, 2, 1, 0, 11, 8, 7, 10, 9, 6], #[(false, 124), (true, 129), (false, 131), (true, 129), (false, 123)], 2⟩,
    ⟨[10, 11, 5, 4, 3, 2, 9, 8, 7, 6, 0, 1], #[(false, 126), (true, 130), (false, 126), (false, 100), (false, 83)], 2⟩,
    ⟨[5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6], #[(false, 113), (false, 129), (true, 131), (false, 129), (false, 113)], 3⟩
  ]

private theorem identityChecked : table.checkIdentity 5 131 = true := by decide +kernel

private theorem rowsChecked (m : Fin (131+1)) : table.checkRow 5 m = true := by
  have checked : ((List.finRange (131+1)).all (table.checkRow 5)) = true := by decide +kernel
  exact List.all_eq_true.mp checked m (List.mem_finRange m)

/-- The verified 6-strand smoothing transfer. -/
def model : Model 5 (Fin (131+1)) := table.toModel 5 131 identityChecked rowsChecked

theorem closes_le (m : Fin (131+1)) : model.closes m ≤ 6 :=
  table.toModel_closes_le 5 131 identityChecked rowsChecked m

theorem vertical (m : Fin (131+1)) (i : Fin 5) : model.appendSmoothing m (i, false) = (0, m) :=
  table.toModel_vertical 5 131 identityChecked rowsChecked m i

theorem loops_le_one (m : Fin (131+1)) (i : Fin 5) :
    (model.appendSmoothing m (i, true)).1 ≤ 1 :=
  table.toModel_loops_le_one 5 131 identityChecked rowsChecked m i

theorem capLoop_fixed (m : Fin (131+1)) (i : Fin 5)
    (loops : (model.appendSmoothing m (i,true)).1 ≠ 0) :
    (model.appendSmoothing m (i,true)).2 = m := by
  let preserves (m : Fin (131+1)) (i : Fin 5) : Bool :=
    decide ((model.appendSmoothing m (i,true)).1 ≠ 0 → (model.appendSmoothing m (i,true)).2 = m)
  have checked : ((List.finRange 132).all fun state => (List.finRange 5).all (preserves state)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked m (List.mem_finRange m))
    i (List.mem_finRange i)) loops

end Jones.BoundaryMatchingTransfer.Strands6
