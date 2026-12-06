import Proofs.TwelveCrossingPacked3423.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3423

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def first0 : List Bool := [false, true, true, true, false, true, false]

def first1 : List Bool := [false, true, true, false, true, true, false]

def first2 : List Bool := [false, true, false, true, true, true, false]

def first3 : List Bool := [false, true, true, true, false, false, true]

def first4 : List Bool := [false, true, true, false, true, false, true]

def first5 : List Bool := [false, true, false, true, true, false, true]

def first6 : List Bool := [false, false, true, true, true, false, true]

def first7 : List Bool := [false, true, true, false, false, true, true]

def first8 : List Bool := [false, true, false, true, false, true, true]

def first9 : List Bool := [false, false, true, true, false, true, true]

def first10 : List Bool := [false, true, false, false, true, true, true]

def first11 : List Bool := [false, false, true, false, true, true, true]

def seconds0 : List (List Bool) := [[true, false, true, false, false, false], [true, false, false, true, false, false], [false, true, false, true, false, false], [true, false, false, false, true, false], [false, true, false, false, true, false], [false, false, true, false, true, false], [false, true, false, false, false, true], [false, false, true, false, false, true], [false, false, false, true, false, true]]

def firsts : List (List Bool) := [first0] ++ [first1] ++ [first2] ++ [first3] ++ [first4] ++ [first5] ++ [first6] ++ [first7] ++ [first8] ++ [first9] ++ [first10] ++ [first11]

def seconds : List (List Bool) := seconds0

def thirds : List (List Bool) := [[true, true, false, true, false], [true, false, true, true, false], [true, false, true, false, true], [false, true, true, false, true], [false, true, false, true, true]]

end Jones.TwelveCrossing.PackedProfiles.P3423
