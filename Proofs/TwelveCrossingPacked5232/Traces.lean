import Proofs.TwelveCrossingPacked5232.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5232

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def first0 : List Bool := [false, true, false, true, false, false, false]

def first1 : List Bool := [false, true, false, false, true, false, false]

def first2 : List Bool := [false, false, true, false, true, false, false]

def first3 : List Bool := [false, true, false, false, false, true, false]

def first4 : List Bool := [false, false, true, false, false, true, false]

def first5 : List Bool := [false, false, false, true, false, true, false]

def first6 : List Bool := [false, true, false, false, false, false, true]

def first7 : List Bool := [false, false, true, false, false, false, true]

def first8 : List Bool := [false, false, false, true, false, false, true]

def first9 : List Bool := [false, false, false, false, true, false, true]

def seconds0 : List (List Bool) := [[true, true, false, true, false], [true, false, true, true, false], [true, false, true, false, true], [false, true, true, false, true], [false, true, false, true, true]]

def firsts : List (List Bool) := [first0] ++ [first1] ++ [first2] ++ [first3] ++ [first4] ++ [first5] ++ [first6] ++ [first7] ++ [first8] ++ [first9]

def seconds : List (List Bool) := seconds0

def thirds : List (List Bool) := [[true, false, true, false, false], [true, false, false, true, false], [false, true, false, true, false], [false, true, false, false, true], [false, false, true, false, true]]

end Jones.TwelveCrossing.PackedProfiles.P5232
