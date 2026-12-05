import Proofs.TwelveCrossingPacked3522.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3522

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def first0 : List Bool := [false, true, true, true, false, true, false, true]

def first1 : List Bool := [false, true, true, false, true, true, false, true]

def first2 : List Bool := [false, true, false, true, true, true, false, true]

def first3 : List Bool := [false, false, true, true, true, true, false, true]

def first4 : List Bool := [false, true, true, false, true, false, true, true]

def first5 : List Bool := [false, true, false, true, true, false, true, true]

def first6 : List Bool := [false, false, true, true, true, false, true, true]

def first7 : List Bool := [false, true, false, true, false, true, true, true]

def first8 : List Bool := [false, false, true, true, false, true, true, true]

def first9 : List Bool := [false, false, true, false, true, true, true, true]

def seconds0 : List (List Bool) := [[true, false, true, false, false, false, false], [true, false, false, true, false, false, false], [false, true, false, true, false, false, false], [true, false, false, false, true, false, false], [false, true, false, false, true, false, false], [false, false, true, false, true, false, false], [true, false, false, false, false, true, false], [false, true, false, false, false, true, false], [false, false, true, false, false, true, false], [false, false, false, true, false, true, false], [false, true, false, false, false, false, true], [false, false, true, false, false, false, true], [false, false, false, true, false, false, true], [false, false, false, false, true, false, true]]

def firsts : List (List Bool) := [first0] ++ [first1] ++ [first2] ++ [first3] ++ [first4] ++ [first5] ++ [first6] ++ [first7] ++ [first8] ++ [first9]

def seconds : List (List Bool) := seconds0

def thirds : List (List Bool) := [[true, false, true, false], [false, true, false, true]]

end Jones.TwelveCrossing.PackedProfiles.P3522
