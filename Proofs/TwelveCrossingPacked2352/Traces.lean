import Proofs.TwelveCrossingPacked2352.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2352

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def first0 : List Bool := [false, true, true, false, true]

def first1 : List Bool := [false, true, false, true, true]

def seconds0 : List (List Bool) := [[true, true, true, true, false, true, false, false], [true, true, true, false, true, true, false, false], [true, true, false, true, true, true, false, false], [true, false, true, true, true, true, false, false], [true, true, true, true, false, false, true, false], [true, true, true, false, true, false, true, false]]

def seconds1 : List (List Bool) := [[true, true, false, true, true, false, true, false], [true, false, true, true, true, false, true, false], [false, true, true, true, true, false, true, false], [true, true, true, false, false, true, true, false], [true, true, false, true, false, true, true, false], [true, false, true, true, false, true, true, false]]

def seconds2 : List (List Bool) := [[false, true, true, true, false, true, true, false], [true, true, false, false, true, true, true, false], [true, false, true, false, true, true, true, false], [false, true, true, false, true, true, true, false], [true, false, false, true, true, true, true, false], [false, true, false, true, true, true, true, false]]

def seconds3 : List (List Bool) := [[true, true, true, false, true, false, false, true], [true, true, false, true, true, false, false, true], [true, false, true, true, true, false, false, true], [false, true, true, true, true, false, false, true], [true, true, true, false, false, true, false, true], [true, true, false, true, false, true, false, true]]

def seconds4 : List (List Bool) := [[true, false, true, true, false, true, false, true], [false, true, true, true, false, true, false, true], [true, true, false, false, true, true, false, true], [true, false, true, false, true, true, false, true], [false, true, true, false, true, true, false, true], [true, false, false, true, true, true, false, true]]

def seconds5 : List (List Bool) := [[false, true, false, true, true, true, false, true], [false, false, true, true, true, true, false, true], [true, true, false, true, false, false, true, true], [true, false, true, true, false, false, true, true], [false, true, true, true, false, false, true, true], [true, true, false, false, true, false, true, true]]

def seconds6 : List (List Bool) := [[true, false, true, false, true, false, true, true], [false, true, true, false, true, false, true, true], [true, false, false, true, true, false, true, true], [false, true, false, true, true, false, true, true], [false, false, true, true, true, false, true, true], [true, false, true, false, false, true, true, true]]

def seconds7 : List (List Bool) := [[false, true, true, false, false, true, true, true], [true, false, false, true, false, true, true, true], [false, true, false, true, false, true, true, true], [false, false, true, true, false, true, true, true], [false, true, false, false, true, true, true, true], [false, false, true, false, true, true, true, true]]

def firsts : List (List Bool) := [first0] ++ [first1]

def seconds : List (List Bool) := seconds0 ++ seconds1 ++ seconds2 ++ seconds3 ++ seconds4 ++ seconds5 ++ seconds6 ++ seconds7

def thirds : List (List Bool) := [[true, false, true, false, false, false, false], [true, false, false, true, false, false, false], [false, true, false, true, false, false, false], [true, false, false, false, true, false, false], [false, true, false, false, true, false, false], [false, false, true, false, true, false, false], [true, false, false, false, false, true, false], [false, true, false, false, false, true, false], [false, false, true, false, false, true, false], [false, false, false, true, false, true, false], [false, true, false, false, false, false, true], [false, false, true, false, false, false, true], [false, false, false, true, false, false, true], [false, false, false, false, true, false, true]]

end Jones.TwelveCrossing.PackedProfiles.P2352
