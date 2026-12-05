import Proofs.TwelveCrossingPacked2622.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2622

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def first0 : List Bool := [false, true, true, true, true, true, false, true]

def first1 : List Bool := [false, true, true, true, true, false, true, true]

def first2 : List Bool := [false, true, true, true, false, true, true, true]

def first3 : List Bool := [false, true, true, false, true, true, true, true]

def first4 : List Bool := [false, true, false, true, true, true, true, true]

def seconds0 : List (List Bool) :=  [
    [true, false, true, false, false, false, false, false],
    [true, false, false, true, false, false, false, false],
    [false, true, false, true, false, false, false, false],
    [true, false, false, false, true, false, false, false],
    [false, true, false, false, true, false, false, false],
    [false, false, true, false, true, false, false, false],
    [true, false, false, false, false, true, false, false],
    [false, true, false, false, false, true, false, false],
    [false, false, true, false, false, true, false, false],
    [false, false, false, true, false, true, false, false],
    [true, false, false, false, false, false, true, false],
    [false, true, false, false, false, false, true, false],
    [false, false, true, false, false, false, true, false],
    [false, false, false, true, false, false, true, false],
    [false, false, false, false, true, false, true, false],
    [false, true, false, false, false, false, false, true],
    [false, false, true, false, false, false, false, true],
    [false, false, false, true, false, false, false, true],
    [false, false, false, false, true, false, false, true],
    [false, false, false, false, false, true, false, true]
  ]

def firsts : List (List Bool) := [first0] ++ [first1] ++ [first2] ++ [first3] ++ [first4]

def seconds : List (List Bool) := seconds0

def thirds : List (List Bool) := [[true, false, true, false], [false, true, false, true]]

end Jones.TwelveCrossing.PackedProfiles.P2622
