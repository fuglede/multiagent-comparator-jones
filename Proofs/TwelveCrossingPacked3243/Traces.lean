import Proofs.TwelveCrossingPacked3243.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3243

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def first0 : List Bool := [false, true, false, true, false]

def first1 : List Bool := [false, true, false, false, true]

def first2 : List Bool := [false, false, true, false, true]

def seconds0 : List (List Bool) := [
    [true, true, true, false, true, false],
    [true, true, false, true, true, false],
    [true, false, true, true, true, false]
  ]

def seconds1 : List (List Bool) := [
    [true, true, false, true, false, true],
    [true, false, true, true, false, true],
    [false, true, true, true, false, true]
  ]

def seconds2 : List (List Bool) := [
    [true, false, true, false, true, true],
    [false, true, true, false, true, true],
    [false, true, false, true, true, true]
  ]

def firsts : List (List Bool) := [first0] ++ [first1] ++ [first2]

def seconds : List (List Bool) := seconds0 ++ seconds1 ++ seconds2

def thirds : List (List Bool) := [
    [true, true, false, true, false, false, false],
    [true, false, true, true, false, false, false],
    [true, true, false, false, true, false, false],
    [true, false, true, false, true, false, false],
    [false, true, true, false, true, false, false],
    [true, false, false, true, true, false, false],
    [false, true, false, true, true, false, false],
    [true, true, false, false, false, true, false],
    [true, false, true, false, false, true, false],
    [false, true, true, false, false, true, false],
    [true, false, false, true, false, true, false],
    [false, true, false, true, false, true, false],
    [false, false, true, true, false, true, false],
    [true, false, false, false, true, true, false],
    [false, true, false, false, true, true, false],
    [false, false, true, false, true, true, false],
    [true, false, true, false, false, false, true],
    [false, true, true, false, false, false, true],
    [true, false, false, true, false, false, true],
    [false, true, false, true, false, false, true],
    [false, false, true, true, false, false, true],
    [true, false, false, false, true, false, true],
    [false, true, false, false, true, false, true],
    [false, false, true, false, true, false, true],
    [false, false, false, true, true, false, true],
    [false, true, false, false, false, true, true],
    [false, false, true, false, false, true, true],
    [false, false, false, true, false, true, true]
  ]

end Jones.TwelveCrossing.PackedProfiles.P3243
