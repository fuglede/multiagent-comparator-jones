import Proofs.ThirteenCrossingProfileBatches

/-! Unsigned orders for the six-strand profile `[2,2,5,2,2]`. -/

namespace Jones.ThirteenCrossing.Profile22522

def batch00 : List (List Nat) := [
  [0, 1, 0, 2, 3, 2, 2, 2, 1, 2, 4, 3, 4],
  [0, 1, 0, 2, 2, 3, 2, 2, 1, 2, 4, 3, 4]
]

def batch01 : List (List Nat) := [
  [0, 1, 0, 2, 2, 2, 4, 3, 2, 1, 2, 4, 3],
  [0, 1, 0, 2, 2, 2, 3, 2, 1, 2, 4, 3, 4]
]

def batch02 : List (List Nat) := [
  [0, 1, 0, 2, 3, 2, 2, 1, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 4, 3, 2, 1, 2, 4, 3, 2]
]

def batch03 : List (List Nat) := [
  [0, 1, 0, 2, 2, 3, 2, 1, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 2, 1, 3, 2, 4, 3, 2, 4]
]

def batch04 : List (List Nat) := [
  [0, 1, 0, 2, 2, 4, 3, 2, 1, 2, 2, 4, 3],
  [0, 1, 0, 2, 2, 3, 2, 1, 2, 2, 4, 3, 4]
]

def batch05 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 3, 2, 4, 3, 2, 2, 4],
  [0, 1, 0, 2, 3, 2, 1, 2, 2, 4, 3, 2, 4]
]

def batch06 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 3, 2, 2, 4, 3, 2, 4],
  [0, 1, 0, 2, 2, 1, 2, 3, 2, 4, 3, 2, 4]
]

def batch07 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 4, 3, 2, 2, 2, 4, 3],
  [0, 1, 0, 2, 2, 1, 3, 2, 2, 2, 4, 3, 4]
]

def batch08 : List (List Nat) := [
  [0, 1, 0, 2, 2, 1, 2, 4, 3, 2, 2, 4, 3],
  [0, 1, 0, 2, 2, 1, 2, 3, 2, 2, 4, 3, 4]
]

def batch09 : List (List Nat) := [
  [0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 2, 2, 4],
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 4, 3, 2, 2]
]

def batch10 : List (List Nat) := [
  [0, 1, 0, 2, 1, 3, 2, 2, 4, 3, 2, 2, 4],
  [0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 2, 2, 4]
]

def batch11 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 2, 4, 3, 2],
  [0, 1, 0, 2, 1, 3, 2, 2, 2, 4, 3, 2, 4]
]

def batch12 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 4, 3, 2, 2, 4, 3, 2],
  [0, 1, 0, 2, 1, 2, 3, 2, 2, 4, 3, 2, 4]
]

def batch13 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 2, 4, 3, 2, 4, 3, 2],
  [0, 1, 0, 2, 1, 2, 2, 3, 2, 4, 3, 2, 4]
]

def batch14 : List (List Nat) := [
  [0, 1, 0, 2, 1, 4, 3, 2, 2, 2, 2, 4, 3],
  [0, 1, 0, 2, 1, 3, 2, 2, 2, 2, 4, 3, 4]
]

def batch15 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 4, 3, 2, 2, 2, 4, 3],
  [0, 1, 0, 2, 1, 2, 3, 2, 2, 2, 4, 3, 4]
]

def batch16 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 2, 4, 3, 2, 2, 4, 3],
  [0, 1, 0, 2, 1, 2, 2, 3, 2, 2, 4, 3, 4]
]

def batch17 : List (List Nat) := [
  [0, 1, 0, 2, 1, 2, 2, 2, 4, 3, 2, 4, 3],
  [0, 1, 0, 2, 1, 2, 2, 2, 3, 2, 4, 3, 4]
]

def batches : List (List (List Nat)) := [batch00,batch01,batch02,batch03,batch04,batch05,batch06,batch07,batch08,batch09,batch10,batch11,batch12,batch13,batch14,batch15,batch16,batch17]

end Jones.ThirteenCrossing.Profile22522
