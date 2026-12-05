import Proofs.SmoothingBlockCheck
import Proofs.SmoothingBlockEmbedding

/-! Smoothing profiles of the adjacent three-crossing braid relation. -/

namespace Jones.ReidemeisterThreeSmoothing

open SmoothingBlockReduction

inductive Side where
  | aba | bab
  deriving DecidableEq

inductive Sector where
  | none | first | middle | last | firstMiddle | outer | middleLast | all
  deriving DecidableEq

inductive Shape where
  | identity | a | b | ab | ba
  deriving DecidableEq

def firstGap : Side → Fin 2
  | .aba => 0
  | .bab => 1

def middleGap : Side → Fin 2
  | .aba => 1
  | .bab => 0

def bits : Sector → Bool × Bool × Bool
  | .none => (false,false,false)
  | .first => (true,false,false)
  | .middle => (false,true,false)
  | .last => (false,false,true)
  | .firstMiddle => (true,true,false)
  | .outer => (true,false,true)
  | .middleLast => (false,true,true)
  | .all => (true,true,true)

def bitRoute (b : Bool) : Routing := if b then .capCup else .vertical

def smallRows (side : Side) (s : Sector) : Rows 2 :=
  [(firstGap side,bitRoute (bits s).1),(middleGap side,bitRoute (bits s).2.1),(firstGap side,bitRoute (bits s).2.2)]

@[simp] theorem smallRows_length (side : Side) (s : Sector) : (smallRows side s).length = 3 := rfl

/-- The diagram shapes shared by the five surviving sectors. -/
def shape : Side → Sector → Shape
  | _, .none => .identity
  | .aba, .middle => .b
  | .bab, .middle => .a
  | .aba, .firstMiddle => .ab
  | .bab, .firstMiddle => .ba
  | .aba, .middleLast => .ba
  | .bab, .middleLast => .ab
  | .aba, _ => .a
  | .bab, _ => .b

def circles (s : Sector) : Nat := if s = .outer then 1 else 0

/-- A fixed boundary diagram for each resolved tangle shape. -/
def diagram : Shape → List Edge
  | .identity => boundaryDiagram (smallRows .aba .none)
  | .a => boundaryDiagram (smallRows .aba .first)
  | .b => boundaryDiagram (smallRows .aba .middle)
  | .ab => boundaryDiagram (smallRows .aba .firstMiddle)
  | .ba => boundaryDiagram (smallRows .aba .middleLast)

private theorem checked (side : Side) (s : Sector) :
    check (smallRows side s) (diagram (shape side s)) (circles s) = true := by
  cases side <;> cases s <;> decide +kernel

/-- Every local sector reduces to its boundary diagram and its interior circles. -/
def localReduction (side : Side) (s : Sector) : Reduction (smallRows side s) (diagram (shape side s)) (circles s) :=
  reductionOfCheck _ _ _ (checked side s)

def crossedRows (side : Side) : Rows 2 :=
  [(firstGap side,.crossed),(middleGap side,.crossed),(firstGap side,.crossed)]

def crossedDiagram : List Edge := boundaryDiagram (crossedRows .aba)

private theorem checked_crossed (side : Side) : check (crossedRows side) crossedDiagram 0 = true := by
  cases side <;> decide +kernel

/-- The crossed closure uses the same boundary matching on both sides. -/
def localCrossed (side : Side) : Reduction (crossedRows side) crossedDiagram 0 :=
  reductionOfCheck _ _ _ (checked_crossed side)

variable {n : Nat} (i j : Fin n) (adjacent : i.val+1 = j.val)

def wideGap (k : Fin 2) : Fin n := if k = 0 then i else j

def embed (rows : Rows 2) : Embedding 2 n rows where
  column k := i.val + k
  gap := wideGap i j
  valid := by intro k hk; have := j.isLt; omega
  injective := by intro a _ b _ eq; omega
  adjacent := by
    intro r _
    have choices : r.1 = 0 ∨ r.1 = 1 := by
      have bound := r.1.isLt
      have disj : r.1.val = 0 ∨ r.1.val = 1 := by omega
      exact disj.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    rcases choices with h | h <;> simp [wideGap,h,← adjacent] <;> omega

def rows (side : Side) (s : Sector) : Rows n := (smallRows side s).map fun r => (wideGap i j r.1,r.2)

@[simp] theorem rows_length (side : Side) (s : Sector) : (rows i j side s).length = 3 := by
  simp [rows]

def wideDiagram (s : Shape) : List Edge := embedDiagram 2 n (fun k => i.val+k) (diagram s)

/-- Put the verified local sector on any adjacent strand triple. -/
noncomputable def reduction (side : Side) (s : Sector) : Reduction (rows i j side s) (wideDiagram i (shape side s)) (circles s) :=
  (embed i j adjacent (smallRows side s)).reduction (localReduction side s)

def wideCrossedRows (side : Side) : Rows n := (crossedRows side).map fun r => (wideGap i j r.1,r.2)

noncomputable def crossedReduction (side : Side) :
    Reduction (wideCrossedRows i j side) (embedDiagram 2 n (fun k => i.val+k) crossedDiagram) 0 :=
  (embed i j adjacent (crossedRows side)).reduction (localCrossed side)

include adjacent in
/-- Knot status agrees in the crossed geometry, with arbitrary suffix. -/
theorem crossedCount (tail : Rows n) :
    componentCount (wideCrossedRows i j .aba ++ tail) = componentCount (wideCrossedRows i j .bab ++ tail) :=
  ((crossedReduction i j adjacent .aba).componentCount_eq tail).trans ((crossedReduction i j adjacent .bab).componentCount_eq tail).symm

end Jones.ReidemeisterThreeSmoothing
