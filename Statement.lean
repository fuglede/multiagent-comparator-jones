/-!
# Jones polynomial of a closed braid

The braid presentation uses Alexander's braiding theorem and
[Markov's theorem](https://arxiv.org/abs/math/0202186) to model oriented links.
The coefficient formula is the writhe-normalized bracket state sum from
[Kauffman's state model](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kauffmanjones.pdf).
-/

namespace Jones

inductive Sign where
  | positive
  | negative
  deriving DecidableEq

def Sign.exponent : Sign → Int
  | .positive => 1
  | .negative => -1

def Sign.flip : Sign → Sign
  | .positive => .negative
  | .negative => .positive

/-- Generator σ_(i+1) or its inverse, on a braid with `n + 1` strands.
    Index `i` crosses the strands in zero-based positions `i` and `i + 1`. -/
structure Crossing (n : Nat) where
  index : Fin n
  sign : Sign
  deriving DecidableEq

def Crossing.widen (c : Crossing n) : Crossing (n + 1) :=
  ⟨c.index.castSucc, c.sign⟩

abbrev BraidWord (n : Nat) := List (Crossing n)

structure Braid where
  /-- The number of gaps between strands. A braid has `gaps + 1` strands. -/
  gaps : Nat
  word : BraidWord gaps

def unknot : Braid := ⟨0, []⟩

/-- The Artin presentation, with free cancellation and replacement in a word. -/
inductive BraidStep {n : Nat} : BraidWord n → BraidWord n → Prop where
  | cancel (i : Fin n) (s : Sign) :
      BraidStep [⟨i, s⟩, ⟨i, s.flip⟩] []
  | commute (i j : Fin n) (separated : i.val + 1 < j.val) :
      BraidStep [⟨i, .positive⟩, ⟨j, .positive⟩] [⟨j, .positive⟩, ⟨i, .positive⟩]
  | braid (i j : Fin n) (adjacent : i.val + 1 = j.val) :
      BraidStep [⟨i, .positive⟩, ⟨j, .positive⟩, ⟨i, .positive⟩]
                [⟨j, .positive⟩, ⟨i, .positive⟩, ⟨j, .positive⟩]
  | context (front back : BraidWord n) {a b : BraidWord n} (step : BraidStep a b) :
      BraidStep (front ++ a ++ back) (front ++ b ++ back)

/-- Cycling a word gives conjugation once Artin moves are allowed.
    Stabilization adds a rightmost strand and crosses it once. -/
inductive MarkovStep : Braid → Braid → Prop where
  | artin {n : Nat} {a b : BraidWord n} (step : BraidStep a b) :
      MarkovStep ⟨n, a⟩ ⟨n, b⟩
  | cycle {n : Nat} (a b : BraidWord n) :
      MarkovStep ⟨n, a ++ b⟩ ⟨n, b ++ a⟩
  | stabilize {n : Nat} (w : BraidWord n) (s : Sign) :
      MarkovStep ⟨n, w⟩ ⟨n + 1, w.map Crossing.widen ++ [⟨Fin.last n, s⟩]⟩

/-- By Markov's theorem this represents isotopy of oriented closures. -/
inductive MarkovEquivalent : Braid → Braid → Prop where
  | step {a b : Braid} (move : MarkovStep a b) : MarkovEquivalent a b
  | refl (a : Braid) : MarkovEquivalent a a
  | symm {a b : Braid} : MarkovEquivalent a b → MarkovEquivalent b a
  | trans {a b c : Braid} :
      MarkovEquivalent a b → MarkovEquivalent b c → MarkovEquivalent a c

def IsUnknot (b : Braid) : Prop := MarkovEquivalent b unknot

inductive Routing where
  | crossed
  | vertical
  | capCup

/-- A vertex records the row boundary and the zero-based strand position. -/
abbrev Vertex := Nat × Nat
abbrev Edge := Vertex × Vertex

def rowEdges (row : Nat) (index : Fin n) (routing : Routing) : List Edge :=
  let i := index.val
  let through (j : Nat) : Edge := ((row, j), (row + 1, j))
  let others := ((List.range (n + 1)).filter fun j => j != i && j != i + 1).map through
  let pair : List Edge :=
    match routing with
    | .crossed => [((row, i), (row + 1, i + 1)), ((row, i + 1), (row + 1, i))]
    | .vertical => [through i, through (i + 1)]
    | .capCup => [((row, i), (row, i + 1)), ((row + 1, i), (row + 1, i + 1))]
  pair ++ others

/-- Merge the connected components containing the endpoints of an edge. -/
def joinComponents (components : List (List Vertex)) (edge : Edge) : List (List Vertex) :=
  let (incident, rest) := components.partition fun c => c.contains edge.1 || c.contains edge.2
  incident.flatten :: rest

/-- Count components after joining the bottom endpoints to the matching top endpoints.
    A crossed row follows the two strands through the crossing without merging them. -/
def componentCount (rows : List (Fin n × Routing)) : Nat :=
  let columns := List.range (n + 1)
  let singletons := (List.range (rows.length + 1)).flatMap fun row =>
    columns.map fun col => [(row, col)]
  let edges := rows.zipIdx.flatMap fun ((i, routing), row) => rowEdges row i routing
  let closure := columns.map fun col => ((rows.length, col), (0, col))
  ((edges ++ closure).foldl joinComponents singletons).length

/-- Alexander's theorem represents every oriented knot by a braid with one closure component. -/
def IsKnot (b : Braid) : Prop :=
  componentCount (b.word.map fun c => (c.index, .crossed)) = 1

/-- Each state records its smoothed rows and the exponent of its monomial weight.
    A positive crossing has weights A for the vertical smoothing and A⁻¹ for the cap and cup.
    A negative crossing exchanges those weights. -/
def bracketStates : BraidWord n → List (List (Fin n × Routing) × Int)
  | [] => [([], 0)]
  | c :: word =>
    (bracketStates word).flatMap fun (rows, exponent) =>
      let s := c.sign.exponent
      [((c.index, .vertical) :: rows, exponent + s), ((c.index, .capCup) :: rows, exponent - s)]

/-- The coefficient of A^e in the constant Laurent polynomial 1. -/
def oneCoefficient (e : Int) : Int := if e = 0 then 1 else 0

/-- Coefficients of (-A² - A⁻²)^m. -/
def loopPowerCoefficient : Nat → Int → Int
  | 0, e => oneCoefficient e
  | m + 1, e => -loopPowerCoefficient m (e - 2) - loopPowerCoefficient m (e + 2)

/-- The coefficient of A^e in V(t) at t = A⁻⁴.
    The state sum uses one loop factor per circle beyond the first and is normalized
    by (-A³)^(-w), where w is the writhe. -/
def jonesCoefficient (b : Braid) (e : Int) : Int :=
  let writhe := (b.word.map fun c => c.sign.exponent).sum
  let sign : Int := if writhe % 2 = 0 then 1 else -1
  sign * ((bracketStates b.word).map fun (rows, exponent) =>
    loopPowerCoefficient (componentCount rows - 1) (e + 3 * writhe - exponent)).sum

end Jones
