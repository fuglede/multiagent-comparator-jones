import Proofs.FourStrandTrace

/-!
# Second-order transfer over an integer coefficient algebra

The four entries record the value, the two rescaled first derivatives,
and the rescaled mixed derivative. The transfer uses only the integer
constants, addition, subtraction, and multiplication. It can therefore
be evaluated over integer polynomials and then specialized at a run
parameter.
-/

namespace Jones.TL₄.FoldKernelTransfer

/-- The part of the trace jet needed for the scaled second derivative. -/
structure SecondTraceJet (K : Type) where
  value : K
  first : K
  firstScaled : K
  secondScaled : K

namespace SecondTraceJet

/-- Add second-order trace jets componentwise. -/
def add [Add K] (a b : SecondTraceJet K) : SecondTraceJet K :=
  ⟨a.value+b.value,a.first+b.first,a.firstScaled+b.firstScaled,a.secondScaled+b.secondScaled⟩

/-- Multiply second-order trace jets by the product rule. -/
def mul [Add K] [Mul K] (a b : SecondTraceJet K) : SecondTraceJet K :=
  ⟨a.value*b.value,a.value*b.first+a.first*b.value,
    a.value*b.firstScaled+a.firstScaled*b.value,
    (a.value*b.secondScaled+a.first*b.firstScaled)+(a.firstScaled*b.first+a.secondScaled*b.value)⟩

private def map (f : A → B) (a : SecondTraceJet A) : SecondTraceJet B :=
  ⟨f a.value,f a.first,f a.firstScaled,f a.secondScaled⟩

/-- A stored matrix of the three-dimensional Burau transfer. -/
abbrev Matrix (K : Type) := Vector (Vector (SecondTraceJet K) 3) 3

/-- Create a jet from the value and two derivatives. -/
def entry [Mul K] (c : Int → K) (v x y : K) : SecondTraceJet K :=
  ⟨v,x,c 3*x,y⟩

/-- Transfer for a signed power of the first squared generator. -/
def firstRun [Add K] [Sub K] [Mul K] (c : Int → K) (n : K) : Matrix K :=
  let j := entry c
  let zero := j (c 0) (c 0) (c 0)
  let one := j (c 1) (c 0) (c 0)
  #v[#v[j (c 1) (c 2*n) (c 12*n*n+c 6*n),
      j (c (-2)*n) (c (-1)*n*(c 2*n+c 1)) (c (-4)*n*(n+c 1)*(c 2*n+c 1)),zero],
    #v[zero,one,zero],
    #v[zero,j (c (-2)*n) (n*(c 2*n+c 1)) (c (-2)*n*(c 2*n-c 1)*(c 2*n+c 1)),
      j (c 1) (c (-2)*n) (c 12*n*n-c 6*n)]]

/-- Transfer for a signed power of the second squared generator. -/
def secondRun [Add K] [Sub K] [Mul K] (c : Int → K) (n : K) : Matrix K :=
  let j := entry c
  #v[#v[j (c 1-c 2*n) (n*(c 1-c 2*n)) (c 2*n*(c 1-c 4*n*n)),
      j (c (-2)*n) (c (-1)*n*(c 3+c 2*n)) (c (-2)*n*(c 11+c 12*n+c 4*n*n)),
      j (c 2*n) (n*(c 3+c 2*n)) (c 2*n*(c 11+c 12*n+c 4*n*n))],
    #v[j (c 0) (c 2*n*(c 2*n-c 1)) (c 6*n*(c 1-c 2*n)),
      j (c 1) (c 4*n*n) (c 24*n*n),
      j (c 0) (c (-2)*n*(c 1+c 2*n)) (c (-6)*n*(c 1+c 2*n))],
    #v[j (c (-2)*n) (n*(c 1+c 2*n)) (c 2*n*(c 1-c 4*n*n)),
      j (c (-2)*n) (n*(c 2*n-c 1)) (c (-4)*n*(c 1-c 3*n+c 2*n*n)),
      j (c 1+c 2*n) (c (-1)*n*(c 1+c 2*n)) (c (-2)*n*(c 1-c 4*n*n))]]

/-- Transfer for the positive reference word. -/
def reference [Mul K] (c : Int → K) : Matrix K :=
  let j (v x y : Int) := entry c (c v) (c x) (c y)
  #v[#v[j (-1) 2 (-6),j (-1) 1 0,j 2 (-3) 6],
    #v[j (-1) 2 (-6),j (-1) 1 0,j 1 (-1) 0],
    #v[j 0 0 0,j (-1) 1 0,j 1 (-1) 0]]

/-- Multiply the three-dimensional jet matrices. -/
def mulMatrix [Add K] [Mul K] (a b : Matrix K) : Matrix K :=
  Vector.ofFn fun i : Fin 3 => Vector.ofFn fun j : Fin 3 =>
    ((a[i.val][0].mul b[0][j.val]).add (a[i.val][1].mul b[1][j.val])).add (a[i.val][2].mul b[2][j.val])

/-- The stored transfer for signed squared runs. A `true` flag denotes a
run of the second generator. -/
def transfer [Add K] [Sub K] [Mul K] (c : Int → K) (runs : List (Bool × K)) : Matrix K :=
  runs.foldr (fun (side,n) tail => mulMatrix (if side then secondRun c n else firstRun c n) tail) (reference c)

/-- Three times the second derivative of the standard Burau trace. -/
def traceSecond [Add K] [Sub K] [Mul K] (c : Int → K) (runs : List (Bool × K)) : K :=
  let m := transfer c runs
  m[0][0].secondScaled+m[1][1].secondScaled+m[2][2].secondScaled

private def mapMatrix (f : A → B) (m : Matrix A) : Matrix B := m.map fun row => row.map (map f)

section Map
variable [Add A] [Sub A] [Mul A] [Add B] [Sub B] [Mul B]
variable (f : A → B) (cA : Int → A) (cB : Int → B)
variable (map_c : ∀ n, f (cA n) = cB n)
variable (map_add : ∀ a b, f (a+b) = f a+f b)
variable (map_sub : ∀ a b, f (a-b) = f a-f b)
variable (map_mul : ∀ a b, f (a*b) = f a*f b)

include map_c map_add map_sub map_mul in
private theorem map_firstRun (n : A) : mapMatrix f (firstRun cA n) = firstRun cB (f n) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have ri : i=0 ∨ i=1 ∨ i=2 := by omega
  have rj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases ri with rfl | rfl | rfl <;> rcases rj with rfl | rfl | rfl <;>
    simp [mapMatrix,firstRun,entry,map,map_c,map_add,map_sub,map_mul]

include map_c map_add map_sub map_mul in
private theorem map_secondRun (n : A) : mapMatrix f (secondRun cA n) = secondRun cB (f n) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have ri : i=0 ∨ i=1 ∨ i=2 := by omega
  have rj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases ri with rfl | rfl | rfl <;> rcases rj with rfl | rfl | rfl <;>
    simp [mapMatrix,secondRun,entry,map,map_c,map_add,map_sub,map_mul]

omit [Add A] [Sub A] [Add B] [Sub B] in
include map_c map_mul in
private theorem map_ref : mapMatrix f (reference cA) = reference cB := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have ri : i=0 ∨ i=1 ∨ i=2 := by omega
  have rj : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases ri with rfl | rfl | rfl <;> rcases rj with rfl | rfl | rfl <;>
    simp [mapMatrix,reference,entry,map,map_c,map_mul]

omit [Sub A] [Mul A] [Sub B] [Mul B] in
include map_add in
private theorem map_jet_add (a b : SecondTraceJet A) :
    map f (a.add b) = (map f a).add (map f b) := by
  simp only [map, add, map_add]

omit [Sub A] [Sub B] in
include map_add map_mul in
private theorem map_jet_mul (a b : SecondTraceJet A) :
    map f (a.mul b) = (map f a).mul (map f b) := by
  simp only [map, mul, map_add, map_mul]

omit [Sub A] [Sub B] in
include map_add map_mul in
private theorem map_mulMatrix (a b : Matrix A) :
    mapMatrix f (mulMatrix a b) = mulMatrix (mapMatrix f a) (mapMatrix f b) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  simp only [mapMatrix, mulMatrix, Vector.getElem_map, Vector.getElem_ofFn,
    map_jet_add f map_add, map_jet_mul f map_add map_mul]

include map_c map_add map_sub map_mul in
private theorem map_transfer (runs : List (Bool × A)) :
    mapMatrix f (transfer cA runs) = transfer cB (runs.map fun r => (r.1,f r.2)) := by
  induction runs with
  | nil => exact map_ref f cA cB map_c map_mul
  | cons r rs ih =>
    cases r with
    | mk side n =>
      change mapMatrix f (mulMatrix (if side then secondRun cA n else firstRun cA n) (transfer cA rs)) =
        mulMatrix (if side then secondRun cB (f n) else firstRun cB (f n))
          (transfer cB (rs.map fun r => (r.1,f r.2)))
      rw [map_mulMatrix f map_add map_mul,ih]
      cases side <;> simp [map_firstRun f cA cB map_c map_add map_sub map_mul,
        map_secondRun f cA cB map_c map_add map_sub map_mul]

include map_c map_add map_sub map_mul in
/-- Coefficient specialization commutes with the transfer. -/
theorem map_traceSecond (runs : List (Bool × A)) :
    f (traceSecond cA runs) = traceSecond cB (runs.map fun r => (r.1,f r.2)) := by
  have same := map_transfer f cA cB map_c map_add map_sub map_mul runs
  rw [traceSecond,traceSecond,← same,map_add,map_add]
  simp [mapMatrix,map]

end Map
end SecondTraceJet
end Jones.TL₄.FoldKernelTransfer
