import Proofs.FourStrandSecondTraceTransfer

/-! Third-order transfer for signed squared runs over integer coefficients. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- The value and first three derivatives, with the second multiplied by
three and the third multiplied by four. -/
structure ThirdTraceJet (K : Type) where
  value : K
  first : K
  second : K
  third : K

namespace ThirdTraceJet

/-- Add jets componentwise. -/
def add [Add K] (a b : ThirdTraceJet K) : ThirdTraceJet K :=
  ⟨a.value+b.value,a.first+b.first,a.second+b.second,a.third+b.third⟩

/-- Product rule for the scaled derivatives. -/
def mul [Add K] [Mul K] (c : Int → K) (a b : ThirdTraceJet K) : ThirdTraceJet K :=
  ⟨a.value*b.value,a.first*b.value+a.value*b.first,
   a.second*b.value+c 6*(a.first*b.first)+a.value*b.second,
   a.third*b.value+c 4*(a.second*b.first+a.first*b.second)+a.value*b.third⟩

/-- A stored Burau matrix with third-order jet entries. -/
abbrev Matrix (K : Type) := Vector (Vector (ThirdTraceJet K) 3) 3

private def attachThird (m : SecondTraceJet.Matrix K) (p : Vector (Vector K 3) 3) : Matrix K :=
  Vector.ofFn fun i : Fin 3 => Vector.ofFn fun j : Fin 3 =>
    let t := m[i.val][j.val]
    ⟨t.value,t.first,t.secondScaled,p[i.val][j.val]⟩

@[simp] private theorem attachThird_getElem (m : SecondTraceJet.Matrix K)
    (p : Vector (Vector K 3) 3) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    (attachThird m p)[i][j] = ⟨m[i][j].value,m[i][j].first,m[i][j].secondScaled,p[i][j]⟩ := by
  simp [attachThird]

/-- The scaled third derivative entries of a first-generator transfer matrix. -/
def firstRunThird [Add K] [Sub K] [Mul K] (c : Int → K) (n : K) : Vector (Vector K 3) 3 :=
  #v[#v[c 4*(c 2*n)*(c 2*n+c 1)*(c 2*n+c 2),
      c (-2)*n*(c 2*n+c 1)*(c 2*n+c 2)*(c 2*n+c 3),c 0],
    #v[c 0,c 0,c 0],
    #v[c 0,c 2*n*(c 2*n-c 1)*(c 2*n-c 2)*(c 2*n+c 1),
      c (-4)*(c 2*n)*(c 2*n-c 1)*(c 2*n-c 2)]]

private def secondThird [Add K] [Sub K] [Mul K] (c : Int → K) (n : K) : Vector (Vector K 3) 3 :=
  #v[#v[c 4*n*(c 1+n-c 4*n*n-c 4*n*n*n),
      c (-4)*n*(c 25+c 35*n+c 20*n*n+c 4*n*n*n),
      c 4*n*(c 25+c 35*n+c 20*n*n+c 4*n*n*n)],
    #v[c 8*n*(c 1-n-c 4*n*n+c 4*n*n*n),
      c 8*n*n*(c 11+c 4*n*n),
      c (-8)*n*(c 2+c 5*n+c 4*n*n+c 4*n*n*n)],
    #v[c 4*n*(c 1-n-c 4*n*n+c 4*n*n*n),
      c (-4)*n*(c 3-c 11*n+c 12*n*n-c 4*n*n*n),
      c (-4)*n*(c 1-n-c 4*n*n+c 4*n*n*n)]]

/-- Transfer for a signed power of the first squared generator. -/
def firstRun [Add K] [Sub K] [Mul K] (c : Int → K) (n : K) : Matrix K :=
  attachThird (SecondTraceJet.firstRun c n) (firstRunThird c n)

/-- Transfer for a signed power of the second squared generator. -/
def secondRun [Add K] [Sub K] [Mul K] (c : Int → K) (n : K) : Matrix K :=
  attachThird (SecondTraceJet.secondRun c n) (secondThird c n)

/-- Transfer for the positive reference word. -/
def reference [Mul K] (c : Int → K) : Matrix K :=
  let row : Vector K 3 := #v[c 0,c 0,c 0]
  attachThird (SecondTraceJet.reference c) #v[row,row,row]

/-- Multiply two stored Burau matrices. -/
def mulMatrix [Add K] [Mul K] (c : Int → K) (a b : Matrix K) : Matrix K :=
  Vector.ofFn fun i : Fin 3 => Vector.ofFn fun j : Fin 3 =>
    ((mul c a[i.val][0] b[0][j.val]).add (mul c a[i.val][1] b[1][j.val])).add
      (mul c a[i.val][2] b[2][j.val])

/-- Transfer for the signed squared runs preceding the reference word. -/
def transfer [Add K] [Sub K] [Mul K] (c : Int → K) (runs : List (Bool × K)) : Matrix K :=
  runs.foldr (fun (side,n) tail => mulMatrix c (if side then secondRun c n else firstRun c n) tail) (reference c)

/-- Thirty-six times the third derivative of the standard Burau trace. -/
def traceThird [Add K] [Sub K] [Mul K] (c : Int → K) (runs : List (Bool × K)) : K :=
  let m := transfer c runs
  c 9*(m[0][0].third+m[1][1].third+m[2][2].third)

private def map (f : A → B) (a : ThirdTraceJet A) : ThirdTraceJet B :=
  ⟨f a.value,f a.first,f a.second,f a.third⟩

private def mapMatrix (f : A → B) (m : Matrix A) : Matrix B := m.map fun row => row.map (map f)

private theorem map_attachThird (f : A → B) (m : SecondTraceJet.Matrix A) (p : Vector (Vector A 3) 3) :
    mapMatrix f (attachThird m p) = attachThird (SecondTraceJet.mapMatrix f m)
      (p.map fun row => row.map f) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  simp only [mapMatrix,Vector.getElem_map,attachThird_getElem,SecondTraceJet.mapMatrix_getElem,map]

private theorem map_triple (f : A → B) (a b c : A) :
    (#v[a,b,c]).map f = #v[f a,f b,f c] := by
  apply Vector.ext; intro i hi
  have ri : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases ri with rfl | rfl | rfl <;> simp only [Vector.getElem_map,Vector.getElem_mk,
    List.getElem_toArray,List.getElem_cons_zero,List.getElem_cons_succ]

section Map
variable [Add A] [Sub A] [Mul A] [Add B] [Sub B] [Mul B]
variable (f : A → B) (cA : Int → A) (cB : Int → B)
variable (map_c : ∀ n, f (cA n) = cB n)
variable (map_add : ∀ a b, f (a+b) = f a+f b)
variable (map_sub : ∀ a b, f (a-b) = f a-f b)
variable (map_mul : ∀ a b, f (a*b) = f a*f b)

include map_c map_add map_sub map_mul in
private theorem map_firstRun (n : A) : mapMatrix f (firstRun cA n) = firstRun cB (f n) := by
  unfold firstRun
  rw [map_attachThird,SecondTraceJet.map_firstRun f cA cB map_c map_add map_sub map_mul]
  congr 1
  simp only [firstRunThird,map_triple,map_c,map_add,map_sub,map_mul]

include map_c map_add map_sub map_mul in
private theorem map_secondRun (n : A) : mapMatrix f (secondRun cA n) = secondRun cB (f n) := by
  unfold secondRun
  rw [map_attachThird,SecondTraceJet.map_secondRun f cA cB map_c map_add map_sub map_mul]
  congr 1
  simp only [secondThird,map_triple,map_c,map_add,map_sub,map_mul]

omit [Add A] [Sub A] [Add B] [Sub B] in
include map_c map_mul in
private theorem map_ref : mapMatrix f (reference cA) = reference cB := by
  simp only [reference,map_attachThird,SecondTraceJet.map_ref f cA cB map_c map_mul,map_triple,map_c]

omit [Sub A] [Mul A] [Sub B] [Mul B] in
include map_add in
private theorem map_add_jet (a b : ThirdTraceJet A) :
    map f (a.add b) = (map f a).add (map f b) := by
  simp only [map,add,map_add]

omit [Sub A] [Sub B] in
include map_c map_add map_mul in
private theorem map_mul_jet (a b : ThirdTraceJet A) :
    map f (mul cA a b) = mul cB (map f a) (map f b) := by
  simp only [map,mul,map_c,map_add,map_mul]

omit [Sub A] [Sub B] in
include map_c map_add map_mul in
private theorem map_mulMatrix (a b : Matrix A) :
    mapMatrix f (mulMatrix cA a b) = mulMatrix cB (mapMatrix f a) (mapMatrix f b) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  simp only [mapMatrix,mulMatrix,Vector.getElem_map,Vector.getElem_ofFn,
    map_add_jet f map_add,map_mul_jet f cA cB map_c map_add map_mul]

include map_c map_add map_sub map_mul in
private theorem map_transfer (runs : List (Bool × A)) :
    mapMatrix f (transfer cA runs) = transfer cB (runs.map fun r => (r.1,f r.2)) := by
  induction runs with
  | nil => exact map_ref f cA cB map_c map_mul
  | cons r rs ih =>
    cases r with
    | mk side n =>
      change mapMatrix f (mulMatrix cA (if side then secondRun cA n else firstRun cA n) (transfer cA rs)) =
        mulMatrix cB (if side then secondRun cB (f n) else firstRun cB (f n))
          (transfer cB (rs.map fun r => (r.1,f r.2)))
      rw [map_mulMatrix f cA cB map_c map_add map_mul,ih]
      cases side <;> simp [map_firstRun f cA cB map_c map_add map_sub map_mul,
        map_secondRun f cA cB map_c map_add map_sub map_mul]

include map_c map_add map_sub map_mul in
/-- Coefficient specialization commutes with the third-order transfer. -/
theorem map_traceThird (runs : List (Bool × A)) :
    f (traceThird cA runs) = traceThird cB (runs.map fun r => (r.1,f r.2)) := by
  have same := map_transfer f cA cB map_c map_add map_sub map_mul runs
  rw [traceThird,traceThird,← same,map_mul,map_c,map_add,map_add]
  simp [mapMatrix,map]

end Map

end ThirdTraceJet
end Jones.TL₄.FoldKernelTransfer
