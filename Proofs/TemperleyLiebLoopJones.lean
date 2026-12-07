import Proofs.TemperleyLiebLoopTrace
import Proofs.JonesStabilization

/-! The exact Jones state sum evaluated through counted cap words.
The outer-triple formula uses a narrower closure trace for every choice
of the three marked smoothings. -/

namespace Jones.TemperleyLiebLoop

open TemperleyLiebZero (Word widen capRows selectedCaps selectedCaps_count smoothingOfRow
  smoothingRows_of_rows bracketStates_smoothing)

/-- Enumerate just the cap generators and exponent of each bracket state. -/
def capStates : BraidWord n → List (Word n × Int)
  | [] => [([],0)]
  | c::word =>
    (capStates word).flatMap fun (caps,e) =>
      [(caps,e+c.sign.exponent),(c.index::caps,e-c.sign.exponent)]

private theorem capStates_read (word : BraidWord n) :
    capStates word = (bracketStates word).map (fun (rows,e) => (selectedCaps (rows.map smoothingOfRow),e)) := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    simp only [capStates,ih,bracketStates,List.map_flatMap,List.flatMap_map]
    congr 1

/-- The state sum using only reduced cap closure counts. -/
def bracketFromCaps (word : BraidWord n) (d : Int) : Int :=
  ((capStates word).map fun (caps,e) => loopPowerCoefficient (closedCount n caps-1) (d-e)).sum

theorem bracketFromCaps_correct (word : BraidWord n) (d : Int) :
    bracketFromCaps word d = bracketCoefficient word d := by
  simp only [bracketFromCaps,bracketCoefficient,capStates_read,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro state member
  obtain ⟨rows,e⟩ := state
  have asRows := smoothingRows_of_rows rows (bracketStates_smoothing (w := word) (state := (rows,e)) member)
  have count := selectedCaps_count (rows.map smoothingOfRow) []
  simp only [List.nil_append,asRows] at count
  simp only [Function.comp_def,closedCount_correct,count]

/-- Every Jones coefficient can be computed without constructing the
closed smoothing graph of each state. -/
theorem jonesCoefficient_eq_cap_sum (b : Braid) (e : Int) :
    jonesCoefficient b e =
      let w := (b.word.map fun c => c.sign.exponent).sum
      (if w%2 = 0 then 1 else -1) * bracketFromCaps b.word (e+3*w) := by
  dsimp only
  rw [bracketFromCaps_correct]
  rfl

private theorem capStates_append (u v : BraidWord n) :
    capStates (u++v) = (capStates v).flatMap fun after =>
      (capStates u).map fun before => (before.1++after.1,before.2+after.2) := by
  induction u with
  | nil => simp [capStates]
  | cons c u ih =>
    simp only [List.cons_append,capStates,ih,List.flatMap_assoc,List.map_flatMap,List.flatMap_map]
    congr 1
    funext after
    congr 1
    funext before
    obtain ⟨a,e⟩ := before
    obtain ⟨b,f⟩ := after
    simp only [List.map_cons,List.map_nil,List.cons_append,List.cons.injEq,Prod.mk.injEq,true_and,and_true]
    constructor <;> omega

private theorem capStates_widen (word : BraidWord n) :
    capStates (word.map Crossing.widen) = (capStates word).map fun (caps,e) => (widen caps,e) := by
  induction word with
  | nil => rfl
  | cons c word ih =>
    simp only [List.map_cons,capStates,ih,List.flatMap_map,List.map_flatMap,List.map_nil,
      Crossing.widen,TemperleyLiebZero.widen]

/-- The three marked outer crossings alternate with words on the
narrower braid. The crossing signs are unrestricted. -/
def outerTripleBraidWord (a b c : BraidWord n) (s t u : Sign) : BraidWord (n+1) :=
  ⟨Fin.last n,s⟩ :: (a.map Crossing.widen ++ ⟨Fin.last n,t⟩ ::
    (b.map Crossing.widen ++ ⟨Fin.last n,u⟩ :: c.map Crossing.widen))

private def smoothingExponent (s : Sign) (cap : Bool) : Int :=
  if cap then -s.exponent else s.exponent

private theorem capStates_cons (c : Crossing n) (word : BraidWord n) :
    capStates (c::word) = (capStates word).flatMap fun (caps,e) =>
      [false,true].map fun cut =>
        (if cut then c.index::caps else caps,e+smoothingExponent c.sign cut) := by
  simp only [capStates,smoothingExponent,List.map_cons,List.map_nil,Bool.false_eq_true,ite_true,ite_false,
    Int.sub_eq_add_neg]

private def tripleStateValues (a b c : BraidWord n) (s t u : Sign)
    (value : Word n → Word n → Word n → Bool → Bool → Bool → Int → α) : List α :=
  (capStates c).flatMap fun (last,eLast) =>
    [false,true].flatMap fun cutLast =>
      (capStates b).flatMap fun (middle,eMiddle) =>
        [false,true].flatMap fun cutMiddle =>
          (capStates a).flatMap fun (first,eFirst) =>
            [false,true].map fun cutFirst =>
              value first middle last cutFirst cutMiddle cutLast
                (eFirst + (eMiddle + (eLast+smoothingExponent u cutLast) + smoothingExponent t cutMiddle)
                  + smoothingExponent s cutFirst)

private theorem capStates_outerTriple (a b c : BraidWord n) (s t u : Sign) :
    capStates (outerTripleBraidWord a b c s t u) =
      tripleStateValues a b c s t u (fun first middle last x y z e =>
        (outerTripleWord first middle last x y z,e)) := by
  simp only [outerTripleBraidWord,tripleStateValues,capStates_cons,capStates_append,capStates_widen,
    List.map_map,List.flatMap_map,List.flatMap_assoc]
  congr 1
  funext last
  obtain ⟨last,eLast⟩ := last
  congr 1
  funext cutLast
  congr 1
  funext middle
  obtain ⟨middle,eMiddle⟩ := middle
  congr 1
  funext cutMiddle
  congr 1
  funext first
  obtain ⟨first,eFirst⟩ := first
  apply List.map_congr_left
  intro cutFirst _
  cases cutFirst <;> cases cutMiddle <;> cases cutLast <;>
    simp [outerTripleWord,List.append_assoc]

/-- Bracket coefficient for three crossings at an outer generator,
using only the closure trace on the narrower braid and explicit loops. -/
def outerTripleBracket (a b c : BraidWord n) (s t u : Sign) (d : Int) : Int :=
  (tripleStateValues a b c s t u fun x y z p q r e =>
    loopPowerCoefficient (outerTripleCount x y z p q r-1) (d-e)).sum

private theorem tripleStateValues_map (a b c : BraidWord n) (s t u : Sign)
    (value : Word n → Word n → Word n → Bool → Bool → Bool → Int → α) (f : α → β) :
    (tripleStateValues a b c s t u value).map f =
      tripleStateValues a b c s t u (fun x y z p q r e => f (value x y z p q r e)) := by
  simp only [tripleStateValues,List.map_flatMap,List.map_map,Function.comp_def]

theorem outerTripleBracket_correct (a b c : BraidWord n) (s t u : Sign) (d : Int) :
    bracketFromCaps (outerTripleBraidWord a b c s t u) d = outerTripleBracket a b c s t u d := by
  rw [bracketFromCaps,capStates_outerTriple,tripleStateValues_map]
  simp only [outerTripleBracket,outerTripleCount_correct]

/-- Normalize the narrower-trace bracket of an outer-triple word by
the writhe of the full braid. -/
def outerTripleJones (a b c : BraidWord n) (s t u : Sign) (e : Int) : Int :=
  let word := outerTripleBraidWord a b c s t u
  let w : Int := (word.map fun crossing => crossing.sign.exponent).sum
  (if w%2 = 0 then 1 else -1) * outerTripleBracket a b c s t u (e+3*w)

/-- The exact normalized Jones coefficients for the outer-triple word,
including mixed signs as found in cyclic Gauss triangles. -/
theorem jonesCoefficient_outerTriple (a b c : BraidWord n) (s t u : Sign) :
    jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩ = outerTripleJones a b c s t u := by
  funext e
  rw [jonesCoefficient_eq_cap_sum]
  dsimp only [outerTripleJones]
  rw [outerTripleBracket_correct]

/-- The unit-Jones condition is exactly a single writhe monomial in
the narrower-trace bracket. -/
theorem outerTripleJones_eq_one_iff (a b c : BraidWord n) (s t u : Sign) :
    let w := ((outerTripleBraidWord a b c s t u).map fun crossing => crossing.sign.exponent).sum
    outerTripleJones a b c s t u = oneCoefficient ↔
      ∀ d, outerTripleBracket a b c s t u d =
        (if w%2 = 0 then 1 else -1) * oneCoefficient (d-3*w) := by
  dsimp only
  let w : Int := ((outerTripleBraidWord a b c s t u).map fun crossing => crossing.sign.exponent).sum
  constructor
  · intro unit d
    have atD := congrFun unit (d-3*w)
    change (if w%2 = 0 then 1 else -1) * outerTripleBracket a b c s t u (d-3*w+3*w) =
      oneCoefficient (d-3*w) at atD
    rw [show d-3*w+3*w = d by omega] at atD
    change outerTripleBracket a b c s t u d = (if w%2 = 0 then 1 else -1) * oneCoefficient (d-3*w)
    by_cases even : w%2 = 0 <;> simp [even] at atD ⊢ <;> omega
  · intro bracket
    funext e
    have atE := bracket (e+3*w)
    rw [show e+3*w-3*w = e by omega] at atE
    change (if w%2 = 0 then 1 else -1) * outerTripleBracket a b c s t u (e+3*w) = oneCoefficient e
    change outerTripleBracket a b c s t u (e+3*w) =
      (if w%2 = 0 then 1 else -1) * oneCoefficient e at atE
    rw [atE]
    by_cases even : w%2 = 0 <;> simp [even]

end Jones.TemperleyLiebLoop
