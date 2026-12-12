import Proofs.FourStrandUnitConstraints
import Proofs.SparseLaurentRingEvaluation

/-!
The four-strand trace on g c h c⁻¹ factors through just two scalars
for each three-braid. The calculation works over any commutative ring,
including at the singular specialization t = -1 and its infinitesimal
neighborhoods. See notes/four-strand-exchange.md.
-/

namespace Jones.TL₄.Exchange

open Lean.Grind SparseLaurent
attribute [local instance] Lean.Grind.Ring.intCast

def word (g h : BraidWord 2) : BraidWord 3 :=
  g.map Crossing.widen ++ ⟨2,.positive⟩ :: (h.map Crossing.widen ++ [⟨2,.negative⟩])

/-- The standard representation restricted to the first two generators.
The third row is always (0,0,1). -/
structure Block (K : Type) where
  a : K
  b : K
  c : K
  d : K
  x : K
  y : K

variable {K : Type} [CommRing K]

def step (t ti : K) (l : Crossing 2) (m : Block K) : Block K :=
  if l.index.val = 0 then
    match l.sign with
    | .positive => ⟨-t*m.a+m.c, -t*m.b+m.d, m.c, m.d, -t*m.x+m.y, m.y⟩
    | .negative => ⟨-ti*m.a+ti*m.c, -ti*m.b+ti*m.d, m.c, m.d, -ti*m.x+ti*m.y, m.y⟩
  else
    match l.sign with
    | .positive => ⟨m.a, m.b, t*m.a-t*m.c, t*m.b-t*m.d, m.x, t*m.x-t*m.y+1⟩
    | .negative => ⟨m.a, m.b, m.a-ti*m.c, m.b-ti*m.d, m.x, m.x-ti*m.y+ti⟩

def block (t ti : K) : BraidWord 2 → Block K
  | [] => ⟨1,0,0,1,0,0⟩
  | l :: w => step t ti l (block t ti w)

def Block.trace (m : Block K) : K := m.a+m.d
def Block.first (m : Block K) (t : K) : K := (1+t)*m.a-m.c

private def act (m : Block K) (v : Column3 K) (i : Fin 3) : K :=
  if i.val = 0 then m.a*v 0+m.b*v 1+m.x*v 2 else
  if i.val = 1 then m.c*v 0+m.d*v 1+m.y*v 2 else v 2

private def foldAct (m : Block K) (v : Column2 K) : Column2 K
  | .parallel => m.a*v .parallel + m.b*v .nested
  | .nested => m.c*v .parallel + m.d*v .nested

private theorem indices (i : Fin 2) : i = 0 ∨ i = 1 := by omega

private theorem left_standard (t ti : K) (g : BraidWord 2) (w : BraidWord 3) (v : Column3 K) :
    burauWord t ti (g.map Crossing.widen ++ w) v =
    act (block t ti g) (burauWord t ti w v) := by
  induction g with
  | nil =>
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> simp [block, act] <;> grind
  | cons l g ih =>
    rw [List.map_cons, List.cons_append, burauWord, ih, block]
    obtain ⟨i,s⟩ := l
    funext j
    rcases indices i with rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      cases s <;> simp [step, act, Crossing.widen, burauGenerator] <;> grind

private theorem left_folded (t ti : K) (g : BraidWord 2) (w : BraidWord 3) (v : Column2 K) :
    foldedBurauWord t ti (g.map Crossing.widen ++ w) v =
    foldAct (block t ti g) (foldedBurauWord t ti w v) := by
  induction g with
  | nil =>
    funext j
    cases j <;> simp [block, foldAct] <;> grind
  | cons l g ih =>
    rw [List.map_cons, List.cons_append, foldedBurauWord, ih, block]
    obtain ⟨i,s⟩ := l
    funext j
    rcases indices i with rfl | rfl <;> cases j <;> cases s <;>
      simp [step, foldAct, Crossing.widen, foldCrossing, burauGenerator2] <;> grind

private theorem fixed (t ti : K) (inv : t*ti = 1) (g : BraidWord 2) :
    let m := block t ti g
    m.a+(1+t)*m.b+(1+t+t*t)*m.x = 1 ∧
    m.c+(1+t)*m.d+(1+t+t*t)*m.y = 1+t := by
  induction g with
  | nil => simp only [block]; grind
  | cons l g ih =>
    obtain ⟨i,s⟩ := l
    dsimp only at ih
    rcases indices i with rfl | rfl <;> cases s <;> simp [block, step] <;> grind

private def standard (t : K) (m n : Block K) : K :=
  m.a*n.a + m.b*n.c + m.x*t*n.c +
  m.c*(n.b+n.x) + m.d*(n.d+n.y) + m.y*t*(n.d+n.y-1) + 1-n.y

private def folded (t ti : K) (m n : Block K) : K :=
  m.a*(n.a-ti*n.c) - m.b*ti*n.c +
  m.c*(-n.a-t*n.b+ti*n.c+n.d) + m.d*(n.d+ti*n.c)

private theorem standard_eq (t ti : K) (inv : t*ti = 1) (g h : BraidWord 2) :
    standardBurauTrace t ti (word g h) = standard t (block t ti g) (block t ti h) := by
  unfold standardBurauTrace word
  rw [left_standard, left_standard, left_standard]
  simp only [burauWord]
  rw [left_standard, left_standard, left_standard]
  simp only [burauWord]
  simp [standard, act, burauGenerator, supported]
  grind

private theorem folded_eq (t ti : K) (inv : t*ti = 1) (g h : BraidWord 2) :
    foldedBurauTrace t ti (word g h) = folded t ti (block t ti g) (block t ti h) := by
  unfold foldedBurauTrace word
  rw [left_folded, left_folded]
  simp only [foldedBurauWord]
  rw [left_folded, left_folded]
  simp only [foldedBurauWord]
  simp [folded, foldAct, burauGenerator2, foldCrossing, supported]
  grind

/-- A division-free version of the partial closure pairing. -/
def pairing (t ti : K) (m n : Block K) : K :=
  let s := t+ti
  (s+2)*m.first t*n.first t -
    (1+t)*((s+m.trace)*n.first t + m.first t*(s+n.trace)) +
    (1+t)*(1+t)*(s+m.trace)*(s+n.trace)

private theorem isolate (a b c d : K) (h : a+b+c = d) : a = d-b-c := by grind

private theorem pair_algebra (t ti : K) (inv : t*ti = 1) (m n : Block K)
    (ma : m.a+(1+t)*m.b+(1+t+t*t)*m.x = 1)
    (mc : m.c+(1+t)*m.d+(1+t+t*t)*m.y = 1+t)
    (na : n.a+(1+t)*n.b+(1+t+t*t)*n.x = 1)
    (nc : n.c+(1+t)*n.d+(1+t+t*t)*n.y = 1+t) :
    let s := t+ti
    pairing t ti m n = (1+t+t*t)*(s*s+s-1+(s+1)*standard t m n+folded t ti m n) := by
  dsimp only [pairing, Block.first, Block.trace, standard, folded]
  have ea := isolate _ _ _ _ ma
  have ec := isolate _ _ _ _ mc
  have fa := isolate _ _ _ _ na
  have fc := isolate _ _ _ _ nc
  rw [ea, ec, fa, fc]
  clear ma mc na nc ea ec fa fc
  grind only

theorem pairing_eq_trace (t ti : K) (inv : t*ti = 1) (g h : BraidWord 2) :
    let s := t+ti
    pairing t ti (block t ti g) (block t ti h) = (1+t+t*t)*
      (s*s+s-1+(s+1)*standardBurauTrace t ti (word g h)+foldedBurauTrace t ti (word g h)) := by
  rw [standard_eq t ti inv, folded_eq t ti inv]
  exact pair_algebra t ti inv _ _ (fixed t ti inv g).1 (fixed t ti inv g).2
    (fixed t ti inv h).1 (fixed t ti inv h).2

section Specialization

variable (f : Int → K) (zero : f 0 = 1) (add : ∀ i j, f (i+j) = f i * f j)
include zero add

private theorem unit_trace (v : BraidWord 3) (knot : IsKnot ⟨3,v⟩)
    (unit : jonesCoefficient ⟨3,v⟩ = oneCoefficient) :
    let k := (writhe v+1)/2
    let s := f 1+f (-1)
    s*s+s-1+(s+1)*standardBurauTrace (f 1) (f (-1)) v + foldedBurauTrace (f 1) (f (-1)) v =
      (1+f 1)*f (-k) := by
  let k := (writhe v+1)/2
  have inv : f 1*f (-1) = 1 := by rw [← add]; exact zero
  have lo : f (-2) = f (-1)*f (-1) := by rw [← add, show (-1 : Int) + -1 = -2 by decide]
  have hi : f 2 = f 1*f 1 := add 1 1
  have last : f (1-k) = f 1*f (-k) := add 1 (-k)
  have one : weightedEval f [(0,1)] = 1 := by
    simp [zero, Ring.intCast_one, Semiring.one_mul, Semiring.add_zero]
  obtain ⟨a,b⟩ := evaluate_tracePolynomials_by (weightedEval f) f (weightedEval_nil f)
    (weightedEval_addShift f add) one zero v
  have eq := weightedEval_congr f (congrFun (unitJones_loopWeightedTracePolynomial v knot unit))
  change weightedEval f (loopWeightedTracePolynomial v) = weightedEval f [(-k,1),(1-k,1)] at eq
  simp only [loopWeightedTracePolynomial, weightedEval_addShift f add, a, b,
    weightedEval_cons, weightedEval_nil, Ring.intCast_one, zero, last, lo, hi] at eq
  dsimp only
  unfold k at eq
  grind only

/-- The exchange equation over any specialization of the Laurent variable. -/
theorem unitJones_pairing (g h : BraidWord 2) (knot : IsKnot ⟨3,word g h⟩)
    (unit : jonesCoefficient ⟨3,word g h⟩ = oneCoefficient) :
    let t := f 1
    let ti := f (-1)
    let k := (writhe (word g h)+1)/2
    pairing t ti (block t ti g) (block t ti h) = (1+t+t*t)*((1+t)*f (-k)) := by
  have inv : f 1*f (-1) = 1 := by rw [← add]; exact zero
  dsimp only
  rw [pairing_eq_trace _ _ inv, unit_trace f zero add _ knot unit]

end Specialization

end Jones.TL₄.Exchange
