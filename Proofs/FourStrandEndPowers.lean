import Proofs.FourStrandMiddlePowers

/-!
Arbitrary three-braid pieces separated by two powers of the last generator.
Interpolation in the two signed geometric sums works over a commutative
ring, even at t = -1. See notes/four-strand-twist-splits.md.
-/

namespace Jones.TL₄.EndPowers

open Lean.Grind MatrixTraceDerivatives Exchange
open MiddlePowers (run coeff row3 row2)
local notation "expRun" => MiddlePowers.exponent

def word (g h : BraidWord 2) (m n : List Sign) : BraidWord 3 :=
  g.map Crossing.widen ++ (run 2 m ++ (h.map Crossing.widen ++ (run 2 n ++ [])))

theorem writhe_word (g h : BraidWord 2) (m n : List Sign) :
    writhe (word g h m n) = exponent g + exponent h + (expRun m + expRun n) := by
  simp [writhe, word, run, exponent, MiddlePowers.exponent, List.map_map, Function.comp_def, Crossing.widen]
  grind

section Formula

variable {K : Type} [CommRing K]

private theorem append_block (t ti : K) (g h : BraidWord 2) :
    let a := block t ti g
    let b := block t ti h
    let c := block t ti (g ++ h)
    c.a = a.a*b.a+a.b*b.c ∧ c.b = a.a*b.b+a.b*b.d ∧
    c.c = a.c*b.a+a.d*b.c ∧ c.d = a.c*b.b+a.d*b.d := by
  induction g with
  | nil => simp only [List.nil_append, block]; grind only
  | cons l g ih =>
    obtain ⟨i,s⟩ := l
    dsimp only at ih
    by_cases idx : i.val = 0 <;> cases s <;>
      simp only [List.cons_append, block, step, idx, ite_true, ite_false] <;> grind only

private def product (a b : Block K) : K :=
  a.a*b.a+a.b*b.c+(a.c*b.b+a.d*b.d)

private theorem trace_append (t ti : K) (g h : BraidWord 2) :
    (block t ti (g ++ h)).trace = product (block t ti g) (block t ti h) := by
  obtain ⟨a,_,_,d⟩ := append_block t ti g h
  unfold Block.trace product
  rw [a,d]

private def standard (t : K) (a b : Block K) (m n : K) : K :=
  let f := fun v => act a (row3 t m 2 (act b (row3 t n 2 v)))
  f (supported 0 1) 0 + f (supported 1 1) 1 + f (supported 2 1) 2

private def folded (t : K) (a b : Block K) (m n : K) : K :=
  let f := fun v => foldAct a (row2 t m 2 (foldAct b (row2 t n 2 v)))
  f (supported .parallel 1) .parallel + f (supported .nested 1) .nested

def interpolate (t ti m n u p : K) : K :=
  (1+t+t*t)*(t+ti+2-(1+t)*(m+n))*u + t*m*n*p

private theorem isolate (a b c d : K) (h : a+b+c = d) : a = d-b-c := by grind

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem algebra (t ti : K) (inv : t*ti = 1) (a b : Block K) (m n : K)
    (ma : a.a+(1+t)*a.b+(1+t+t*t)*a.x = 1)
    (mc : a.c+(1+t)*a.d+(1+t+t*t)*a.y = 1+t)
    (na : b.a+(1+t)*b.b+(1+t+t*t)*b.x = 1)
    (nc : b.c+(1+t)*b.d+(1+t+t*t)*b.y = 1+t) :
    let s := t+ti
    (1+t+t*t)*(s*s+s-1+(s+1)*standard t a b m n+folded t a b m n) =
      interpolate t ti m n (s+product a b) (pairing t ti a b) := by
  simp [standard, folded, act, foldAct, row3, row2, supported, interpolate,
    product, pairing, Block.first, Block.trace]
  have ea := isolate _ _ _ _ ma
  have ec := isolate _ _ _ _ mc
  have fa := isolate _ _ _ _ na
  have fc := isolate _ _ _ _ nc
  rw [ea,ec,fa,fc]
  clear ma mc na nc ea ec fa fc
  grind only

/-- The two-power interpolation, multiplied by 1+t+t². -/
theorem trace_factor (t ti : K) (inv : t*ti = 1) (g h : BraidWord 2) (m n : List Sign) :
    let s := t+ti
    let v := word g h m n
    (1+t+t*t)*(s*s+s-1+(s+1)*standardBurauTrace t ti v+foldedBurauTrace t ti v) =
      interpolate t ti (coeff t ti m) (coeff t ti n)
        (s+(block t ti (g ++ h)).trace) (pairing t ti (block t ti g) (block t ti h)) := by
  simp only [word, standardBurauTrace, foldedBurauTrace, left_standard, left_folded,
    MiddlePowers.standard_run t ti inv, MiddlePowers.folded_run t ti inv, burauWord,
    foldedBurauWord, trace_append]
  exact algebra t ti inv _ _ _ _ (fixed t ti inv g).1 (fixed t ti inv g).2
    (fixed t ti inv h).1 (fixed t ti inv h).2

end Formula

private theorem det_one (g : BraidWord 2) :
    let m := block (-1 : Int) (-1) g
    m.a*m.d-m.b*m.c = 1 := by
  induction g with
  | nil => decide +kernel
  | cons l g ih =>
    obtain ⟨i,s⟩ := l
    dsimp only at ih
    by_cases idx : i.val = 0 <;> cases s <;>
      simp only [block, step, idx, ite_true, ite_false] <;> grind only

def diagonalDiff (g : BraidWord 2) : Int :=
  let m := block (-1 : Int) (-1) g
  m.a-m.d

/-- The square omitted by the arithmetic mean inequality in the sign test.
This division-free identity includes pieces with zero lower left entry. -/
theorem trace_square (g h : BraidWord 2) :
    let x := signedEntry h * diagonalDiff g - signedEntry g * diagonalDiff h
    let a := pairA g h
    x^2 = a*(a+4*(signedEntry g+signedEntry h)) -
      4*(signedEntry g*signedEntry h)*(integralTrace (g ++ h)-2) := by
  have f := det_one g
  have j := det_one h
  dsimp only at f j
  dsimp only [pairA, signedEntry, diagonalDiff, integralTrace]
  rw [trace_append]
  unfold Block.trace product
  grind only

end Jones.TL₄.EndPowers
