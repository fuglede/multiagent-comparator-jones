import Proofs.FourStrandExchangeObstruction

/-!
Two middle runs of a four-braid. The six powers may each be an arbitrary
list of signs on one generator. Work without division, so that the trace
factorization can be used in the second jet ring at t = -1.
-/

namespace Jones.TL₄.MiddlePowers

open Lean.Grind MatrixTraceDerivatives

def run (i : Fin 3) (l : List Sign) : BraidWord 3 := l.map fun s => ⟨i,s⟩

def exponent (l : List Sign) : Int := (l.map Sign.exponent).sum

def word (p u m r v n : List Sign) : BraidWord 3 :=
  run 0 p ++ (run 2 u ++ (run 1 m ++ (run 0 r ++ (run 2 v ++ (run 1 n ++ [])))))

private theorem writhe_word (p u m r v n : List Sign) :
    writhe (word p u m r v n) =
    exponent p + exponent u + exponent m + exponent r + exponent v + exponent n := by
  simp [writhe, word, run, exponent, List.map_map, Function.comp_def]
  grind

section Formula

variable {K : Type} [CommRing K]

/-- At y = -t this is the signed geometric sum [exponent l] in y. -/
def coeff (t ti : K) : List Sign → K
  | [] => 0
  | .positive :: l => 1-t*coeff t ti l
  | .negative :: l => ti-ti*coeff t ti l

def row3 (t x : K) (i : Fin 3) (v : Column3 K) : Column3 K := fun j =>
  if j = i then
    let a := if j.val = 0 then 0 else if j.val = 1 then v 0 else v 1
    let b := if j.val = 2 then 0 else if j.val = 1 then v 2 else v 1
    v j+x*(t*a-(1+t)*v j+b)
  else v j

def row2 (t x : K) (i : Fin 3) (v : Column2 K) : Column2 K :=
  if i.val = 1 then
    fun j => match j with
      | .parallel => v .parallel
      | .nested => v .nested+x*(t*v .parallel-(1+t)*v .nested)
  else
    fun j => match j with
      | .parallel => v .parallel+x*(v .nested-(1+t)*v .parallel)
      | .nested => v .nested

theorem standard_run (t ti : K) (inv : t*ti = 1) (i : Fin 3)
    (l : List Sign) (w : BraidWord 3) (v : Column3 K) :
    burauWord t ti (run i l ++ w) v = row3 t (coeff t ti l) i (burauWord t ti w v) := by
  induction l with
  | nil =>
    funext j
    simp [run, row3, coeff]
    grind
  | cons s l ih =>
    rw [show run i (s::l) = ⟨i,s⟩ :: run i l from rfl, List.cons_append, burauWord, ih]
    funext j
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
      cases s <;> simp [burauGenerator, row3, coeff] <;> grind only

theorem folded_run (t ti : K) (inv : t*ti = 1) (i : Fin 3)
    (l : List Sign) (w : BraidWord 3) (v : Column2 K) :
    foldedBurauWord t ti (run i l ++ w) v =
    row2 t (coeff t ti l) i (foldedBurauWord t ti w v) := by
  induction l with
  | nil =>
    funext j
    by_cases h : i.val = 1 <;> cases j <;> simp [run, row2, coeff, h] <;> grind
  | cons s l ih =>
    rw [show run i (s::l) = ⟨i,s⟩ :: run i l from rfl, List.cons_append, foldedBurauWord, ih]
    funext j
    rcases fin_three i with rfl | rfl | rfl <;> cases j <;> cases s <;>
      simp [burauGenerator2, foldCrossing, row2, coeff] <;> grind only

/-- After removing the factor -(1+t) from the loop-weighted trace. -/
def factor (t ti p u m r v n : K) : K :=
  let d := -(1+t)
  let L := t+ti+2
  let P := p+r+d*p*r
  let Q := u+v+d*u*v
  let G := t*P*Q+d*(P+Q)+L
  let e1 := p+r+u+v
  let e2 := p*r+u*v+(p+r)*(u+v)
  let e3 := p*r*(u+v)+u*v*(p+r)
  let e4 := p*r*u*v
  (d*ti+m+n)*G+m*n*(t*t*(e3+d*e4)+d*(t*e2+L)+d*d*e1)

private def standard (t p u m r v n : K) : K :=
  let f := fun a => row3 t p 0 (row3 t u 2 (row3 t m 1 (row3 t r 0
              (row3 t v 2 (row3 t n 1 a)))))
  f (supported 0 1) 0 + f (supported 1 1) 1 + f (supported 2 1) 2

private def folded (t p u m r v n : K) : K :=
  let f := fun a => row2 t p 0 (row2 t u 2 (row2 t m 1 (row2 t r 0
              (row2 t v 2 (row2 t n 1 a)))))
  f (supported .parallel 1) .parallel + f (supported .nested 1) .nested

set_option maxHeartbeats 1500000 in
private theorem algebra (t ti p u m r v n : K) (inv : t*ti = 1) :
    let s := t+ti
    s*s+s-1+(s+1)*standard t p u m r v n+folded t p u m r v n =
      -(1+t)*factor t ti p u m r v n := by
  simp [standard, folded, row3, row2, supported, factor]
  grind only

theorem trace_factor (t ti : K) (inv : t*ti = 1) (p u m r v n : List Sign) :
    let s := t+ti
    let f := coeff t ti
    let w := word p u m r v n
    s*s+s-1+(s+1)*standardBurauTrace t ti w + foldedBurauTrace t ti w =
      -(1+t)*factor t ti (f p) (f u) (f m) (f r) (f v) (f n) := by
  simp only [word, standardBurauTrace, foldedBurauTrace, standard_run t ti inv,
    folded_run t ti inv, burauWord, foldedBurauWord]
  exact algebra _ _ _ _ _ _ _ _ inv

end Formula

section Integral

private abbrev t : SecondJet := ⟨⟨-1,-1⟩,⟨-1,-1⟩⟩
private abbrev ti : SecondJet := ⟨⟨-1,1⟩,⟨1,-1⟩⟩

private def val (a : SecondJet) : Int := a.value.value

/-- Twice either logarithmic derivative, to avoid halves in [n]'. -/
private def deriv (i : Bool) (a : SecondJet) : Int :=
  2 * (if i then a.slope.value else a.value.slope)

private theorem val_add (a b : SecondJet) : val (a+b) = val a+val b := rfl
private theorem val_sub (a b : SecondJet) : val (a-b) = val a-val b := rfl
private theorem val_neg (a : SecondJet) : val (-a) = -val a := rfl
private theorem val_mul (a b : SecondJet) : val (a*b) = val a*val b := rfl
private theorem val_t : val t = -1 := rfl
private theorem val_ti : val ti = -1 := rfl
private theorem val_one : val 1 = 1 := rfl
private theorem val_two : val 2 = 2 := rfl

private theorem deriv_add (i : Bool) (a b : SecondJet) :
    deriv i (a+b) = deriv i a+deriv i b := by
  cases i <;> simp [deriv, jetSlope_add, jetValue_add] <;> grind

private theorem deriv_sub (i : Bool) (a b : SecondJet) :
    deriv i (a-b) = deriv i a-deriv i b := by
  cases i
  · change 2*(a.value.slope-b.value.slope) = 2*a.value.slope-2*b.value.slope
    grind
  · change 2*(a.slope.value-b.slope.value) = 2*a.slope.value-2*b.slope.value
    grind

private theorem deriv_neg (i : Bool) (a : SecondJet) : deriv i (-a) = -deriv i a := by
  cases i
  · change 2*(-a.value.slope) = -(2*a.value.slope)
    grind
  · change 2*(-a.slope.value) = -(2*a.slope.value)
    grind

private theorem deriv_mul (i : Bool) (a b : SecondJet) :
    deriv i (a*b) = val a*deriv i b+deriv i a*val b := by
  cases i
  · change 2*(a.value.value*b.value.slope+a.value.slope*b.value.value) =
      a.value.value*(2*b.value.slope)+2*a.value.slope*b.value.value
    grind
  · change 2*(a.value.value*b.slope.value+a.slope.value*b.value.value) =
      a.value.value*(2*b.slope.value)+2*a.slope.value*b.value.value
    grind

private theorem deriv_t (i : Bool) : deriv i t = -2 := by cases i <;> rfl
private theorem deriv_ti (i : Bool) : deriv i ti = 2 := by cases i <;> rfl
private theorem deriv_one (i : Bool) : deriv i 1 = 0 := by cases i <;> rfl
private theorem deriv_two (i : Bool) : deriv i 2 = 0 := by cases i <;> rfl

private theorem eval_coeff (i : Bool) (l : List Sign) :
    val (coeff t ti l) = exponent l ∧
    deriv i (coeff t ti l) = exponent l*(exponent l-1) := by
  induction l with
  | nil => cases i <;> exact ⟨rfl,rfl⟩
  | cons s l ih =>
    rw [show exponent (s::l) = s.exponent+exponent l from rfl]
    cases s <;>
      simp only [coeff, Sign.exponent, deriv_sub, deriv_mul, deriv_one, deriv_t, deriv_ti,
        val_sub, val_mul, val_t, val_ti, val_one, ih.1, ih.2] <;> grind only

theorem coeff_moments (l : List Sign) :
    Exchange.moments (coeff (Exchange.weight 1) (Exchange.weight (-1)) l)
      (exponent l) (exponent l*(exponent l-1)) := by
  rw [show Exchange.weight 1 = t by decide +kernel,
    show Exchange.weight (-1) = ti by decide +kernel]
  exact ⟨(eval_coeff false l).1, (eval_coeff false l).2, (eval_coeff true l).2⟩

def det (p u m r v n : Int) : Int :=
  m*n*(p*r*(u+v)+u*v*(p+r))-(m+n)*(p+r)*(u+v)

def excess (p u m r v n : Int) : Int :=
  (m+n)*(p+r+u+v)+(p+r)*(u+v)+m*n-m*n*(1+p*r)*(1+u*v)

private def F (p u m r v n : List Sign) : SecondJet :=
  let f := coeff t ti
  factor t ti (f p) (f u) (f m) (f r) (f v) (f n)

set_option maxHeartbeats 1000000 in
private theorem extract (i : Bool) (p u m r v n : List Sign) :
    let w := writhe (word p u m r v n)
    let D := det (exponent p) (exponent u) (exponent m) (exponent r) (exponent v) (exponent n)
    let E := excess (exponent p) (exponent u) (exponent m) (exponent r) (exponent v) (exponent n)
    val (F p u m r v n) = D ∧ deriv i (F p u m r v n) = (w-1)*D+2*E := by
  have vc (l : List Sign) := (eval_coeff i l).1
  have dc (l : List Sign) := (eval_coeff i l).2
  simp only [writhe_word, F, factor, det, excess, deriv_add, deriv_neg, deriv_mul, deriv_t,
    deriv_ti, deriv_one, deriv_two, val_add, val_neg, val_mul, val_t, val_ti, val_one, val_two,
    vc, dc]
  constructor <;> grind only

private theorem cancel (a : SecondJet) (k : Int)
    (eq : -(1+t)*a = (1+t)*Exchange.weight (-k)) :
    val a = -Exchange.sign (-k) ∧
    deriv false a + deriv true a = -4*k*val a := by
  have lo := congrArg (fun z : SecondJet => z.value.slope) eq
  have hi := congrArg (fun z : SecondJet => z.slope.slope) eq
  let s := Exchange.sign (-k)
  change 0*a.value.slope+1*a.value.value = 0*(-k*s)+(-1)*s at lo
  change 0*a.slope.slope+1*a.slope.value+(1*a.value.slope+1*a.value.value) =
    0*(-k*(-k)*s)+(-1)*(-k*s)+((-1)*(-k*s)+(-1)*s) at hi
  change a.value.value = -s ∧ 2*a.value.slope+2*a.slope.value = -4*k*a.value.value
  grind only

/-- Equations (5) and (6) in notes/four-strand-middle-powers.md, directly
from the coefficient and knot conditions, without a writhe bound. -/
theorem unitJones_equations (p u m r v n : List Sign)
    (knot : IsKnot ⟨3,word p u m r v n⟩)
    (unit : jonesCoefficient ⟨3,word p u m r v n⟩ = oneCoefficient) :
    let w := writhe (word p u m r v n)
    det (exponent p) (exponent u) (exponent m) (exponent r) (exponent v) (exponent n) =
      Exchange.epsilon w ∧
    excess (exponent p) (exponent u) (exponent m) (exponent r) (exponent v) (exponent n) =
      -w*Exchange.epsilon w := by
  have h := Exchange.unit_trace Exchange.weight (by decide +kernel) Exchange.weight_add _ knot unit
  have one : Exchange.weight 1 = t := by decide +kernel
  have neg : Exchange.weight (-1) = ti := by decide +kernel
  dsimp only at h
  rw [one, neg, trace_factor t ti (by decide +kernel)] at h
  let w := writhe (word p u m r v n)
  obtain ⟨d,a⟩ := cancel (F p u m r v n) ((w+1)/2) h
  obtain ⟨b,c⟩ := extract false p u m r v n
  have e := (extract true p u m r v n).2
  have j := Exchange.odd _ knot
  dsimp only [Exchange.epsilon]
  change val _ = -Exchange.sign (-((writhe (word p u m r v n)+1)/2)) at d
  unfold w at a
  constructor
  · exact b.symm.trans d
  · rw [c, e, ← b] at a
    rw [← d]
    grind only

end Integral

/-- The two middle exponents divide the same cubic as in the
exchange-move obstruction. Here even their product divides it. -/
theorem unitJones_dvd (p u m r v n : List Sign)
    (knot : IsKnot ⟨3,word p u m r v n⟩)
    (unit : jonesCoefficient ⟨3,word p u m r v n⟩ = oneCoefficient) :
    exponent m * exponent n ∣
      Exchange.cubic (writhe (word p u m r v n)) (exponent m + exponent n) := by
  obtain ⟨a,b⟩ := unitJones_equations p u m r v n knot unit
  let P := exponent p + exponent r
  let Q := exponent u + exponent v
  let I := exponent p * exponent r
  let J := exponent u * exponent v
  refine ⟨I*Q+J*P-(exponent m+exponent n)*(I+J+I*J), ?_⟩
  dsimp only [P,Q,I,J,Exchange.cubic]
  unfold det at a
  unfold excess at b
  rw [writhe_word] at a b ⊢
  grind only

end Jones.TL₄.MiddlePowers
