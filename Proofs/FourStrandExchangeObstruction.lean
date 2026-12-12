import Proofs.FourStrandExchangeTrace
import Proofs.MatrixTraceDerivatives

/-!
For any exchange word with unit Jones polynomial and knot closure, two
integral derivatives give a cubic divisibility condition on its pieces.
No bound on writhe or on the number of crossings is required.
-/

namespace Jones.TL₄.Exchange

open MatrixTraceDerivatives

def exponent (g : BraidWord 2) : Int := (g.map fun l => l.sign.exponent).sum
def signedEntry (g : BraidWord 2) : Int := -(block (-1 : Int) (-1) g).c
def integralTrace (g : BraidWord 2) : Int := (block (-1 : Int) (-1) g).trace

def eta (g : BraidWord 2) : Int :=
  exponent g * signedEntry g + integralTrace g - 2 - signedEntry g ^ 2

def sign (e : Int) : Int := if e % 2 = 0 then 1 else -1

def epsilon (w : Int) : Int := -sign (-((w+1)/2))

def cubic (w u : Int) : Int := u^3 - w*u^2 - w*epsilon w*u + epsilon w

private theorem writhe_word (g h : BraidWord 2) :
    writhe (word g h) = exponent g + exponent h := by
  simp [writhe, word, exponent, List.map_map, Function.comp_def, Crossing.widen, Sign.exponent]
  grind

theorem odd (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) :
    writhe w = 2*((writhe w+1)/2)-1 := by
  have p := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at p
  have par (v : BraidWord 3) : writhe v % 2 = (v.length : Int) % 2 := by
    induction v with
    | nil => rfl
    | cons l v ih =>
      rw [show writhe (l :: v) = l.sign.exponent + writhe v from rfl, List.length_cons]
      cases l.sign <;> simp only [Sign.exponent] <;> omega
  have := par w
  omega

private theorem sign_add (a b : Int) : sign (a+b) = sign a * sign b := by
  unfold sign
  split <;> split <;> split <;> omega

/-- Two independent square-zero variables, with t = -exp(x+y). -/
def weight (e : Int) : SecondJet :=
  ⟨⟨sign e, e*sign e⟩, ⟨e*sign e, e*e*sign e⟩⟩

theorem weight_add (a b : Int) : weight (a+b) = weight a * weight b := by
  let s := sign a
  let t := sign b
  unfold weight
  rw [sign_add]
  change FirstJet.mk (FirstJet.mk (s*t) ((a+b)*(s*t)))
      (FirstJet.mk ((a+b)*(s*t)) ((a+b)*(a+b)*(s*t))) =
    FirstJet.mk (FirstJet.mk (s*t) (s*(b*t)+a*s*t))
      (FirstJet.mk (s*(b*t)+a*s*t) (s*(b*b*t)+a*s*(b*t)+(a*s*(b*t)+a*a*s*t)))
  congr 1 <;> congr 1 <;> grind

private abbrev t : SecondJet := ⟨⟨-1,-1⟩,⟨-1,-1⟩⟩
private abbrev ti : SecondJet := ⟨⟨-1,1⟩,⟨1,-1⟩⟩
private abbrev val (a : SecondJet) : Int := a.value.value

private def slope (i : Bool) (a : SecondJet) : Int :=
  if i then a.slope.value else a.value.slope

private theorem val_add (a b : SecondJet) : val (a+b) = val a+val b := rfl
private theorem val_sub (a b : SecondJet) : val (a-b) = val a-val b := rfl
private theorem val_neg (a : SecondJet) : val (-a) = -val a := rfl
private theorem val_mul (a b : SecondJet) : val (a*b) = val a*val b := rfl
private theorem val_t : val t = -1 := rfl
private theorem val_ti : val ti = -1 := rfl
private theorem val_one : val 1 = 1 := rfl
private theorem slope_add (i : Bool) (a b : SecondJet) :
    slope i (a+b) = slope i a+slope i b := by cases i <;> rfl
private theorem slope_sub (i : Bool) (a b : SecondJet) :
    slope i (a-b) = slope i a-slope i b := by cases i <;> rfl
private theorem slope_neg (i : Bool) (a : SecondJet) :
    slope i (-a) = -slope i a := by cases i <;> rfl
private theorem slope_mul (i : Bool) (a b : SecondJet) :
    slope i (a*b) = val a*slope i b+slope i a*val b := by cases i <;> rfl
private theorem slope_t (i : Bool) : slope i t = -1 := by cases i <;> rfl
private theorem slope_ti (i : Bool) : slope i ti = 1 := by cases i <;> rfl
private theorem slope_one (i : Bool) : slope i 1 = 0 := by cases i <;> rfl

/-- Twice the logarithmic derivative is e times the matrix plus the
commutator with the fixed matrix with rows (0,1), (-1,1). -/
private def derivative (i : Bool) (e : Int) (m : Block SecondJet) (n : Block Int) : Prop :=
  val m.a = n.a ∧ val m.b = n.b ∧ val m.c = n.c ∧ val m.d = n.d ∧
  2*slope i m.a = e*n.a+n.c+n.b ∧
  2*slope i m.b = e*n.b+n.d-n.a-n.b ∧
  2*slope i m.c = e*n.c-n.a+n.c+n.d ∧
  2*slope i m.d = e*n.d-n.b-n.c

private theorem derivative_step (i : Bool) (e : Int) (m : Block SecondJet) (n : Block Int)
    (ih : derivative i e m n) (l : Crossing 2) :
    derivative i (l.sign.exponent+e) (step t ti l m) (step (-1) (-1) l n) := by
  obtain ⟨j,s⟩ := l
  obtain ⟨a,b,c,d,da,db,dc,dd⟩ := ih
  by_cases idx : j.val = 0 <;> cases s <;>
    simp only [derivative, step, idx, ite_true, ite_false, Sign.exponent, slope_mul, slope_add,
      slope_sub, slope_neg, slope_t, slope_ti, val_mul, val_sub, val_add, val_neg, val_t,
      val_ti, a, b, c, d] <;> grind only

private theorem block_derivative (i : Bool) (g : BraidWord 2) :
    derivative i (exponent g) (block t ti g) (block (-1) (-1) g) := by
  induction g with
  | nil => cases i <;> unfold derivative <;> decide +kernel
  | cons l g ih => exact derivative_step i _ _ _ ih l

private def first (g : BraidWord 2) : SecondJet := (block t ti g).first t
private def shift (g : BraidWord 2) : SecondJet := t+ti+(block t ti g).trace

private theorem pieces (i : Bool) (g : BraidWord 2) :
    val (first g) = signedEntry g ∧ val (shift g) = integralTrace g-2 ∧
    2*slope i (first g) = (exponent g+1)*signedEntry g-integralTrace g ∧
    2*slope i (shift g) = exponent g*integralTrace g := by
  obtain ⟨a,b,c,d,da,db,dc,dd⟩ := block_derivative i g
  simp only [first, shift, Block.first, Block.trace, signedEntry, integralTrace,
    slope_mul, slope_add, slope_sub, slope_one, slope_t, slope_ti, val_mul,
    val_sub, val_add, val_one, val_t, val_ti, a, c, d]
  grind only

private def mixed (a : SecondJet) : Int := a.slope.slope

private theorem mixed_mul (a b : SecondJet) :
    mixed (a*b) = val a*mixed b+slope false a*slope true b+
      (slope true a*slope false b+mixed a*val b) := rfl
private theorem mixed_add (a b : SecondJet) : mixed (a+b) = mixed a+mixed b := rfl
private theorem mixed_sub (a b : SecondJet) : mixed (a-b) = mixed a-mixed b := rfl

private def left (a b c : SecondJet) : SecondJet :=
  (t+ti+2)*a-(1+t)*b+(1+t)*(1+t)*c

private theorem extract_left (a b c : SecondJet) :
    slope false (left a b c) = val b ∧
    mixed (left a b c) =
      -2*val a+val b+slope false b+slope true b+2*val c := by
  have h : t+ti+2 = (⟨⟨0,0⟩,⟨0,-2⟩⟩ : SecondJet) := by decide +kernel
  have j : 1+t = (⟨⟨0,-1⟩,⟨-1,-1⟩⟩ : SecondJet) := by decide +kernel
  have k : (1+t)*(1+t) = (⟨⟨0,0⟩,⟨0,2⟩⟩ : SecondJet) := by decide +kernel
  unfold left
  rw [h, k, j]
  simp only [mixed_add, mixed_sub, mixed_mul, slope_add, slope_sub, slope_mul]
  simp only [val, mixed, slope, Bool.false_eq_true, ite_false, ite_true]
  grind only

private def right (k : Int) : SecondJet := (1+t+t*t)*((1+t)*weight (-k))

private theorem extract_right (k : Int) :
    slope false (right k) = -sign (-k) ∧ mixed (right k) = (3-2*k)*(-sign (-k)) := by
  have h : 1+t+t*t = (⟨⟨1,1⟩,⟨1,3⟩⟩ : SecondJet) := by decide +kernel
  have j : 1+t = (⟨⟨0,-1⟩,⟨-1,-1⟩⟩ : SecondJet) := by decide +kernel
  unfold right
  rw [h, j]
  simp only [mixed_mul, slope_mul, val_mul]
  simp only [val, mixed, slope, weight, Bool.false_eq_true, ite_false, ite_true]
  grind only

private def middle (g h : BraidWord 2) : SecondJet :=
  shift g*first h+first g*shift h

private theorem extract_middle (i : Bool) (g h : BraidWord 2) :
    2*slope i (middle g h) + 2*val (shift g*shift h) =
      (exponent g+exponent h+1)*val (middle g h) +
      2*(exponent g*signedEntry h+exponent h*signedEntry g+4-integralTrace g-integralTrace h) := by
  obtain ⟨a,b,da,db⟩ := pieces i g
  obtain ⟨c,d,dc,dd⟩ := pieces i h
  simp only [middle, slope_add, slope_mul, val_add, val_mul, a, b, c, d]
  grind only

/-- Constant term and twice the two first derivatives of the shifted trace. -/
def moments (a : SecondJet) (v d : Int) : Prop :=
  a.value.value = v ∧ 2*a.value.slope = d ∧ 2*a.slope.value = d

theorem trace_moments (g : BraidWord 2) :
    moments (weight 1 + weight (-1) + (block (weight 1) (weight (-1)) g).trace)
      (integralTrace g-2) (exponent g * integralTrace g) := by
  rw [show weight 1 = t by decide +kernel, show weight (-1) = ti by decide +kernel]
  exact ⟨(pieces false g).2.1, (pieces false g).2.2.2, (pieces true g).2.2.2⟩

def pairA (g h : BraidWord 2) : Int :=
  signedEntry h*(integralTrace g-2)+signedEntry g*(integralTrace h-2)

def pairB (g h : BraidWord 2) : Int :=
  4-integralTrace g-integralTrace h+exponent g*signedEntry h+
    exponent h*signedEntry g-signedEntry g*signedEntry h

private theorem extract_other (a b c : SecondJet) :
    val (left a b c) = 0 ∧ slope true (left a b c) = val b := by
  have h : t+ti+2 = (⟨⟨0,0⟩,⟨0,-2⟩⟩ : SecondJet) := by decide +kernel
  have j : 1+t = (⟨⟨0,-1⟩,⟨-1,-1⟩⟩ : SecondJet) := by decide +kernel
  unfold left
  rw [h, j]
  simp only [slope_add, slope_sub, slope_mul, val_mul, val_add, val_sub]
  simp only [val, slope, ite_true]
  grind only

/-- The exchange trace times 1+t+t² in the second jet ring. This identity
does not require the exchange word itself to close to a knot. -/
theorem pairing_jet (g h : BraidWord 2) :
    let m := block (weight 1) (weight (-1))
    let p := pairing (weight 1) (weight (-1)) (m g) (m h)
    p.value.value = 0 ∧ p.value.slope = pairA g h ∧ p.slope.value = pairA g h ∧
      p.slope.slope = (exponent g + exponent h + 2)*pairA g h + 2*pairB g h := by
  rw [show weight 1 = t by decide +kernel, show weight (-1) = ti by decide +kernel]
  dsimp only [pairing]
  rw [Lean.Grind.Semiring.mul_assoc (t+ti+2), Lean.Grind.Semiring.mul_assoc ((1+t)*(1+t))]
  let a := first g*first h
  let b := middle g h
  let c := shift g*shift h
  change val (left a b c) = 0 ∧ slope false (left a b c) = pairA g h ∧
    slope true (left a b c) = pairA g h ∧
    mixed (left a b c) = (exponent g + exponent h + 2)*pairA g h + 2*pairB g h
  have vb : val b = pairA g h := by
    simp only [b, middle, val_add, val_mul, (pieces false g).1, (pieces false g).2.1,
      (pieces false h).1, (pieces false h).2.1, pairA]
    grind only
  have va : val a = signedEntry g*signedEntry h := by
    rw [show a = first g*first h from rfl, val_mul, (pieces false g).1, (pieces false h).1]
  obtain ⟨z, r⟩ := extract_other a b c
  obtain ⟨l, d⟩ := extract_left a b c
  refine ⟨z,l.trans vb,r.trans vb,?_⟩
  rw [d, va, vb]
  have u := extract_middle false g h
  have v := extract_middle true g h
  rw [show middle g h = b from rfl, vb] at u v
  unfold c pairB
  grind only

private theorem raw_equations (g h : BraidWord 2) (knot : IsKnot ⟨3,word g h⟩)
    (unit : jonesCoefficient ⟨3,word g h⟩ = oneCoefficient) :
    let w := exponent g+exponent h
    val (middle g h) = epsilon w ∧
    -2*val (first g*first h)+val (middle g h)+slope false (middle g h)+
      slope true (middle g h)+2*val (shift g*shift h) = (2-w)*epsilon w := by
  have eq := unitJones_pairing weight (by decide +kernel) weight_add g h knot unit
  have par := odd _ knot
  rw [writhe_word] at eq par
  let k := (exponent g+exponent h+1)/2
  have bound : 3-2*k = 2-(exponent g+exponent h) := by unfold k; omega
  have one : weight 1 = t := by decide +kernel
  have neg : weight (-1) = ti := by decide +kernel
  rw [one, neg] at eq
  have regroup : ∀ a b : SecondJet, (t+ti+2)*a*b = (t+ti+2)*(a*b) :=
    fun a b => Lean.Grind.Semiring.mul_assoc ..
  dsimp only [pairing] at eq
  rw [regroup, Lean.Grind.Semiring.mul_assoc ((1+t)*(1+t))] at eq
  change left (first g*first h) (middle g h) (shift g*shift h) = right k at eq
  obtain ⟨a,b⟩ := extract_left (first g*first h) (middle g h) (shift g*shift h)
  obtain ⟨c,d⟩ := extract_right k
  rw [eq, c] at a
  rw [eq, d, bound] at b
  exact ⟨a.symm,b.symm⟩

/-- Two integer identities for exchange braids. The first is a Bézout
certificate for the lower left entries of the two three-strand blocks. -/
theorem unitJones_equations (g h : BraidWord 2) (knot : IsKnot ⟨3,word g h⟩)
    (unit : jonesCoefficient ⟨3,word g h⟩ = oneCoefficient) :
    let w := exponent g+exponent h
    signedEntry h*(integralTrace g-2)+signedEntry g*(integralTrace h-2) = epsilon w ∧
    integralTrace g+integralTrace h = 4+w*epsilon w+exponent g*signedEntry h+
      exponent h*signedEntry g-signedEntry g*signedEntry h := by
  obtain ⟨a,b⟩ := raw_equations g h knot unit
  have c := extract_middle false g h
  have d := extract_middle true g h
  have f := pieces false g
  have j := pieces false h
  rw [val_mul, f.1, j.1, a] at b
  rw [a] at c d
  simp only [middle, val_add, val_mul, f.1, f.2.1, j.1, j.2.1] at a
  dsimp only
  constructor
  · rw [← a]; grind only
  · clear f j a
    grind only

/-- The factor on the left depends on h only through its signed entry. -/
theorem unitJones_cubic (g h : BraidWord 2) (knot : IsKnot ⟨3,word g h⟩)
    (unit : jonesCoefficient ⟨3,word g h⟩ = oneCoefficient) :
    (signedEntry h-signedEntry g)*eta g = cubic (exponent g+exponent h) (signedEntry g) := by
  obtain ⟨a,b⟩ := unitJones_equations g h knot unit
  unfold eta cubic
  grind only

theorem unitJones_dvd (g h : BraidWord 2) (knot : IsKnot ⟨3,word g h⟩)
    (unit : jonesCoefficient ⟨3,word g h⟩ = oneCoefficient) :
    eta g ∣ cubic (exponent g+exponent h) (signedEntry g) :=
  ⟨signedEntry h-signedEntry g, by rw [← unitJones_cubic g h knot unit, Int.mul_comm]⟩

end Jones.TL₄.Exchange
