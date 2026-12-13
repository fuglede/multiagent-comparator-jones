import Proofs.FourStrandLineAction

/-!
# Moving twists between the first and third generators

A signed list encodes the power of c a⁻¹. Work with cleared arc pairings
so the transfer identity remains valid even when 1 + t vanishes.
-/

namespace Jones.TL₄.OuterTransfers

open Lean.Grind

def move : List Sign → BraidWord 3 → BraidWord 3
  | [], w => w
  | s::l, w => ⟨2,s⟩ :: ⟨0,s.flip⟩ :: move l w

theorem writhe_move (l : List Sign) (w : BraidWord 3) : writhe (move l w) = writhe w := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s <;> simp [move, Sign.flip, writhe, Sign.exponent] at * <;> omega

variable {K : Type} [CommRing K] (t ti : K)

def phase : List Sign → K
  | [] => 1
  | .positive::l => -t * phase l
  | .negative::l => -ti * phase l

def first (x : Column3 K) := (1+t)*x 0-x 1
def last (x : Column3 K) := (1+t)*x 2-t*x 1
def left (w : BraidWord 3) := first t (burauWord t ti w (supported 0 1))
def right (w : BraidWord 3) := last t (burauWord t ti w (supported 2 1))

variable (inv : t*ti = 1)
include inv

theorem folded (l : List Sign) (w : BraidWord 3) (z : Column2 K) :
    foldedBurauWord t ti (move l w) z = foldedBurauWord t ti w z := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    funext j
    cases s <;> cases j <;>
      simp [move, Sign.flip, foldedBurauWord, ih, burauGenerator2, foldCrossing] <;> grind only

theorem action (l : List Sign) (w : BraidWord 3) (z : Column3 K) :
    let x := burauWord t ti w z
    let y := burauWord t ti (move l w) z
    phase t ti l * first t y = first t x ∧
      last t y = phase t ti l * last t x ∧ y 1 = x 1 := by
  induction l with
  | nil => simp only [move, phase, Semiring.one_mul, and_self]
  | cons s l ih =>
    dsimp only at ih
    obtain ⟨a,b,c⟩ := ih
    cases s <;>
      simp [move, Sign.flip, burauWord, burauGenerator, phase, first, last] at * <;>
      grind only

theorem trace_move (l : List Sign) (w : BraidWord 3) :
    let z := phase t ti l
    z * (1+t) * (standardBurauTrace t ti (move l w) - standardBurauTrace t ti w)
      = (z-1) * (z * right t ti w - left t ti w) := by
  have a := (action t ti inv l w (supported 0 1)).1
  have b := (action t ti inv l w (supported 0 1)).2.2
  have c := (action t ti inv l w (supported 1 1)).2.2
  have d := (action t ti inv l w (supported 2 1)).2.1
  have e := (action t ti inv l w (supported 2 1)).2.2
  clear inv
  dsimp only [standardBurauTrace, left, right, first, last] at *
  rw [b] at a
  rw [e] at d
  rw [c]
  have de := congrArg (fun x => phase t ti l * x) d
  grind only

omit inv in
theorem pair (f : Int → K) (zero : f 0 = 1) (add : ∀ i j, f (i+j) = f i * f j)
    (l : List Sign) (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (knot' : IsKnot ⟨3,move l w⟩)
    (unit' : jonesCoefficient ⟨3,move l w⟩ = oneCoefficient) :
    let z := phase (f 1) (f (-1)) l
    (f 1+f (-1)+1) * (z-1) *
      (z * right (f 1) (f (-1)) w - left (f 1) (f (-1)) w) = 0 := by
  have hi : f 1 * f (-1) = 1 := by rw [← add]; exact zero
  have h := Exchange.unit_trace f zero add w knot unit
  have g := Exchange.unit_trace f zero add _ knot' unit'
  dsimp only at h g ⊢
  rw [writhe_move, foldedBurauTrace, folded _ _ hi, folded _ _ hi, ← foldedBurauTrace] at g
  have diff : (f 1+f (-1)+1) *
      (standardBurauTrace (f 1) (f (-1)) (move l w) -
        standardBurauTrace (f 1) (f (-1)) w) = 0 := by grind only
  rw [Semiring.mul_assoc, ← trace_move _ _ hi]
  grind only

omit inv in
private theorem eliminate (s z r a b : K)
    (p : s*(z-1)*(z*b-a) = 0) (q : s*(r-1)*(r*b-a) = 0) :
    let d := s*(z-1)*(r-1)*(z-r)
    d*a = 0 ∧ d*b = 0 := by
  have f := congrArg (fun x => (r-1)*x) p
  have g := congrArg (fun x => (z-1)*x) q
  have h := congrArg (fun x => r*x) f
  have i := congrArg (fun x => z*x) g
  dsimp only at *
  constructor <;> grind only

def passes (w : BraidWord 3) : Prop :=
  IsKnot ⟨3,w⟩ ∧ jonesCoefficient ⟨3,w⟩ = oneCoefficient

omit inv in
/-- The multiplier retains all exceptional specializations, including
nontrivial zero divisors. No hypotheses about the signed lists are needed. -/
theorem triple (f : Int → K) (zero : f 0 = 1) (add : ∀ i j, f (i+j) = f i * f j)
    (l m : List Sign) (w : BraidWord 3)
    (p : passes w) (q : passes (move l w)) (r : passes (move m w)) :
    let z := phase (f 1) (f (-1)) l
    let u := phase (f 1) (f (-1)) m
    let d := (f 1+f (-1)+1) * (z-1) * (u-1) * (z-u)
    d * left (f 1) (f (-1)) w = 0 ∧ d * right (f 1) (f (-1)) w = 0 :=
  eliminate _ _ _ _ _ (pair f zero add l w p.1 p.2 q.1 q.2)
    (pair f zero add m w p.1 p.2 r.1 r.2)

end Jones.TL₄.OuterTransfers
