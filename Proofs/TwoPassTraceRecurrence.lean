import Proofs.TwoPassWeightedTrace

/-!
# A two-value recurrence for the weighted trace of two ascending passes
-/

namespace Jones.TwoPassTrace

open StabilizationSmoothing

/-- All weighted smoothing states of one ascending pass. -/
def passStates : (n : Nat) → (Fin n → Bool → Rat) → List (WeightedRows n)
  | 0, _ => [([],1)]
  | n+1, weights =>
    let states := passStates n (lowerBits weights)
    extendStates false (weights (Fin.last n) false) states ++
      extendStates true (weights (Fin.last n) true) states

/-- The state sum with both passes unrestricted. -/
def fullSum (loop : Rat) (n : Nat) (f g : Fin n → Bool → Rat) : Rat :=
  weightSum loop (passStates n f) (passStates n g)

/-- The state sum when the final second-pass row is forced to be
vertical with weight one. -/
def trimSum (loop : Rat) : (n : Nat) → (Fin n → Bool → Rat) → (Fin n → Bool → Rat) → Rat
  | 0, _, _ => 1
  | n+1, f, g => weightSum loop (passStates (n+1) f)
      (extendStates false 1 (passStates n (lowerBits g)))

/-- The factor left by the previous last row when the outer pair is
smoothed to two caps. -/
def innerFactor (loop : Rat) : (n : Nat) → (Fin n → Bool → Rat) → Rat
  | 0, _ => loop
  | n+1, g => loop * g (Fin.last n) false + g (Fin.last n) true

private theorem extendStates_append (flag : Bool) (scalar : Rat) (l r : List (WeightedRows n)) :
    extendStates flag scalar (l ++ r) =
      extendStates flag scalar l ++ extendStates flag scalar r := List.map_append ..

private theorem largest_two_caps (loop : Rat) (n : Nat) (f g : Fin n → Bool → Rat) (p q : Rat) :
    weightSum loop (extendStates true p (passStates n f)) (extendStates true q (passStates n g)) =
      p*q*innerFactor loop n g * trimSum loop n f g := by
  cases n with
  | zero =>
    simp only [passStates,innerFactor,trimSum,Rat.mul_one,weightSum_two_caps_base]
  | succ n =>
    rw [show passStates (n+1) g =
      extendStates false (g (Fin.last n) false) (passStates n (lowerBits g)) ++
        extendStates true (g (Fin.last n) true) (passStates n (lowerBits g)) from rfl,
      extendStates_append,weightSum_append_right,weightSum_two_caps,weightSum_two_caps]
    change _ = p*q*(loop*g (Fin.last n) false + g (Fin.last n) true) *
      weightSum loop (passStates (n+1) f) (extendStates false 1 (passStates n (lowerBits g)))
    simp only [Bool.false_eq_true,ite_false,ite_true,Rat.mul_one]
    grind

/-- The full and trimmed traces on a wider word computed from
the two traces at the preceding width. -/
theorem sum_succ (loop : Rat) (n : Nat) (f g : Fin (n+1) → Bool → Rat) :
    let a := f (Fin.last n) false
    let b := f (Fin.last n) true
    let c := g (Fin.last n) false
    let d := g (Fin.last n) true
    let full := fullSum loop n (lowerBits f) (lowerBits g)
    let trim := trimSum loop n (lowerBits f) (lowerBits g)
    fullSum loop (n+1) f g =
      (a*c*loop + b*c + a*d) * full + b*d*(innerFactor loop n (lowerBits g)) * trim ∧
    trimSum loop (n+1) f g = (a*loop + b) * full := by
  dsimp only [fullSum]
  let L := passStates n (lowerBits f)
  let R := passStates n (lowerBits g)
  let a := f (Fin.last n) false
  let b := f (Fin.last n) true
  let c := g (Fin.last n) false
  let d := g (Fin.last n) true
  change weightSum loop (extendStates false a L ++ extendStates true b L)
      (extendStates false c R ++ extendStates true d R) =
      (a*c*loop + b*c + a*d)*weightSum loop L R +
        b*d*(innerFactor loop n (lowerBits g))*trimSum loop n (lowerBits f) (lowerBits g) ∧
    weightSum loop (extendStates false a L ++ extendStates true b L) (extendStates false 1 R) =
      (a*loop+b)*weightSum loop L R
  rw [weightSum_append_right]
  simp only [weightSum_append_left]
  rw [weightSum_at_most_one loop L R a c false false (.inl rfl),
    weightSum_at_most_one loop L R b c true false (.inr rfl),
    weightSum_at_most_one loop L R a d false true (.inl rfl),
    largest_two_caps loop n (lowerBits f) (lowerBits g) b d,
    weightSum_at_most_one loop L R a 1 false false (.inl rfl),
    weightSum_at_most_one loop L R b 1 true false (.inr rfl)]
  simp only [Bool.false_or,Bool.or_false,Bool.false_eq_true,ite_false,ite_true,Rat.mul_one]
  grind

/-- Compute the full and trimmed traces with a single recursive call
per gap and a constant number of rational operations. -/
def trace (loop : Rat) : (n : Nat) → (Fin n → Bool → Rat) →
    (Fin n → Bool → Rat) → Rat × Rat
  | 0, _, _ => (1,1)
  | n+1, f, g =>
    let a := f (Fin.last n) false
    let b := f (Fin.last n) true
    let c := g (Fin.last n) false
    let d := g (Fin.last n) true
    let prev := trace loop n (lowerBits f) (lowerBits g)
    ((a*c*loop + b*c + a*d) * prev.1 +
      b*d*(innerFactor loop n (lowerBits g)) * prev.2, (a*loop + b) * prev.1)

/-- The two-value recurrence computes the weighted state sums. -/
theorem trace_correct (loop : Rat) (n : Nat) (f g : Fin n → Bool → Rat) :
    trace loop n f g = (fullSum loop n f g,trimSum loop n f g) := by
  induction n with
  | zero => simp [trace,fullSum,trimSum,passStates,weightSum_empty]
  | succ n ih =>
    have step := sum_succ loop n f g
    simp only [trace,ih]
    exact Prod.ext step.1.symm step.2.symm

end Jones.TwoPassTrace
