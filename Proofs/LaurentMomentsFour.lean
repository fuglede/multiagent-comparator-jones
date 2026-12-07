import Proofs.LaurentAtOne

/-!
# Laurent moments through order four

The moment of order `k` weights a Laurent term of exponent `e` by `e^k`.
Shifting exponents acts on these five moments by the binomial formulas.
These operations let a matching transfer evaluate the moments directly.
-/

namespace Jones.SparseLaurent

structure MomentsAtOne where
  zeroth : Int
  first : Int
  second : Int
  third : Int
  fourth : Int
  deriving DecidableEq, Inhabited, Repr

namespace MomentsAtOne

def zero : MomentsAtOne := ⟨0,0,0,0,0⟩

def single (e a : Int) : MomentsAtOne := ⟨a,a*e,a*e^2,a*e^3,a*e^4⟩

def add (u v : MomentsAtOne) : MomentsAtOne :=
  ⟨u.zeroth+v.zeroth,u.first+v.first,u.second+v.second,u.third+v.third,u.fourth+v.fourth⟩

def scale (a : Int) (v : MomentsAtOne) : MomentsAtOne :=
  ⟨a*v.zeroth,a*v.first,a*v.second,a*v.third,a*v.fourth⟩

/-- Compute the moments after adding `d` to every exponent. -/
def shift (d : Int) (v : MomentsAtOne) : MomentsAtOne :=
  ⟨v.zeroth,
   v.first + d*v.zeroth,
   v.second + 2*d*v.first + d^2*v.zeroth,
   v.third + 3*d*v.second + 3*d^2*v.first + d^3*v.zeroth,
   v.fourth + 4*d*v.third + 6*d^2*v.second + 4*d^3*v.first + d^4*v.zeroth⟩

/-- Compute the moments after multiplying by the bracket loop factor. -/
def timesLoop (v : MomentsAtOne) : MomentsAtOne :=
  ((v.shift 2).scale (-1)).add ((v.shift (-2)).scale (-1))

def timesLoopPower (v : MomentsAtOne) : Nat → MomentsAtOne
  | 0 => v
  | n+1 => (v.timesLoopPower n).timesLoop

/-- The first five Euler moments of a Laurent polynomial at one. -/
def ofPolynomial (p : Polynomial) : MomentsAtOne :=
  ⟨valueAtOne p, firstMoment p, weightedSum p (fun e => e^2),
    weightedSum p (fun e => e^3), weightedSum p (fun e => e^4)⟩

@[simp] theorem ofPolynomial_nil : ofPolynomial [] = zero := rfl

@[simp] theorem ofPolynomial_single (e a : Int) : ofPolynomial [(e,a)] = single e a := by
  simp [ofPolynomial, single, valueAtOne, firstMoment, weightedSum]

private theorem ofPolynomial_cons (e a : Int) (p : Polynomial) :
    ofPolynomial ((e,a) :: p) = (single e a).add (ofPolynomial p) := by
  simp [ofPolynomial, single, add, weightedSum, valueAtOne, firstMoment]

@[simp] theorem zero_add (v : MomentsAtOne) : zero.add v = v := by
  cases v
  simp [zero, add]

@[simp] theorem scale_one (v : MomentsAtOne) : v.scale 1 = v := by
  cases v
  simp [scale]

private theorem shift_add (d : Int) (u v : MomentsAtOne) :
    (u.add v).shift d = (u.shift d).add (v.shift d) := by
  cases u
  cases v
  simp only [add, shift, MomentsAtOne.mk.injEq, true_and]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem shift_single (e a d : Int) : (single e a).shift d = single (e+d) a := by
  simp only [shift, single, MomentsAtOne.mk.injEq, true_and, Int.pow_succ, Int.pow_zero, Int.one_mul]
  exact ⟨by grind, by grind, by grind, by grind⟩

private theorem ofPolynomial_shift (p : Polynomial) (d : Int) :
    ofPolynomial (p.map fun (e,a) => (e+d,a)) = (ofPolynomial p).shift d := by
  induction p with
  | nil => simp [shift, zero]
  | cons term p ih =>
    obtain ⟨e,a⟩ := term
    rw [List.map_cons, ofPolynomial_cons, ofPolynomial_cons, ih, shift_add, shift_single]

theorem ofPolynomial_addShift (p q : Polynomial) (d a : Int) :
    ofPolynomial (addShift p q d a) = (ofPolynomial p).add ((ofPolynomial q).shift d |>.scale a) := by
  rw [← ofPolynomial_shift q d]
  simp only [ofPolynomial, add, scale, MomentsAtOne.mk.injEq, valueAtOne, firstMoment, weightedSum_addShift]
  simp only [weightedSum, List.map_map, Function.comp_def, and_self]

theorem ofPolynomial_timesLoop (p : Polynomial) :
    ofPolynomial (SparseLaurent.timesLoop p) = (ofPolynomial p).timesLoop := by
  simp only [SparseLaurent.timesLoop, ofPolynomial_addShift, ofPolynomial_nil, zero_add, timesLoop]

theorem ofPolynomial_timesLoopPower (p : Polynomial) (n : Nat) :
    ofPolynomial (SparseLaurent.timesLoopPower p n) = (ofPolynomial p).timesLoopPower n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [SparseLaurent.timesLoopPower, timesLoopPower, ofPolynomial_timesLoop, ih]

theorem ofPolynomial_congr {p q : Polynomial} (same : coefficient p = coefficient q) :
    ofPolynomial p = ofPolynomial q := by
  simp only [ofPolynomial, valueAtOne, firstMoment, weightedSum_congr same]

end MomentsAtOne
end Jones.SparseLaurent
