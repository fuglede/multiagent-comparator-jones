import Proofs.FourStrandLineJet

/-!
# Integral moment obstructions for the parabolic indexed word

All three final equations use the knot and Jones coefficient predicates
on four-strand words with arbitrary signed indices and powers.
-/

namespace Jones.TL₄.Line
open Lean.Grind MatrixTraceDerivatives MiddlePowers

def expJet (n : Int) : SecondJet := ⟨⟨1,n⟩,⟨n,n*n⟩⟩

private theorem expJet_add (n m : Int) : expJet (n+m) = expJet n * expJet m := by
  change _ = FirstJet.mk (FirstJet.mk (1*1 : Int) (1*m+n*1))
    (FirstJet.mk (1*m+n*1) (1*(m*m)+n*m+(n*m+n*n*1)))
  unfold expJet
  congr 1 <;> congr 1 <;> grind

private theorem run_power (i : Walk) :
    1-(1+T)*coeff T Ti i = expJet (exponent i) := by
  induction i with
  | nil => decide +kernel
  | cons s i ih =>
    rw [show exponent (s::i) = s.exponent+exponent i from rfl, expJet_add, ← ih]
    have p : expJet 1 = -T := by decide +kernel
    have n : expJet (-1) = -Ti := by decide +kernel
    have := inv
    cases s <;> simp only [Sign.exponent, p, n, coeff] <;> grind only

private theorem folded_body (l : List Power) (z : Column2 SecondJet) :
    let x := foldedBurauWord T Ti (body l) z
    x .nested = z .nested ∧
      (z .nested = 0 → x .parallel = expJet (total l) * z .parallel) := by
  induction l with
  | nil =>
    have e : expJet 0 = 1 := rfl
    simp only [body, foldedBurauWord, total, e, Semiring.one_mul, and_self,
      implies_true]
  | cons p l ih =>
    obtain ⟨h,hh⟩ := ih
    dsimp only
    rw [body, fold_app, part, fold_app, fold_walk T Ti inv, folded_run T Ti inv,
      fold_walk T Ti inv, total, expJet_add]
    refine ⟨h, ?_⟩
    intro hz
    rw [show p.k = exponent p.signs from rfl, ← run_power]
    simp [row2, h, hh hz, hz]
    grind only

theorem folded_trace (r : Bool) (l : List Power) :
    foldedBurauTrace T Ti (braid r l) =
      let c := if r then T*T*T else 1
      expJet (total l)*c + c := by
  simp only [foldedBurauTrace, braid, fold_app, fold_tail T Ti inv]
  rw [(folded_body l _).1, (folded_body l _).2]
  · simp [supported, Semiring.mul_one]
  · simp [supported, Semiring.mul_zero]

def Cases (r : Bool) (q : Int) : Prop :=
  (r = false ∧ q = 1) ∨ (r = true ∧ (q = -3 ∨ q = -5))

private theorem scalar (r : Bool) (q : Int) (allowed : Cases r q) :
    let s := T+Ti
    let c := if r then T*T*T else 1
    let w := q + (if r then 6 else 0)
    s*s+s-1+(s+1)*standardBurauTrace T Ti (tail r) + (expJet q*c+c) =
      (1+T)*Exchange.weight (-((w+1)/2)) := by
  rcases allowed with ⟨rfl,rfl⟩|⟨rfl,h|h⟩ <;> first | subst q; decide +kernel | decide +kernel

private theorem cancel (r : Bool) (a b : Int)
    (h : (T+Ti+1)*factor T r*jet a b = 0) : a = 0 ∧ b = 0 := by
  have x := congrArg (fun z : SecondJet => z.value.slope) h
  have y := congrArg (fun z : SecondJet => z.slope.slope) h
  cases r
  · change (-1)*a + 0*0 = 0 at x
    change (-1)*b + 0*a + (0*a + (-2)*0) = 0 at y
    omega
  · change 1*a + 2*0 = 0 at x
    change 1*b + 2*a + (2*a + 6*0) = 0 at y
    omega

theorem unitJones_jets (r : Bool) (l : List Power) (allowed : Cases r (total l))
    (knot : IsKnot ⟨3,braid r l⟩)
    (unit : jonesCoefficient ⟨3,braid r l⟩ = oneCoefficient) :
    first r l = 0 ∧ second r l = 0 := by
  have h := Exchange.unit_trace Exchange.weight (by decide +kernel) Exchange.weight_add
    _ knot unit
  change (T+Ti)*(T+Ti)+(T+Ti)-1+(T+Ti+1)*standardBurauTrace T Ti (braid r l)
    + foldedBurauTrace T Ti (braid r l) = (1+T)*Exchange.weight (-((writhe (braid r l)+1)/2)) at h
  rw [trace_jet, folded_trace, writhe_braid] at h
  have e := scalar r (total l) allowed
  dsimp only at h e
  apply cancel r
  grind only

def level (i : Int) := i*(i-1)

def moment : List Power → Int
  | [] => 0
  | p::l => p.k * level p.i + moment l

def momentSq : List Power → Int
  | [] => 0
  | p::l => p.k * (level p.i)^2 + momentSq l

private theorem pair_at (i : Int) : pair (next true i-i) = -4*level i := by
  simp only [next, ite_true, pair, level]
  grind

private theorem between_true (i : Int) (l : List Power) :
    between i (next true i) l =
      (level i^2-2*level i)*total l - 2*(level i+1)*moment l + momentSq l := by
  induction l with
  | nil => simp [between, total, moment, momentSq]
  | cons p l ih =>
    rw [between, ih, moment, momentSq, total]
    simp only [level, pair, next, ite_true]
    grind only

private theorem first_true (l : List Power) : first true l = -4 * moment l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [first, pair_at, ih, moment]
    grind only

private theorem second_true (l : List Power) :
    second true l = 2*total l*momentSq l - 2*(moment l)^2 - 4*total l*moment l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [second, pair_at, between_true, ih, moment, momentSq, total]
    grind only

/-- At the two negative parabolic folds, both moments vanish. -/
theorem unitJones_reflection (l : List Power) (sum : total l = -3 ∨ total l = -5)
    (knot : IsKnot ⟨3,braid true l⟩)
    (unit : jonesCoefficient ⟨3,braid true l⟩ = oneCoefficient) :
    moment l = 0 ∧ momentSq l = 0 := by
  obtain ⟨h,hh⟩ := unitJones_jets true l (.inr ⟨rfl,sum⟩) knot unit
  rw [first_true] at h
  have eq : moment l = 0 := by omega
  rw [second_true, eq] at hh
  exact ⟨eq, by rcases sum with hu|hu <;> rw [hu] at hh <;> omega⟩

def quartic (d : Int) := d*(d-2)*(d-1)*(d+1)

def interactions (i : Int) : List Power → Int
  | [] => 0
  | p::l => p.k * quartic (p.i-i) + interactions i l

def orderedPairs : List Power → Int
  | [] => 0
  | p::l => p.k * interactions p.i l + orderedPairs l

private theorem between_false (i : Int) (l : List Power) :
    between i (next false i) l = interactions i l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [between, ih, interactions]
    simp only [pair, quartic, next, Bool.false_eq_true, ite_false]
    grind only

private theorem second_false (l : List Power) : second false l = 2*orderedPairs l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [second, between_false, ih, orderedPairs]
    simp only [pair, next, Bool.false_eq_true, ite_false]
    grind only

/-- At the positive parabolic fold the ordered quartic sum vanishes. -/
theorem unitJones_translation (l : List Power) (sum : total l = 1)
    (knot : IsKnot ⟨3,braid false l⟩)
    (unit : jonesCoefficient ⟨3,braid false l⟩ = oneCoefficient) :
    orderedPairs l = 0 := by
  have h := (unitJones_jets false l (.inl ⟨rfl,sum⟩) knot unit).2
  rw [second_false] at h
  omega

end Jones.TL₄.Line
