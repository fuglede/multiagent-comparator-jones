import Init.Data.Rat.Lemmas
import Proofs.KhovanovBoundaryRank

/-! Compare the signed integral braid cube with its rational scalar
extension by clearing denominators on the finite chain basis. -/

namespace Jones.Khovanov.IntegralRank

theorem sum_intCast (l : List α) (f : α → Int) :
    (((l.map f).sum : Int) : Rat) = (l.map fun x => (f x : Rat)).sum := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, Rat.intCast_add, ih]

theorem clear_denominators {α : Type} [DecidableEq α] (basis : List α) (complete : ∀ t, t ∈ basis)
    (v : α → Rat) : ∃ a : Rat, a ≠ 0 ∧ ∃ w : α → Int, (fun t => (w t : Rat)) = fun t => a * v t := by
  classical
  have onList (l : List α) : ∃ a : Rat, a ≠ 0 ∧ ∃ w : α → Int,
      ∀ t ∈ l, (w t : Rat) = a * v t := by
    induction l with
    | nil => exact ⟨1, by decide, fun _ => 0, by simp⟩
    | cons t rest ih =>
      obtain ⟨a, aNonzero, w, hw⟩ := ih
      let q := a * v t
      let d : Int := q.den
      have dNonzero : (d : Rat) ≠ 0 := by
        intro h
        change (d : Rat) = (0 : Int) at h
        have eq := Rat.intCast_inj.mp h
        have positive := q.den_pos
        dsimp [d] at eq
        omega
      have clear : (q.num : Rat) = (d : Rat) * q := by
        have frac : (q.num : Rat) / (d : Rat) = q := by
          rw [← Rat.divInt_eq_div]
          exact Rat.num_divInt_den q
        calc
          (q.num : Rat) = ((q.num : Rat) / (d : Rat)) * (d : Rat) := (Rat.div_mul_cancel dNonzero).symm
          _ = q * (d : Rat) := congrArg (fun x => x * (d : Rat)) frac
          _ = (d : Rat) * q := Rat.mul_comm _ _
      refine ⟨(d : Rat) * a, fun h => (Rat.mul_eq_zero.mp h).elim dNonzero aNonzero,
        fun x => if x = t then q.num else d * w x, ?_⟩
      intro x hx
      by_cases eq : x = t
      · subst x
        simpa [Rat.mul_assoc, q] using clear
      · change ((if x = t then q.num else d * w x : Int) : Rat) = (d : Rat) * a * v x
        rw [ite_eq_right eq, Rat.intCast_mul, hw x ((List.mem_cons.mp hx).resolve_left eq), Rat.mul_assoc]
  obtain ⟨a, nonzero, w, eq⟩ := onList basis
  exact ⟨a, nonzero, w, funext (fun t => eq t (complete t))⟩

def rationalCombination {α : Type} {r : Nat} (cycles : Fin r → α → Rat) (c : Fin r → Rat) : α → Rat :=
  fun t => ((List.finRange r).map fun i => c i * cycles i t).sum

/-- A family whose rational homology classes are linearly independent. -/
def IndependentRationalCycles {α : Type} (d : (α → Rat) → α → Rat) {r : Nat}
    (cycles : Fin r → α → Rat) : Prop :=
  (∀ i, d (cycles i) = fun _ => 0) ∧ ∀ c v, d v = rationalCombination cycles c → c = fun _ => 0

/-- Independent rational homology classes can be represented by
independent integral cocycles after multiplying each by a denominator. -/
theorem independentCycles_of_rational {α : Type} [DecidableEq α] (basis : List α) (complete : ∀ t, t ∈ basis)
    (dInt : (α → Int) → α → Int) (dRat : (α → Rat) → α → Rat)
    (compatible : ∀ v, (fun t => (dInt v t : Rat)) = dRat (fun t => (v t : Rat)))
    (scale : ∀ (a : Rat) v, dRat (fun x => a * v x) = fun y => a * dRat v y)
    {r : Nat} (cycles : Fin r → α → Rat) (classes : IndependentRationalCycles dRat cycles) :
    ∃ v : Fin r → α → Int, IndependentCycleRepresentatives dInt v := by
  classical
  let den (i : Fin r) : Rat := (clear_denominators basis complete (cycles i)).choose
  have witness (i : Fin r) : den i ≠ 0 ∧ ∃ w : α → Int, (fun t => (w t : Rat)) = fun t => den i * cycles i t :=
    (clear_denominators basis complete (cycles i)).choose_spec
  let v (i : Fin r) := (witness i).2.choose
  have liftEq (i : Fin r) : (fun t => (v i t : Rat)) = fun t => den i * cycles i t := (witness i).2.choose_spec
  refine ⟨v, ?_, ?_⟩
  · intro i
    have scaled := congrArg dRat (liftEq i)
    rw [← compatible, scale, classes.1 i] at scaled
    funext t
    apply Rat.intCast_inj.mp
    simpa using congrFun scaled t
  · intro c w relation
    let cQ (i : Fin r) : Rat := (c i : Rat) * den i
    have converted : (fun t => (integralCombination v c t : Rat)) = rationalCombination cycles cQ := by
      funext t
      unfold integralCombination rationalCombination
      rw [sum_intCast]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [Rat.intCast_mul]
      have lifted := congrFun (liftEq i) t
      change (v i t : Rat) = den i * cycles i t at lifted
      rw [lifted, ← Rat.mul_assoc]
    have qBoundary := congrArg (fun w : α → Int => fun t => (w t : Rat)) relation
    rw [compatible, converted] at qBoundary
    have zero := classes.2 cQ (fun t => (w t : Rat)) qBoundary
    funext i
    have eq := congrFun zero i
    change (c i : Rat) * den i = 0 at eq
    exact Rat.intCast_inj.mp ((Rat.mul_eq_zero.mp eq).resolve_right (witness i).1)

end Jones.Khovanov.IntegralRank

namespace Jones.Khovanov.UnreducedCube

open IntegralRank (sum_intCast)

variable {n : Nat} {word : BraidWord n}

def rationalize (v : State word → Int) : State word → Rat := fun s => (v s : Rat)

def rationalDifferential (v : State word → Rat) : State word → Rat :=
  fun t => ((states word).map fun s => v s * (signedCoefficient s t : Rat)).sum

theorem rationalize_signedDifferential (v : State word → Int) :
    rationalize (signedDifferential v) = rationalDifferential (rationalize v) := by
  funext t
  simp only [rationalize, signedDifferential, rationalDifferential, sum_intCast, Rat.intCast_mul]

private theorem sum_rat_scale (l : List α) (a : Rat) (f : α → Rat) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, Rat.mul_add, ih]

theorem rationalDifferential_scale (a : Rat) (v : State word → Rat) :
    rationalDifferential (fun s => a * v s) = fun t => a * rationalDifferential v t := by
  funext t
  simp only [rationalDifferential, Rat.mul_assoc, sum_rat_scale]

theorem rationalDifferential_square (v : State word → Rat) :
    rationalDifferential (rationalDifferential v) = fun _ => 0 := by
  obtain ⟨a, nonzero, w, liftEq⟩ := IntegralRank.clear_denominators (states word) mem_states v
  have scaled := congrArg (rationalDifferential ∘ rationalDifferential) liftEq
  change rationalDifferential (rationalDifferential (rationalize w)) =
    rationalDifferential (rationalDifferential (fun t => a * v t)) at scaled
  rw [← rationalize_signedDifferential, ← rationalize_signedDifferential, signedDifferential_square,
    rationalDifferential_scale, rationalDifferential_scale] at scaled
  funext t
  have eq := congrFun scaled t
  change 0 = a * rationalDifferential (rationalDifferential v) t at eq
  exact (Rat.mul_eq_zero.mp eq.symm).resolve_left nonzero

abbrev rationalCombination {r : Nat} (cycles : Fin r → State word → Rat) (c : Fin r → Rat) :=
  IntegralRank.rationalCombination cycles c

abbrev IndependentRationalCycles (word : BraidWord n) {r : Nat} (cycles : Fin r → State word → Rat) :=
  IntegralRank.IndependentRationalCycles rationalDifferential cycles

theorem independentCycles_of_rational {r : Nat} (cycles : Fin r → State word → Rat)
    (classes : IndependentRationalCycles word cycles) :
    ∃ v : Fin r → State word → Int, IndependentCycleRepresentatives word v :=
  IntegralRank.independentCycles_of_rational (states word) mem_states signedDifferential rationalDifferential
    rationalize_signedDifferential rationalDifferential_scale cycles classes

end Jones.Khovanov.UnreducedCube

namespace Jones.Khovanov.Reduction

/-- A nonzero first reduced differential forces a rank deficit of at
least two in the rational unreduced homology. -/
theorem rational_rank_deficit_of_firstDifferential (b : Braid) (h : (ofBraid b).differential.Homology)
    (nonzero : BarNatanConjugation.firstDifferential h ≠ (ofBraid b).differential.zeroClass)
    {r : Nat} (cycles : Fin r → UnreducedCube.State b.word → Rat)
    (classes : UnreducedCube.IndependentRationalCycles b.word cycles) :
    r + 2 ≤ 2 * (homologyDegrees b).length := by
  obtain ⟨z, bocksteinNonzero⟩ := UnreducedCube.bockstein_nonzero_of_firstDifferential h nonzero
  obtain ⟨integral, independent⟩ := UnreducedCube.independentCycles_of_rational cycles classes
  exact rational_rank_deficit_of_bockstein b z bocksteinNonzero integral independent

/-- An accepted reduced first differential forces a rank deficit of at
least two in the rational unreduced homology. -/
theorem rational_rank_deficit_of_checkFirstDifferential_of_rational_cycles (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true)
    {r : Nat} (cycles : Fin r → UnreducedCube.State b.word → Rat)
    (classes : UnreducedCube.IndependentRationalCycles b.word cycles) :
    r + 2 ≤ 2 * (homologyDegrees b).length := by
  obtain ⟨h, _, nonzero⟩ := checkFirstDifferential_sound b degree source target dual accepted
  exact rational_rank_deficit_of_firstDifferential b h nonzero cycles classes

theorem rank_ne_five_of_checkFirstDifferential_of_rational_cycles (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true)
    (cycles : Fin 10 → UnreducedCube.State b.word → Rat)
    (classes : UnreducedCube.IndependentRationalCycles b.word cycles) :
    (homologyDegrees b).length ≠ 5 := by
  have deficit := rational_rank_deficit_of_checkFirstDifferential_of_rational_cycles b degree source target dual
    accepted cycles classes
  omega

end Jones.Khovanov.Reduction
