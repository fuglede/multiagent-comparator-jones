import Proofs.SparseLaurentEvaluation
import Proofs.TQFTEvaluationSeparation

/-!
# Exact interpolation on a rational geometric progression

The sample bound counts supported exponents, even when the constant
coefficient lies outside the interval containing the other exponents.
-/

namespace Jones.GeometricEvaluation

private def moment (terms : List (Rat × Rat)) (j : Nat) : Rat :=
  (terms.map fun (base, coeff) => coeff * base ^ j).sum

private def eliminate (base : Rat) (terms : List (Rat × Rat)) : List (Rat × Rat) :=
  terms.map fun (x, coeff) => (x, coeff * (x-base))

private theorem moment_eliminate (a : Rat) (terms : List (Rat × Rat)) (j : Nat) :
    moment (eliminate a terms) j = moment terms (j+1) - a * moment terms j := by
  induction terms with
  | nil => simp [moment,eliminate,Rat.sub_self]
  | cons head terms ih =>
    obtain ⟨x,c⟩ := head
    change c*(x-a)*x^j + moment (eliminate a terms) j =
      (c*x^(j+1) + moment terms (j+1)) - a * (c*x^j + moment terms j)
    rw [ih,Rat.pow_succ]
    grind

private theorem zero_moment (terms : List (Rat × Rat)) (j : Nat)
    (zero : ∀ t ∈ terms, t.2 = 0) : moment terms j = 0 := by
  induction terms with
  | nil => rfl
  | cons term tail ih =>
    change term.2 * term.1^j + moment tail j = 0
    rw [zero term (by simp), ih (fun t ht => zero t (by simp [ht]))]
    simp only [Rat.zero_mul,Rat.add_zero]

private theorem coefficients_zero (terms : List (Rat × Rat))
    (distinct : (terms.map Prod.fst).Nodup)
    (samples : ∀ j < terms.length, moment terms j = 0) :
    ∀ t ∈ terms, t.2 = 0 := by
  cases terms with
  | nil => simp
  | cons head tail =>
    obtain ⟨a,c⟩ := head
    obtain ⟨notMem, distinctTail⟩ := List.nodup_cons.mp distinct
    have elimDistinct : ((eliminate a tail).map Prod.fst).Nodup := by
      simpa [eliminate,List.map_map,Function.comp_def] using distinctTail
    have elimSamples (j : Nat) (hj : j < (eliminate a tail).length) :
        moment (eliminate a tail) j = 0 := by
      have lower := samples j (by
        simp only [eliminate,List.length_map,List.length_cons] at hj ⊢
        omega)
      have upper := samples (j+1) (by
        simpa [eliminate] using hj)
      have lower' : c*a^j + moment tail j = 0 := lower
      have upper' : c*a^(j+1) + moment tail (j+1) = 0 := upper
      rw [moment_eliminate, Rat.pow_succ] at *
      grind
    have tailZero (v : Rat × Rat) (member : v ∈ tail) : v.2 = 0 := by
      obtain ⟨x,y⟩ := v
      have present : (x,y*(x-a)) ∈ eliminate a tail :=
        List.mem_map_of_mem (f := fun (z,k) => (z,k*(z-a))) member
      have hz := coefficients_zero (eliminate a tail) elimDistinct elimSamples
        (x,y*(x-a)) present
      have keyMem : x ∈ tail.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) member
      have apart : x ≠ a := fun e => notMem (e ▸ keyMem)
      exact Rat.mul_eq_zero.mp hz |>.resolve_right (by grind)
    intro term member
    rcases List.mem_cons.mp member with rfl | member
    · have h := samples 0 (by simp)
      change c*a^0 + moment tail 0 = 0 at h
      simpa [zero_moment _ _ tailZero, Rat.add_zero] using h
    · exact tailZero term member
termination_by terms.length
decreasing_by simp_all [eliminate]

theorem zpow_mul_exp {base : Rat} (nonzero : base ≠ 0) (n m : Int) :
    (base^n)^m = base^(n*m) := by
  have nat (k : Nat) : (base^n)^k = base^(n*(k : Int)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Rat.pow_succ, ih, Int.natCast_succ, Int.mul_add, Int.mul_one,
        Rat.zpow_add nonzero]
  cases m with
  | ofNat k => exact nat k
  | negSucc k =>
    simp only [Int.negSucc_eq, Int.mul_neg, Rat.zpow_neg, ← Int.natCast_succ, Rat.zpow_natCast]
    rw [nat]

private theorem pow_ge_one {base : Rat} (greater : 1 < base) (n : Nat) :
    1 ≤ base^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have h := Rat.mul_lt_mul_of_pos_left greater
      (Rat.pow_pos (n := n) (by grind : 0 < base))
    grind

private theorem zpow_injective {base : Rat} (greater : 1 < base) :
    Function.Injective fun (e : Int) => base^e := by
  have positive : 0 < base := by grind
  have strict {i j : Int} (order : i < j) : base^i < base^j := by
    obtain ⟨k,hk⟩ : ∃ k : Nat, j = i + ((k+1 : Nat) : Int) := ⟨(j-i-1).toNat, by omega⟩
    rw [hk, Rat.zpow_add (Rat.ne_of_gt positive), Rat.zpow_natCast]
    have bigger : 1 < base^(k+1) := by
      rw [Rat.pow_succ]
      have h := Rat.mul_lt_mul_of_pos_left greater (Rat.pow_pos (n := k) positive)
      have le := pow_ge_one greater k
      grind
    simpa using Rat.mul_lt_mul_of_pos_left bigger (Rat.zpow_pos (n := i) positive)
  intro i j equality
  rcases Int.lt_trichotomy i j with h | h | h
  · exact (Rat.ne_of_lt (strict h) equality).elim
  · exact h
  · exact (Rat.ne_of_lt (strict h) equality.symm).elim

/-- Evaluate a rational Laurent polynomial on its listed exponent set. -/
def evaluate (exponents : List Int) (coeff : Int → Rat) (x : Rat) : Rat :=
  (exponents.map fun e => coeff e * x^e).sum

/-- A Laurent polynomial with distinct exponents vanishes coefficient by
coefficient if it vanishes on a geometric progression with at least as
many samples as listed exponents. -/
theorem coefficients_zero_of_geometric_samples (exponents : List Int) (coeff : Int → Rat)
    (distinct : exponents.Nodup) {base : Rat} (greater : 1 < base) (start : Int)
    (samples : ∀ j : Nat, j < exponents.length → evaluate exponents coeff (base^(start+j)) = 0) :
    ∀ e ∈ exponents, coeff e = 0 := by
  have positive : 0 < base := by grind
  let term (e : Int) : Rat × Rat := (base^e, coeff e * base^(start*e))
  let terms := exponents.map term
  have bases : (terms.map Prod.fst).Nodup := by
    change (exponents.map term |>.map Prod.fst).Nodup
    rw [List.map_map]
    exact distinct.map _ (fun _ _ apart eq => apart (zpow_injective greater eq))
  have compareValue (j : Nat) : moment terms j = evaluate exponents coeff (base^(start+j)) := by
    unfold moment evaluate terms
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e _
    change coeff e * base^(start*e) * (base^e)^j = coeff e * (base^(start+j))^e
    rw [zpow_mul_exp (Rat.ne_of_gt positive) (start+j) e,
      Int.add_mul, Rat.zpow_add (Rat.ne_of_gt positive), Int.mul_comm (j : Int) e,
      ← zpow_mul_exp (Rat.ne_of_gt positive) e (j : Int), Rat.zpow_natCast]
    exact Rat.mul_assoc ..
  intro e he
  have zeros := coefficients_zero terms bases (fun j hj => by
    rw [compareValue]
    exact samples j (by simpa [terms] using hj))
  have prod : coeff e * base^(start*e) = 0 :=
    zeros (term e) (List.mem_map_of_mem he)
  exact (Rat.mul_eq_zero.mp prod).resolve_right (Rat.ne_of_gt (Rat.zpow_pos positive))

private theorem evaluate_sub (exponents : List Int) (f g : Int → Rat) (x : Rat) :
    evaluate exponents (fun e => f e - g e) x =
      evaluate exponents f x - evaluate exponents g x := by
  induction exponents with
  | nil => simp [evaluate,Rat.sub_self]
  | cons e tail ih =>
    change (f e - g e)*x^e + evaluate tail (fun e => f e - g e) x =
      (f e*x^e + evaluate tail f x) - (g e*x^e + evaluate tail g x)
    rw [ih]
    grind

private theorem evaluate_indicator_zero (exponents : List Int) (distinct : exponents.Nodup)
    (present : 0 ∈ exponents) (x : Rat) :
    evaluate exponents (fun e => if e = 0 then 1 else 0) x = 1 := by
  have onKeys := SparseLaurent.evaluate_on_keys x [(0,1)] exponents distinct
    (fun t ht => by obtain rfl := List.mem_singleton.mp ht; exact present)
  have coeff (e : Int) : (SparseLaurent.coefficient [(0,1)] e : Rat) =
      if e = 0 then 1 else 0 := by
    by_cases h : e = 0 <;> simp [SparseLaurent.coefficient,h]
  simpa [SparseLaurent.evaluate,evaluate,coeff,Rat.add_zero] using onKeys.symm

/-- A geometric sample count one larger than the listed support
certifies the whole coefficient function when the samples equal one. -/
theorem coefficients_eq_one_of_geometric_samples (exponents : List Int) (coeff : Int → Rat)
    (distinct : exponents.Nodup)
    {base : Rat} (greater : 1 < base) (start : Int)
    (samples : ∀ j : Nat, j < exponents.length+1 → evaluate exponents coeff (base^(start+j)) = 1)
    (e : Int) :
    (if e ∈ exponents then coeff e else 0) = (if e = 0 then 1 else 0) := by
  let augmented := if 0 ∈ exponents then exponents else 0 :: exponents
  let padded (e : Int) : Rat := if e ∈ exponents then coeff e else 0
  let constant (e : Int) : Rat := if e = 0 then 1 else 0
  have extended : augmented.Nodup ∧ 0 ∈ augmented ∧ augmented.length ≤ exponents.length+1 := by
    by_cases present : 0 ∈ exponents
    · simp [augmented,present,distinct]
    · simp [augmented,present,distinct]
  have retain (t : Rat) : evaluate exponents padded t = evaluate exponents coeff t := by
    unfold evaluate
    apply congrArg List.sum
    apply List.map_congr_left
    intro e member
    simp [padded,member]
  have padding (t : Rat) : evaluate augmented padded t = evaluate exponents coeff t := by
    by_cases present : 0 ∈ exponents
    · simpa [augmented,present] using retain t
    · simp [augmented,present,evaluate,padded,Rat.zero_add]
      exact retain t
  have diff (t : Rat) :
      evaluate augmented (fun e => padded e - constant e) t = evaluate exponents coeff t - 1 := by
    rw [evaluate_sub,padding,evaluate_indicator_zero _ extended.1 extended.2.1]
  have zero := coefficients_zero_of_geometric_samples augmented
    (fun e => padded e - constant e) extended.1 greater start
    (fun j hj => by rw [diff, samples j (by have := extended.2.2; omega), Rat.sub_self])
  by_cases present : e ∈ augmented
  · have eq := zero e present
    change padded e = constant e
    grind
  · have eNonzero : e ≠ 0 := fun h => present (h ▸ extended.2.1)
    have notInOriginal : e ∉ exponents := by
      intro member
      apply present
      unfold augmented
      split <;> simp [member]
    simp [eNonzero,notInOriginal]

private def windowCoefficients (lo : Int) (coeff : Int → Rat) : List Rat :=
  [coeff lo,coeff (lo+1),coeff (lo+2),coeff (lo+3)]

/-- Evaluate a Laurent polynomial in a window of four consecutive exponents. -/
def evaluateFourWindow (lo : Int) (coeff : Int → Rat) (x : Rat) : Rat :=
  x^lo * Evaluation.horner x (windowCoefficients lo coeff)

private def unitCoefficient (e : Int) : Rat := if e = 0 then 1 else 0

private theorem evaluateFourWindow_unit (lo : Int) (window : -3 ≤ lo ∧ lo ≤ 0)
    {x : Rat} (nonzero : x ≠ 0) : evaluateFourWindow lo unitCoefficient x = 1 := by
  have windowCases : lo = -3 ∨ lo = -2 ∨ lo = -1 ∨ lo = 0 := by omega
  have value : Evaluation.horner x (windowCoefficients lo unitCoefficient) = x^(-lo) := by
    rcases windowCases with rfl | rfl | rfl | rfl <;>
      simp [windowCoefficients,unitCoefficient,Evaluation.horner,
        Rat.mul_one,Rat.add_zero,Rat.zero_add]
    · change x*(x*x) = x^(3:Nat)
      simp [Rat.pow_succ,Rat.mul_assoc,Rat.one_mul]
    · change x*x = x^(2:Nat)
      simp [Rat.pow_succ]
  rw [evaluateFourWindow,value, ← Rat.zpow_add nonzero, Int.add_right_neg, Rat.zpow_zero]

private theorem evaluateFourWindow_sub (lo : Int) (f g : Int → Rat) (x : Rat) :
    evaluateFourWindow lo (fun e => f e - g e) x =
      evaluateFourWindow lo f x - evaluateFourWindow lo g x := by
  simp only [evaluateFourWindow,windowCoefficients,Evaluation.horner]
  grind

/-- When a four-term Laurent window contains exponent zero, four
distinct positive specializations equal to one force its value to be
one at every positive parameter. -/
theorem evaluateFourWindow_eq_one_of_samples (lo : Int) (window : -3 ≤ lo ∧ lo ≤ 0)
    (coeff : Int → Rat) (samples : List Rat) (distinct : samples.Nodup)
    (count : 4 ≤ samples.length) (positive : ∀ x ∈ samples, 0 < x)
    (values : ∀ x ∈ samples, evaluateFourWindow lo coeff x = 1)
    {x : Rat} (hx : 0 < x) : evaluateFourWindow lo coeff x = 1 := by
  let diff (e : Int) := coeff e - unitCoefficient e
  let terms := windowCoefficients lo diff
  have roots (t : Rat) (ht : t ∈ samples) : Evaluation.horner t terms = 0 := by
    have factor : t^lo * Evaluation.horner t terms = 0 := by
      change evaluateFourWindow lo (fun e => coeff e - unitCoefficient e) t = 0
      rw [evaluateFourWindow_sub, values t ht, evaluateFourWindow_unit lo window (Rat.ne_of_gt (positive t ht)),
        Rat.sub_self]
    exact (Rat.mul_eq_zero.mp factor).resolve_left (Rat.ne_of_gt (Rat.zpow_pos (positive t ht)))
  have zero := Evaluation.coefficients_zero_of_roots samples terms distinct count roots
  have allZero : terms = [0,0,0,0] := by
    have a := zero (diff lo) (by simp [terms,windowCoefficients])
    have b := zero (diff (lo+1)) (by simp [terms,windowCoefficients])
    have c := zero (diff (lo+2)) (by simp [terms,windowCoefficients])
    have d := zero (diff (lo+3)) (by simp [terms,windowCoefficients])
    simp [terms,windowCoefficients,a,b,c,d]
  have diffZero : evaluateFourWindow lo diff x = 0 := by
    change x^lo * Evaluation.horner x terms = 0
    rw [allZero]
    simp [Evaluation.horner,Rat.add_zero,Rat.mul_zero]
  have eq := evaluateFourWindow_sub lo coeff unitCoefficient x
  change evaluateFourWindow lo diff x = _ at eq
  rw [diffZero,evaluateFourWindow_unit lo window (Rat.ne_of_gt hx)] at eq
  grind

/-- The four Jones and normalization specializations force the unit
polynomial when the four-term Laurent window contains exponent zero. -/
theorem evaluateFourWindow_eq_one_of_specializations (lo : Int) (window : -3 ≤ lo ∧ lo ≤ 0)
    (coeff : Int → Rat) {q : Rat} (greater : 1 < q)
    (specialized : ∀ k ∈ ([-4,-2,2,4] : List Int), evaluateFourWindow lo coeff (q^k) = 1)
    {x : Rat} (hx : 0 < x) : evaluateFourWindow lo coeff x = 1 := by
  let exponents : List Int := [-4,-2,2,4]
  let points := exponents.map fun k => q^k
  have distinct : points.Nodup :=
    (show exponents.Nodup from by decide).map _ (fun _ _ apart eq => apart (zpow_injective greater eq))
  have positive (p : Rat) (hp : p ∈ points) : 0 < p := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
    exact Rat.zpow_pos (by grind)
  have unitAt (p : Rat) (hp : p ∈ points) : evaluateFourWindow lo coeff p = 1 := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    exact specialized k hk
  exact evaluateFourWindow_eq_one_of_samples lo window coeff points distinct
    (by simp [points,exponents]) positive unitAt hx


end Jones.GeometricEvaluation
