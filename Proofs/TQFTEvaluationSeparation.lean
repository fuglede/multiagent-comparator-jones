import Proofs.JonesCoefficientSupport

/-!
# Exact evaluation separates bounded Jones polynomials

The algebra is characteristic-zero interpolation after clearing the
lowest Laurent exponent. The comparison with BHMV color-one evaluations
and the choice of levels are documented in the task notes.
-/

namespace Jones.Evaluation

open Lean.Grind

section Polynomial

variable {F : Type u} [Field F]

/-- Evaluate coefficients listed from lowest to highest by Horner's rule. -/
def horner (x : F) : List F → F
  | [] => 0
  | c :: cs => c + x * horner x cs

private def quotientAt (a : F) : List F → List F
  | [] => []
  | _ :: [] => []
  | _ :: c :: cs => horner a (c :: cs) :: quotientAt a (c :: cs)

private theorem quotientAt_length (a : F) (cs : List F) :
    (quotientAt a cs).length = cs.length - 1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [quotientAt, List.length_cons] at ih ⊢
      omega

private theorem horner_quotientAt_cons (a x c : F) (cs : List F) :
    horner x (quotientAt a (c :: cs)) = horner a cs + x * horner x (quotientAt a cs) := by
  cases cs <;> simp [quotientAt, horner] <;> grind

private theorem horner_sub (a x : F) (cs : List F) :
    horner x cs - horner a cs = (x - a) * horner x (quotientAt a cs) := by
  induction cs with
  | nil => simp [horner, quotientAt]; grind
  | cons c cs ih =>
    rw [horner_quotientAt_cons]
    simp only [horner]
    calc
      _ = (x - a) * horner a cs + x * (horner x cs - horner a cs) := by grind
      _ = _ := by rw [ih]; grind

private theorem zeros_of_root_and_quotient (a : F) (cs : List F)
    (root : horner a cs = 0) (zeros : ∀ c ∈ quotientAt a cs, c = 0) :
    ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have rootTail : horner a cs = 0 := by
      cases cs with
      | nil => rfl
      | cons d ds => exact zeros _ (by simp [quotientAt])
    have zerosTail : ∀ d ∈ quotientAt a cs, d = 0 := by
      intro d hd
      cases cs with
      | nil => simp [quotientAt] at hd
      | cons k ks => exact zeros d (by simp [quotientAt, hd])
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp [horner, rootTail] at root
      grind
    · exact ih rootTail zerosTail d hd

/-- At least as many distinct samples as coefficients force a polynomial
vanishing at every sample to have zero coefficients. Trailing zero
coefficients are allowed. -/
theorem coefficients_zero_of_roots (samples cs : List F)
    (distinct : samples.Nodup) (count : cs.length ≤ samples.length)
    (roots : ∀ x ∈ samples, horner x cs = 0) : ∀ c ∈ cs, c = 0 := by
  induction samples generalizing cs with
  | nil =>
    have empty : cs = [] := by simpa using count
    simp [empty]
  | cons a samples ih =>
    have ha := roots a (by simp)
    obtain ⟨notMem, tailDistinct⟩ := List.nodup_cons.mp distinct
    apply zeros_of_root_and_quotient a cs ha
    apply ih _ tailDistinct
    · rw [quotientAt_length]
      simpa using Nat.sub_le_of_le_add count
    · intro x hx
      have hxa : x ≠ a := fun h => notMem (h ▸ hx)
      have hx0 := roots x (by simp [hx])
      have hq := horner_sub a x cs
      rw [ha, hx0] at hq
      have hprod : (x - a) * horner x (quotientAt a cs) = 0 := by grind
      have hfac : x - a ≠ 0 := by grind
      exact (Field.of_mul_eq_zero hprod).resolve_left hfac

end Polynomial

section Laurent

variable {F : Type u} [Field F]

attribute [local instance] Ring.intCast

private def window (p : Int → Int) (lo : Int) : Nat → List Int
  | 0 => []
  | n + 1 => p lo :: window p (lo + 1) n

private theorem window_length (p : Int → Int) (lo : Int) (len : Nat) :
    (window p lo len).length = len := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih => simp [window, ih]

private theorem mem_window (p : Int → Int) (lo e : Int) (len : Nat)
    (hlo : lo ≤ e) (hhi : e < lo + len) :
    p e ∈ window p lo len := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    by_cases h : e = lo
    · simp [window, h]
    · exact List.mem_cons_of_mem _ (ih _ (by omega) (by omega))

/-- Evaluate a finite Laurent window starting at the exponent `lo`. -/
def laurentValue (x : F) (p : Int → Int) (lo : Int) : Nat → F
  | 0 => 0
  | len + 1 => Int.cast (R := F) (p lo) * x ^ lo + laurentValue x p (lo + 1) len

private theorem laurentValue_factor (x : F) (hx : x ≠ 0) (p : Int → Int) (lo : Int) (len : Nat) :
    laurentValue x p lo len =
      x ^ lo * horner x ((window p lo len).map (Int.cast (R := F))) := by
  induction len generalizing lo with
  | zero => simp [laurentValue, window, horner]; grind
  | succ len ih =>
    rw [laurentValue, ih, Field.zpow_add_one hx]
    simp only [window, List.map_cons, horner]
    grind

private theorem laurentValue_sub (x : F) (p q : Int → Int) (lo : Int) (len : Nat) :
    laurentValue x (fun e => p e - q e) lo len = laurentValue x p lo len - laurentValue x q lo len := by
  induction len generalizing lo with
  | zero => simp [laurentValue]; grind
  | succ len ih => simp only [laurentValue, ih, Ring.intCast_sub]; grind

private theorem laurentValue_one (x : F) (lo : Int) (len : Nat) :
    laurentValue x oneCoefficient lo len =
      if lo ≤ 0 ∧ 0 < lo + len then 1 else 0 := by
  induction len generalizing lo with
  | zero =>
    have h : ¬ (lo ≤ 0 ∧ 0 < lo + ((0 : Nat) : Int)) := by omega
    simp only [laurentValue, h, ↓reduceIte]
  | succ len ih =>
    rw [laurentValue, ih]
    by_cases h : lo = 0
    · subst lo
      simp [oneCoefficient, Ring.intCast_one, Field.zpow_zero, Semiring.one_mul,
        AddCommMonoid.add_zero]
    · have htest : lo + 1 ≤ 0 ∧ 0 < lo + 1 + (len : Int) ↔
          lo ≤ 0 ∧ 0 < lo + (Nat.succ len : Nat) := by omega
      simp [oneCoefficient, h, htest, Ring.intCast_zero, Semiring.zero_mul,
        AddCommMonoid.zero_add]

private theorem zpow_ne_zero (a : F) (ha : a ≠ 0) (n : Int) : a ^ n ≠ 0 := by
  intro hn
  have h := Field.zpow_add ha n (-n)
  rw [Int.add_neg_eq_sub, Int.sub_self, Field.zpow_zero, hn, Semiring.zero_mul] at h
  exact Field.zero_ne_one h.symm

/-- A common Laurent interval and sufficiently many distinct nonzero
samples certify equality of two integer coefficient functions. -/
theorem eq_of_laurent_samples (p q : Int → Int) (lo hi : Int) (samples : List F)
    (integerCast : Function.Injective (Int.cast (R := F)))
    (distinct : samples.Nodup) (nonzero : ∀ x ∈ samples, x ≠ 0)
    (count : (hi - lo + 1).toNat ≤ samples.length)
    (outside : ∀ e : Int, e < lo ∨ hi < e → p e = q e)
    (values : ∀ x ∈ samples, laurentValue x p lo (hi - lo + 1).toNat =
      laurentValue x q lo (hi - lo + 1).toNat) :
    p = q := by
  let difference (e : Int) := p e - q e
  let len := (hi - lo + 1).toNat
  have hs : ∀ x ∈ samples, horner x ((window difference lo len).map (Int.cast (R := F))) = 0 := by
    intro x hx
    have hprod : x ^ lo * horner x ((window difference lo len).map (Int.cast (R := F))) = 0 := by
      rw [← laurentValue_factor x (nonzero x hx), laurentValue_sub, values x hx]
      grind
    exact (Field.of_mul_eq_zero hprod).resolve_left (zpow_ne_zero x (nonzero x hx) lo)
  have hc : ((window difference lo len).map (Int.cast (R := F))).length ≤ samples.length := by
    rw [List.length_map, window_length]
    exact count
  have hz := coefficients_zero_of_roots samples _ distinct hc hs
  funext e
  by_cases h : lo ≤ e ∧ e ≤ hi
  · have hm := mem_window difference lo e len h.1 (by dsimp [len]; omega)
    have hcast : Int.cast (R := F) (difference e) = 0 :=
      hz _ (List.mem_map_of_mem hm)
    have hd : difference e = 0 := integerCast (by simpa only [Ring.intCast_zero] using hcast)
    exact Int.sub_eq_zero.mp hd
  · exact outside e (by omega)

open CoefficientSupport

/-- Evaluate the repository's exact Jones coefficients on their certified interval. -/
def jonesValue (b : Braid) (x : F) : F :=
  let (lo, hi) := exponentInterval b
  laurentValue x (jonesCoefficient b) lo (hi - lo + 1).toNat

/-- A bounded number of exact evaluations suffices to decide the full unit
Jones condition, once the sampling points are nonzero and pairwise distinct. -/
theorem jonesCoefficient_eq_one_iff_samples (b : Braid) (samples : List F)
    (integerCast : Function.Injective (Int.cast (R := F)))
    (distinct : samples.Nodup) (nonzero : ∀ x ∈ samples, x ≠ 0)
    (count : ((exponentInterval b).2 - (exponentInterval b).1 + 1).toNat ≤ samples.length) :
    jonesCoefficient b = oneCoefficient ↔ ∀ x ∈ samples, jonesValue b x = 1 := by
  let lo := (exponentInterval b).1
  let hi := (exponentInterval b).2
  obtain ⟨hl, hh⟩ : lo ≤ 0 ∧ 0 ≤ hi := exponentInterval_has_zero b
  have unit (x : F) : laurentValue x oneCoefficient lo (hi - lo + 1).toNat = 1 := by
    rw [laurentValue_one]
    have h : lo ≤ 0 ∧ 0 < lo + ((hi - lo + 1).toNat : Int) := by omega
    exact ite_eq_left h
  constructor
  · intro h x _
    change laurentValue x (jonesCoefficient b) lo (hi - lo + 1).toNat = 1
    rw [h, unit]
  · intro equal
    apply eq_of_laurent_samples (F := F) (lo := lo) (hi := hi) _ _ samples
      integerCast distinct nonzero count
    · intro e he
      rw [jonesCoefficient_outside b e he]
      have h : e ≠ 0 := by omega
      simp [oneCoefficient, h]
    · intro x hx
      rw [unit]
      exact equal x hx

end Laurent

section Levels

variable {F : Type u} [Field F]

attribute [local instance] Ring.intCast

/-- The order data for the complex root chosen at a level, abstracted to
a field. Positive smaller powers avoid one. -/
structure ExactOrder (x : F) (order : Nat) : Prop where
  positive : 0 < order
  power_eq_one : x ^ order = 1
  smaller : ∀ k : Nat, 0 < k → k < order → x ^ k ≠ 1

private theorem ExactOrder.unique {x : F} {m n : Nat} (hm : ExactOrder x m) (hn : ExactOrder x n) :
    m = n := by
  by_cases lt : m < n
  · exact False.elim (hn.smaller m hm.positive lt hm.power_eq_one)
  · by_cases gt : n < m
    · exact False.elim (hm.smaller n hn.positive gt hn.power_eq_one)
    · omega

private theorem ExactOrder.ne_zero {x : F} {order : Nat} (h : ExactOrder x order) : x ≠ 0 := by
  intro hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.positive)
  have hh := h.power_eq_one
  rw [Semiring.pow_succ, hx, Semiring.mul_zero] at hh
  exact Field.zero_ne_one hh

/-- At BHMV even parameters `p = 2r` with `r ≥ 3`, the dimension of
the fundamental color is nonzero. -/
theorem fundamentalDimension_ne_zero (a : F) (r : Nat) (hr : 3 ≤ r)
    (primitive : ExactOrder a (4 * r)) :
    -a ^ (2 : Int) - a ^ (-2 : Int) ≠ 0 := by
  intro h
  have ha := primitive.ne_zero
  have h4 : a ^ (4 : Int) = a ^ (2 : Int) * a ^ (2 : Int) := Field.zpow_add ha 2 2
  have hinv : (1 : F) = a ^ (2 : Int) * a ^ (-2 : Int) := by
    have hh := Field.zpow_add ha 2 (-2)
    rwa [show (2 : Int) + -2 = 0 by decide, Field.zpow_zero] at hh
  have prod := congrArg (fun v => a ^ (2 : Int) * v) h
  have hneg : a ^ (4 : Int) = -1 := by grind
  have square : a ^ (8 : Int) = a ^ (4 : Int) * a ^ (4 : Int) := Field.zpow_add ha 4 4
  rw [hneg] at square
  have h8 : a ^ (8 : Nat) = 1 := by
    rw [← Field.zpow_natCast]
    grind
  exact primitive.smaller 8 (by decide) (by omega) h8

/-- The quantum-integer denominator is nonzero at the same levels. -/
theorem quantumDenominator_ne_zero (a : F) (r : Nat) (hr : 3 ≤ r)
    (primitive : ExactOrder a (4 * r)) :
    a ^ (2 : Int) - a ^ (-2 : Int) ≠ 0 := by
  intro h
  have ha := primitive.ne_zero
  have he : a ^ (2 : Int) = a ^ (-2 : Int) := by grind
  have hh := Field.zpow_add ha 2 2
  have hinv := Field.zpow_add ha 2 (-2)
  rw [show (2 : Int) + -2 = 0 by decide, Field.zpow_zero] at hinv
  have h4 : a ^ (4 : Nat) = 1 := by
    rw [← Field.zpow_natCast]
    change a ^ (4 : Int) = 1
    change a ^ (4 : Int) = _ at hh
    calc
      _ = a ^ (2 : Int) * a ^ (2 : Int) := hh
      _ = a ^ (2 : Int) * a ^ (-2 : Int) := congrArg (fun z => a ^ (2 : Int) * z) he
      _ = _ := hinv.symm
  exact primitive.smaller 4 (by decide) (by omega) h4

open CoefficientSupport

/-- An exact primitive point of order `4r` at each distinct level gives
a distinct set of allowable sampling points. Here `jonesValue` is the
Jones-normalized color-one evaluation. -/
theorem jonesCoefficient_eq_one_iff_level_samples (b : Braid) (levels : List Nat)
    (a : Nat → F) (integerCast : Function.Injective (Int.cast (R := F)))
    (distinct : levels.Nodup) (primitive : ∀ r ∈ levels, ExactOrder (a r) (4 * r))
    (count : ((exponentInterval b).2 - (exponentInterval b).1 + 1).toNat ≤ levels.length) :
    jonesCoefficient b = oneCoefficient ↔ ∀ r ∈ levels, jonesValue b (a r) = 1 := by
  have hdist : (levels.map a).Nodup := by
    clear count
    induction levels with
    | nil => simp
    | cons r rs ih =>
      obtain ⟨notMem, tailDistinct⟩ := List.nodup_cons.mp distinct
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih tailDistinct (fun s hs => primitive s (by simp [hs]))⟩
      rintro ⟨s, hs, hEq⟩
      have hR := primitive r (by simp)
      have hS := primitive s (by simp [hs])
      rw [hEq] at hS
      have h := hR.unique hS
      exact notMem (by simpa [show s = r by omega] using hs)
  have hzero : ∀ x ∈ levels.map a, x ≠ 0 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact (primitive r hr).ne_zero
  simpa only [List.forall_mem_map] using
    jonesCoefficient_eq_one_iff_samples b (levels.map a) integerCast hdist hzero
      (by simpa only [List.length_map] using count)

/-- Multiply the unknot-normalized Jones value by the unknot dimension and
the positive curl scalar to the framing power. -/
def framedUnknotValue (a : F) (framing : Int) : F :=
  (-a ^ (2 : Int) - a ^ (-2 : Int)) * (-(a ^ (3 : Int))) ^ framing

private theorem framedUnknotValue_ne_zero (a : F) (r : Nat) (hr : 3 ≤ r)
    (primitive : ExactOrder a (4 * r)) (framing : Int) :
    framedUnknotValue a framing ≠ 0 := by
  intro h
  have ha := primitive.ne_zero
  have hc : -(a ^ (3 : Int)) ≠ 0 := by
    have hz := zpow_ne_zero a ha 3
    grind
  unfold framedUnknotValue at h
  exact zpow_ne_zero (-(a ^ (3 : Int))) hc framing
    ((Field.of_mul_eq_zero h).resolve_left (fundamentalDimension_ne_zero a r hr primitive))

/-- Raw color-one samples in a fixed vacuum normalization can be compared
directly to the framed unknot with the matching framing. The hypothesis
`bracketBridge` expresses the BHMV comparison with the normalized Jones
evaluation on `S³`. -/
theorem jonesCoefficient_eq_one_iff_framed_samples (b : Braid) (levels : List Nat)
    (a raw : Nat → F) (framing : Int)
    (integerCast : Function.Injective (Int.cast (R := F)))
    (distinct : levels.Nodup) (admissible : ∀ r ∈ levels, 3 ≤ r)
    (primitive : ∀ r ∈ levels, ExactOrder (a r) (4 * r))
    (count : ((exponentInterval b).2 - (exponentInterval b).1 + 1).toNat ≤ levels.length)
    (bracketBridge : ∀ r ∈ levels, raw r = framedUnknotValue (a r) framing * jonesValue b (a r)) :
    jonesCoefficient b = oneCoefficient ↔
      ∀ r ∈ levels, raw r = framedUnknotValue (a r) framing := by
  rw [jonesCoefficient_eq_one_iff_level_samples b levels a integerCast distinct primitive count]
  constructor
  · intro jones r hr
    rw [bracketBridge r hr, jones r hr, Semiring.mul_one]
  · intro br r hr
    have h := (bracketBridge r hr).symm.trans (br r hr)
    have hfactor := framedUnknotValue_ne_zero (a r) r (admissible r hr) (primitive r hr) framing
    have hprod : framedUnknotValue (a r) framing * (jonesValue b (a r) - 1) = 0 := by grind
    have hzero := (Field.of_mul_eq_zero hprod).resolve_left hfactor
    grind

private theorem dvd_prod_of_mem {r : Nat} {levels : List Nat} (hr : r ∈ levels) :
    r ∣ levels.prod := by
  induction levels with
  | nil => simp at hr
  | cons s levels ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.dvd_mul_right _ _
    · rw [Nat.mul_comm]
      exact Nat.dvd_mul_right_of_dvd (ih hr) _

/-- Without an exponent bound a finite set of levels also agrees with the
unit on a positive-degree monomial in `A⁴`. -/
theorem exists_nonconstant_monomial_eq_one_at_levels (levels : List Nat) (a : Nat → F)
    (primitive : ∀ r ∈ levels, ExactOrder (a r) (4 * r)) :
    ∃ e : Nat, 0 < e ∧ e % 4 = 0 ∧ ∀ r ∈ levels, a r ^ e = 1 := by
  have prodPositive : 0 < levels.prod := List.prod_pos_iff_forall_pos_nat.mpr fun r hr => by
    have := (primitive r hr).positive
    omega
  refine ⟨4 * levels.prod, by omega, by omega, ?_⟩
  intro r hr
  obtain ⟨k, hk⟩ := dvd_prod_of_mem hr
  rw [hk, ← Nat.mul_assoc]
  clear hk
  have order := (primitive r hr).power_eq_one
  induction k with
  | zero => simp [Semiring.pow_zero]
  | succ k ih => rw [Nat.mul_succ, Semiring.pow_add, ih, order, Semiring.mul_one]

end Levels

end Jones.Evaluation
