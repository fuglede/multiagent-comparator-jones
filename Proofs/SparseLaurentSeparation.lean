import Proofs.SparseLaurentEvaluation
import Proofs.TQFTEvaluationSeparation

/-! Exact rational evaluations separate sparse Laurent coefficient functions. -/

namespace Jones.SparseLaurent

private def exponents (lo : Int) : Nat → List Int
  | 0 => []
  | len + 1 => lo :: exponents (lo + 1) len

private theorem mem_exponents (lo e : Int) (len : Nat) :
    e ∈ exponents lo len ↔ lo ≤ e ∧ e < lo + len := by
  induction len generalizing lo with
  | zero => simp [exponents]
  | succ len ih =>
    simp only [exponents, List.mem_cons, ih]
    omega

private theorem exponents_nodup (lo : Int) (len : Nat) : (exponents lo len).Nodup := by
  induction len generalizing lo with
  | zero => simp [exponents]
  | succ len ih =>
    rw [exponents, List.nodup_cons]
    exact ⟨fun h => by have := (mem_exponents ..).1 h; omega, ih _⟩

private theorem laurentValue_exponents (a : Rat) (p : Int → Int) (lo : Int) (len : Nat) :
    Evaluation.laurentValue a p lo len =
      ((exponents lo len).map fun e => (p e : Rat) * a ^ e).sum := by
  induction len generalizing lo with
  | zero => rfl
  | succ len ih => rw [Evaluation.laurentValue, exponents, List.map_cons, List.sum_cons, ← ih]

private theorem coefficient_eq_zero_of_absent (p : Polynomial) (e : Int)
    (h : e ∉ p.map Prod.fst) : coefficient p e = 0 := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨key, value⟩ := term
    simp only [List.map_cons, List.mem_cons, not_or] at h
    change (if e = key then value else 0) + coefficient p e = 0
    simp [h.1, ih h.2]

/-- The nonzero coefficients have exponents between the supplied bounds. -/
def SupportedIn (p : Polynomial) (lo hi : Int) : Prop :=
  ∀ e : Int, e < lo ∨ hi < e → coefficient p e = 0

private theorem restricted_coefficient (p : Polynomial) (lo hi e : Int) :
    coefficient (p.filter fun term => decide (lo ≤ term.1 ∧ term.1 ≤ hi)) e =
      if lo ≤ e ∧ e ≤ hi then coefficient p e else 0 := by
  induction p with
  | nil => simp [coefficient]
  | cons term p ih =>
    obtain ⟨k, a⟩ := term
    have coeff (p : Polynomial) :
        coefficient ((k, a) :: p) e = (if e = k then a else 0) + coefficient p e := rfl
    by_cases h : lo ≤ k ∧ k ≤ hi
    · have htest : decide (lo ≤ (k, a).1 ∧ (k, a).1 ≤ hi) = true := decide_eq_true h
      simp only [List.filter_cons, htest, ↓reduceIte, coeff, ih]
      by_cases he : e = k
      · subst k
        simp [h]
      · simp [he]
    · have htest : decide (lo ≤ (k, a).1 ∧ (k, a).1 ≤ hi) = false := decide_eq_false h
      simp only [List.filter_cons, htest, Bool.false_eq_true, ↓reduceIte, coeff, ih]
      by_cases he : e = k
      · subst k
        simp only [h, ↓reduceIte]
      · simp [he]


private theorem evaluate_eq_laurentValue (p : Polynomial) (lo hi : Int)
    (support : SupportedIn p lo hi) (a : Rat) :
    evaluate a p = Evaluation.laurentValue a (coefficient p) lo (hi - lo + 1).toNat := by
  let inside : Polynomial := p.filter fun term => decide (lo ≤ term.1 ∧ term.1 ≤ hi)
  have he (e : Int) : coefficient inside e = coefficient p e := by
    change coefficient (p.filter fun term => decide (lo ≤ term.1 ∧ term.1 ≤ hi)) e = coefficient p e
    rw [restricted_coefficient]
    by_cases h : lo ≤ e ∧ e ≤ hi
    · simp [h]
    · simp [h, support e (by omega)]
  rw [evaluate_congr a (fun e => (he e).symm), laurentValue_exponents]
  have h := evaluate_on_keys a inside (exponents lo (hi - lo + 1).toNat) (exponents_nodup ..)
  rw [h]
  · simp only [he]
  · intro term hm
    have bounds : lo ≤ term.1 ∧ term.1 ≤ hi := by
      simpa only [inside, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hm).2
    exact (mem_exponents ..).2 ⟨bounds.1, by omega⟩

/-- Sufficiently many distinct rational samples separate two sparse
Laurent coefficient functions supported in the same interval. -/
theorem coefficient_eq_of_samples (p q : Polynomial) (lo hi : Int) (samples : List Rat)
    (distinct : samples.Nodup) (nonzero : ∀ a ∈ samples, a ≠ 0)
    (count : (hi - lo + 1).toNat ≤ samples.length)
    (hp : SupportedIn p lo hi) (hq : SupportedIn q lo hi)
    (equal : ∀ a ∈ samples, evaluate a p = evaluate a q) :
    coefficient p = coefficient q := by
  apply Evaluation.eq_of_laurent_samples (F := Rat) (lo := lo) (hi := hi) _ _ samples
  · intro a b h
    exact Rat.intCast_inj.mp h
  · exact distinct
  · exact nonzero
  · exact count
  · intro e outside
    rw [hp e outside, hq e outside]
  · intro a ha
    rw [← evaluate_eq_laurentValue _ _ _ hp, ← evaluate_eq_laurentValue _ _ _ hq]
    exact equal _ ha

/-- The positive rational samples `1, …, len`. -/
def integerSamples (len : Nat) : List Rat := (List.range len).map fun n => ((n + 1 : Nat) : Rat)

@[simp] theorem integerSamples_length (len : Nat) : (integerSamples len).length = len := by
  simp [integerSamples]

theorem integerSamples_nodup (len : Nat) : (integerSamples len).Nodup := by
  have nd (ns : List Nat) (hn : ns.Nodup) : (ns.map fun n => ((n + 1 : Nat) : Rat)).Nodup := by
    induction ns with
    | nil => simp
    | cons n ns ih =>
      rw [List.nodup_cons] at hn
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      intro hm
      obtain ⟨m, hm, eq⟩ := List.mem_map.mp hm
      have hmn := Rat.natCast_inj.mp eq
      exact hn.1 (by rwa [show n = m by omega])
  exact nd _ List.nodup_range

theorem integerSamples_nonzero (len : Nat) (a : Rat) (h : a ∈ integerSamples len) : a ≠ 0 := by
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp h
  exact fun he => by
    have := Rat.natCast_inj.mp (show ((n + 1 : Nat) : Rat) = ((0 : Nat) : Rat) from he)
    omega

/-- Positive rational evaluations determine the Laurent coefficients. -/
theorem coefficient_eq_of_positive_evaluations (p q : Polynomial)
    (equal : ∀ a : Rat, 0 < a → evaluate a p = evaluate a q) :
    coefficient p = coefficient q := by
  let keys := 0 :: (p ++ q).map Prod.fst
  let lo := keys.min (by simp [keys])
  let hi := keys.max (by simp [keys])
  let len := (hi - lo + 1).toNat
  have support (r : Polynomial) (h : ∀ term ∈ r, term ∈ p ++ q) : SupportedIn r lo hi := by
    intro e outside
    apply coefficient_eq_zero_of_absent
    intro hm
    obtain ⟨term, ht, rfl⟩ := List.mem_map.mp hm
    have mem : term.1 ∈ keys := List.mem_cons_of_mem _ (List.mem_map_of_mem (h term ht))
    have hlo := List.min_le_of_mem mem
    have hhi := List.le_max_of_mem mem
    change lo ≤ term.1 at hlo
    change term.1 ≤ hi at hhi
    omega
  apply coefficient_eq_of_samples p q lo hi (integerSamples len)
    (integerSamples_nodup len) (integerSamples_nonzero len) (by simp [len])
    (support p (fun term ht => List.mem_append_left _ ht))
    (support q (fun term ht => List.mem_append_right _ ht))
  intro a ha
  apply equal
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
  have one_le : ((1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.succ_le_succ (Nat.zero_le n))
  have one_pos : (0 : Rat) < ((1 : Nat) : Rat) := by decide
  grind

/-- Equality of every nonzero rational evaluation forces exact coefficient
equality, including for sparse lists with repeated exponents. -/
theorem coefficient_eq_of_evaluations (p q : Polynomial)
    (equal : ∀ a : Rat, a ≠ 0 → evaluate a p = evaluate a q) :
    coefficient p = coefficient q := by
  apply coefficient_eq_of_positive_evaluations
  intro a positive
  exact equal a (Rat.ne_of_gt positive)

end Jones.SparseLaurent
