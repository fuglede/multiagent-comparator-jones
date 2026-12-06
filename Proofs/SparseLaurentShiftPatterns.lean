import Proofs.SparseLaurentSeparation

/-! A sum of translated Laurent polynomials can be checked using only
the relative shifts within their common support width. -/

namespace Jones.SparseLaurent

/-- A relative shift matters only if two translates can overlap. -/
def boundedGap (width left right : Int) : Option Int :=
  let difference := left - right
  if -width ≤ difference ∧ difference ≤ width then some difference else none

/-- The coefficient of a linear combination of translated polynomials. -/
def shiftedCoefficient {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) (exponent : Int) : Int :=
  (terms.map fun i => weights i * coefficient (polys i) (exponent - shifts i)).sum

def shiftedPolynomial {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) : Polynomial :=
  terms.foldr (fun i acc => addShift acc (polys i) (shifts i) (weights i)) []

theorem coefficient_shiftedPolynomial {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) (e : Int) :
    coefficient (shiftedPolynomial terms polys shifts weights) e =
      shiftedCoefficient terms polys shifts weights e := by
  induction terms with
  | nil => rfl
  | cons i terms ih =>
    change coefficient (addShift (shiftedPolynomial terms polys shifts weights)
      (polys i) (shifts i) (weights i)) e =
      weights i * coefficient (polys i) (e-shifts i) +
        shiftedCoefficient terms polys shifts weights e
    rw [coefficient_addShift, ih, Int.add_comm]

theorem evaluate_shiftedPolynomial {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) (a : Rat) (ha : a ≠ 0) :
    evaluate a (shiftedPolynomial terms polys shifts weights) =
      (terms.map fun i => (weights i : Rat) * a^(shifts i) * evaluate a (polys i)).sum := by
  induction terms with
  | nil => rfl
  | cons i terms ih =>
    change evaluate a (addShift (shiftedPolynomial terms polys shifts weights)
      (polys i) (shifts i) (weights i)) =
      (weights i : Rat) * a^(shifts i) * evaluate a (polys i) + _
    rw [evaluate_addShift _ ha, ih]
    simpa only [Rat.mul_assoc, List.sum_eq_foldr] using
      Rat.add_comm
        ((terms.map fun i => (weights i : Rat) * a^(shifts i) * evaluate a (polys i)).sum)
        ((weights i : Rat) * a^(shifts i) * evaluate a (polys i))

/-- Vanishing of a shifted sum can be proved by exact rational evaluation. -/
theorem shiftedCoefficient_zero_iff {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) :
    (∀ e, shiftedCoefficient terms polys shifts weights e = 0) ↔
      ∀ a : Rat, a ≠ 0 →
        (terms.map fun i => (weights i : Rat) * a^(shifts i) * evaluate a (polys i)).sum = 0 := by
  constructor
  · intro zero a ha
    rw [← evaluate_shiftedPolynomial terms polys shifts weights a ha]
    exact evaluate_congr a (q := []) fun e => by
      rw [coefficient_shiftedPolynomial, zero]
      rfl
  · intro zero e
    rw [← coefficient_shiftedPolynomial]
    have same := coefficient_eq_of_evaluations (shiftedPolynomial terms polys shifts weights) []
      (fun a ha => by rw [evaluate_shiftedPolynomial _ _ _ _ a ha, zero a ha]; rfl)
    exact congrFun same e

private def relativeCoefficient {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (weights : ι → Int) (span : Int) (shifts : ι → Int) (anchor : ι) (e : Int) : Int :=
  (terms.map fun i => match boundedGap span (shifts anchor) (shifts i) with
    | none => 0
    | some gap => weights i * coefficient (polys i) (e + gap)).sum

private theorem relativeCoefficient_eq {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) {lo hi : Int}
    (supported : ∀ i ∈ terms, SupportedIn (polys i) lo hi) (anchor : ι)
    {e : Int} (lower : lo ≤ e) (upper : e ≤ hi) :
    relativeCoefficient terms polys weights (hi-lo) shifts anchor e =
      shiftedCoefficient terms polys shifts weights (e + shifts anchor) := by
  unfold relativeCoefficient shiftedCoefficient
  congr 1
  apply List.map_congr_left
  intro i mem
  by_cases close : -(hi-lo) ≤ shifts anchor - shifts i ∧ shifts anchor - shifts i ≤ hi-lo
  · have eq : e + (shifts anchor - shifts i) = e + shifts anchor - shifts i := by omega
    simp only [boundedGap, ite_eq_left close, eq]
  · simp only [boundedGap, ite_eq_right close]
    have outside : e + shifts anchor - shifts i < lo ∨ hi < e + shifts anchor - shifts i := by
      omega
    rw [supported i mem _ outside, Int.mul_zero]

/-- Test the sum at each translated monomial in the support interval.
The test uses bounded relative gaps. -/
def checkShiftedSum {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) (lo hi : Int) : Bool :=
  terms.all fun i => (polys i).all fun monomial =>
    decide (lo ≤ monomial.1 ∧ monomial.1 ≤ hi →
      relativeCoefficient terms polys weights (hi-lo) shifts i monomial.1 = 0)

theorem checkShiftedSum_iff {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (shifts weights : ι → Int) {lo hi : Int}
    (supported : ∀ i ∈ terms, SupportedIn (polys i) lo hi) :
    checkShiftedSum terms polys shifts weights lo hi = true ↔
      ∀ e, shiftedCoefficient terms polys shifts weights e = 0 := by
  simp only [checkShiftedSum, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro checked e
    by_cases inside : ∃ i ∈ terms, (e-shifts i) ∈ (polys i).map Prod.fst ∧
        lo ≤ e - shifts i ∧ e - shifts i ≤ hi
    · obtain ⟨i, mem, entry, lower, upper⟩ := inside
      obtain ⟨monomial, included, atExponent⟩ := List.mem_map.mp entry
      have result := checked i mem monomial included (by rw [atExponent]; exact ⟨lower, upper⟩)
      rw [atExponent] at result
      rw [relativeCoefficient_eq terms polys shifts weights supported i lower upper] at result
      simpa only [Int.sub_add_cancel] using result
    · unfold shiftedCoefficient
      have zero (i : ι) (mem : i ∈ terms) : weights i * coefficient (polys i) (e - shifts i) = 0 := by
        by_cases present : (e-shifts i) ∈ (polys i).map Prod.fst
        · have notBoth : ¬ (lo ≤ e - shifts i ∧ e - shifts i ≤ hi) :=
            fun bounds => inside ⟨i, mem, present, bounds⟩
          have outside : e - shifts i < lo ∨ hi < e - shifts i := by
            omega
          rw [supported i mem _ outside, Int.mul_zero]
        · rw [coefficient_eq_zero_of_absent _ _ present, Int.mul_zero]
      rw [List.map_congr_left (g := fun _ => (0 : Int)) zero]
      rw [List.map_const', List.sum_replicate_int, Int.mul_zero]
  · intro zero i _ e _ ⟨lower, upper⟩
    rw [relativeCoefficient_eq terms polys shifts weights supported i lower upper]
    exact zero _

/-- Shift tables with the same bounded relative gaps give the same zero test. -/
theorem checkShiftedSum_eq_of_boundedGaps {ι : Type} (terms : List ι)
    (polys : ι → Polynomial) (first second weights : ι → Int) (lo hi : Int)
    (gaps : ∀ i ∈ terms, ∀ j ∈ terms,
      boundedGap (hi-lo) (first i) (first j) = boundedGap (hi-lo) (second i) (second j)) :
    checkShiftedSum terms polys first weights lo hi =
      checkShiftedSum terms polys second weights lo hi := by
  have same (i : ι) (mi : i ∈ terms) (e : Int) :
      relativeCoefficient terms polys weights (hi-lo) first i e =
        relativeCoefficient terms polys weights (hi-lo) second i e := by
    unfold relativeCoefficient
    congr 1
    apply List.map_congr_left
    intro j mj
    rw [gaps i mi j mj]
  apply Bool.eq_iff_iff.mpr
  simp only [checkShiftedSum, List.all_eq_true]
  constructor
  · intro test i mi e me
    rw [← same i mi e.1]
    exact test i mi e me
  · intro test i mi e me
    rw [same i mi e.1]
    exact test i mi e me

private def exponentKeys {ι : Type} (terms : List ι) (polys : ι → Polynomial) : List Int :=
  0 :: terms.flatMap fun i => (polys i).map Prod.fst

/-- A common support interval computed from the finite lists of monomials. -/
def shiftedSupportBounds {ι : Type} (terms : List ι) (polys : ι → Polynomial) : Int × Int :=
  let keys := exponentKeys terms polys
  have nonempty : keys ≠ [] := by simp [keys, exponentKeys]
  (keys.min nonempty, keys.max nonempty)

theorem supportedIn_of_entry_bounds (p : Polynomial) (lo hi : Int)
    (bounds : ∀ term ∈ p, lo ≤ term.1 ∧ term.1 ≤ hi) : SupportedIn p lo hi := by
  intro e outside
  induction p with
  | nil => rfl
  | cons term p ih =>
    have h := bounds term (by simp)
    have different : e ≠ term.1 := by omega
    change (if e = term.1 then term.2 else 0) + coefficient p e = 0
    rw [ite_eq_right different, Int.zero_add]
    exact ih fun t mem => bounds t (List.mem_cons_of_mem _ mem)

theorem shiftedSupportBounds_sound {ι : Type} (terms : List ι) (polys : ι → Polynomial)
    (i : ι) (mem : i ∈ terms) :
    SupportedIn (polys i) (shiftedSupportBounds terms polys).1 (shiftedSupportBounds terms polys).2 := by
  apply supportedIn_of_entry_bounds
  intro term included
  have key : term.1 ∈ exponentKeys terms polys := by
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨i, mem, List.mem_map_of_mem included⟩
  exact ⟨List.min_le_of_mem key, List.le_max_of_mem key⟩

end Jones.SparseLaurent
