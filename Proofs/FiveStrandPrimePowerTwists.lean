import Proofs.FiveStrandTwistedPowerWrithe
import Proofs.FiveStrandNinthPowerTwists

/-!
For power exponents divisible by eight or twenty-seven, the coefficient
equation forces the total writhe to be four or minus four.
-/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

private def TraceFree (q m e : Int) : Prop :=
  ¬ q ∣ -5*m+(e+1) ∧ ¬ q ∣ -5*m+(e-1) ∧ ¬ q ∣ -8*m+e

private def Covered (q m e : Int) : Prop :=
  (q ∣ -5*m+(e+1)) ∨ (q ∣ -5*m+(e-1)) ∨ (q ∣ -8*m+e) ∨ (q ∣ 10*m+e)

private instance (q m e : Int) : Decidable (TraceFree q m e) := by
  unfold TraceFree
  infer_instance

private instance (q m e : Int) : Decidable (Covered q m e) := by
  unfold Covered
  infer_instance

private theorem affine_dvd {q m r : Int} (congruent : q ∣ m-r) (a b : Int) :
    (q ∣ a*m+b) ↔ q ∣ a*r+b := by
  have shift : q ∣ a*(m-r) := Int.dvd_trans congruent (Int.dvd_mul_left ..)
  rw [show a*m+b = (a*r+b)+a*(m-r) by grind only]
  constructor
  · intro h
    simpa only [Int.add_sub_cancel] using Int.dvd_sub h shift
  · exact (Int.dvd_add · shift)

private theorem cover_congr {q m r : Int} (congruent : q ∣ m-r) (e : Int) :
    Covered q m e ↔ Covered q r e := by
  simp only [Covered, affine_dvd congruent]

private theorem traceFree_congr {q m r : Int} (congruent : q ∣ m-r) (e : Int) :
    TraceFree q m e ↔ TraceFree q r e := by
  simp only [TraceFree, affine_dvd congruent]

private theorem coprime_of_small_prime {p : Nat} (prime : p = 2 ∨ p = 3)
    {c : Int} (notDvd : ¬ ((p : Int) ∣ c)) : c.natAbs.Coprime p := by
  let g := c.natAbs.gcd p
  have gPos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have gDvd : g ∣ p := Nat.gcd_dvd_right ..
  have gLe : g ≤ p := Nat.le_of_dvd (by omega) gDvd
  have notP : g ≠ p := by
    intro eq
    have d : p ∣ c.natAbs := eq ▸ Nat.gcd_dvd_left ..
    exact notDvd (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using d))
  change g = 1
  rcases prime with rfl | rfl
  · omega
  · have notTwo : g ≠ 2 := by
      intro eq
      rw [eq] at gDvd
      exact (by decide : ¬ 2 ∣ 3) gDvd
    omega

private theorem coeff_dvd_of_index {p k : Nat} (prime : p = 2 ∨ p = 3)
    {e c : Int} (weighted : ((p^k : Nat) : Int) ∣ e*c) (index : ¬ ((p^k : Nat) : Int) ∣ e) :
    (p : Int) ∣ c := by
  by_cases h : (p : Int) ∣ c
  · exact h
  · have cp := (coprime_of_small_prime prime h).pow_right k
    exact (index (dvd_cancel_coprime_factor cp (by simpa only [Int.mul_comm] using weighted))).elim

private theorem endpointMatches (w : BraidWord 4) (m : Int) (n p k : Nat) (positive : 0 < n)
    (prime : p=2 ∨ p=3) (dvd : p^k ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient)
    (e : Int) (endpoint : e = -2 ∨ e = 0 ∨ e = 2) (traceFree : TraceFree (p^k : Nat) m e) :
    e = -(writhe ((List.replicate n w).flatten)/2+10*m) := by
  let power := (List.replicate n w).flatten
  have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
  have base : coefficient [(-2,1),(0,1),(2,1)] e = 1 := by
    rcases endpoint with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨f₁, f₂, f₃⟩ := traceFree
  have intDvd : ((p^k : Nat) : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr dvd
  have a₁ : (p : Int) ∣ coefficient (burauTracePolynomial power) (e-5*m+1) := by
    apply coeff_dvd_of_index prime
    · exact Int.dvd_trans intDvd (power_dvd_eulerTraceCoefficients w n positive (e-5*m+1)).1
    · simpa only [show e-5*m+1 = -5*m+(e+1) by omega] using f₁
  have a₂ : (p : Int) ∣ coefficient (burauTracePolynomial power) (e-5*m-1) := by
    apply coeff_dvd_of_index prime
    · exact Int.dvd_trans intDvd (power_dvd_eulerTraceCoefficients w n positive (e-5*m-1)).1
    · simpa only [show e-5*m-1 = -5*m+(e-1) by omega] using f₂
  have a₃ : (p : Int) ∣ coefficient (oneThroughTracePolynomial power) (e-8*m) := by
    apply coeff_dvd_of_index prime
    · exact Int.dvd_trans intDvd (power_dvd_eulerTraceCoefficients w n positive (e-8*m)).2
    · simpa only [show e-8*m = -8*m+e by omega] using f₃
  change e = -(writhe power/2+10*m)
  by_cases equal : e = -(writhe power/2+10*m)
  · exact equal
  · have equation := unitJones_fullTwist_trace_coefficient power baseKnot m e unit
    rw [base, ite_eq_right equal] at equation
    have div := Int.dvd_add (Int.dvd_add a₁ a₂) a₃
    have sum : coefficient (burauTracePolynomial power) (e-5*m+1)+
        coefficient (burauTracePolynomial power) (e-5*m-1)+
        coefficient (oneThroughTracePolynomial power) (e-8*m) = -1 := by omega
    rw [sum] at div
    have pOne : p = 1 := Nat.eq_one_of_dvd_one
      (by simpa only [Int.natAbs_natCast, show (-1 : Int).natAbs = 1 by decide] using
        Int.natAbs_dvd_natAbs.mpr div)
    omega

private theorem endpointCovered (w : BraidWord 4) (m : Int) (n p k : Nat) (positive : 0 < n)
    (prime : p=2 ∨ p=3) (dvd : p^k ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient)
    (e : Int) (endpoint : e = -2 ∨ e = 0 ∨ e = 2) : Covered (p^k : Nat) m e := by
  by_cases a₁ : ((p^k : Nat) : Int) ∣ -5*m+(e+1)
  · exact Or.inl a₁
  by_cases a₂ : ((p^k : Nat) : Int) ∣ -5*m+(e-1)
  · exact Or.inr (Or.inl a₂)
  by_cases a₃ : ((p^k : Nat) : Int) ∣ -8*m+e
  · exact Or.inr (Or.inr (Or.inl a₃))
  have h := endpointMatches w m n p k positive prime dvd knot unit e endpoint ⟨a₁,a₂,a₃⟩
  let power := (List.replicate n w).flatten
  have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
  have scaled := negativeHalfWrithe_power w n baseKnot
  change -(writhe power/2) = (n : Int)*(-(writhe w/2)) at scaled
  have linked : 10*m+e = (n : Int)*(-(writhe w/2)) := by
    change e = -(writhe power/2+10*m) at h
    rw [← scaled]
    omega
  exact Or.inr (Or.inr (Or.inr (by
    rw [linked]
    exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr dvd) (Int.dvd_mul_right ..))))

private theorem eight_table (m : Fin 8) :
    Covered 8 m.val (-2) → Covered 8 m.val 0 → Covered 8 m.val 2 →
    (TraceFree 8 m.val (-2) ∧ (8 : Int) ∣ 5*(m.val : Int)-1) ∨
      (TraceFree 8 m.val 2 ∧ (8 : Int) ∣ 5*(m.val : Int)+1) := by
  revert m
  decide +kernel

private theorem twentySeven_table (m : Fin 27) :
    Covered 27 m.val (-2) → Covered 27 m.val 0 → Covered 27 m.val 2 →
    (TraceFree 27 m.val (-2) ∧ (27 : Int) ∣ 5*(m.val : Int)-1) ∨
      (TraceFree 27 m.val 2 ∧ (27 : Int) ∣ 5*(m.val : Int)+1) := by
  revert m
  decide +kernel

private theorem endpoint_table (q : Nat) (supported : q=8 ∨ q=27) (m : Fin q) :
    Covered q m.val (-2) → Covered q m.val 0 → Covered q m.val 2 →
    (TraceFree q m.val (-2) ∧ (q : Int) ∣ 5*(m.val : Int)-1) ∨
      (TraceFree q m.val 2 ∧ (q : Int) ∣ 5*(m.val : Int)+1) := by
  rcases supported with rfl | rfl
  · exact eight_table m
  · exact twentySeven_table m

private theorem fullTwistedPower_writhe_of_smallPrimePower (w : BraidWord 4) (m : Int) (n p k : Nat)
    (positive : 0 < n) (prime : p=2 ∨ p=3)
    (supported : p^k=8 ∨ p^k=27) (dvd : p^k ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    ∃ s : Int, (s=1 ∨ s= -1) ∧
      writhe (fullTwistInsertion ((List.replicate n w).flatten) m) = 4*s ∧ ((p^k : Nat) : Int) ∣ 5*m-s := by
  let q := p^k
  have qPositive : (0 : Int) < (q : Int) := by omega
  have qNe : (q : Int) ≠ 0 := by omega
  let u : Fin q := ⟨(m%(q : Int)).toNat, by
    have bounded := Int.emod_lt_of_pos m qPositive
    omega⟩
  have uv : (u.val : Int) = m%(q : Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ qNe)
  have congruent : (q : Int) ∣ m-(u.val : Int) := by
    refine ⟨m/(q : Int), ?_⟩
    rw [uv]
    have div := Int.emod_add_mul_ediv m (q : Int)
    omega
  have covers (e : Int) (endpoint : e = -2 ∨ e = 0 ∨ e = 2) : Covered q u.val e :=
    (cover_congr congruent e).mp (endpointCovered w m n p k positive prime dvd knot unit e endpoint)
  have restricted := endpoint_table q supported u
    (covers (-2) (by decide)) (covers 0 (by decide)) (covers 2 (by decide))
  let power := (List.replicate n w).flatten
  have even := writhe_even_of_knot (fullTwistInsertion power m) knot
  rw [writhe_fullTwistInsertion] at even
  have total (s : Int) (h : -2*s = -(writhe power/2+10*m)) :
      writhe (fullTwistInsertion power m) = 4*s := by
    rw [writhe_fullTwistInsertion]
    omega
  rcases restricted with ⟨a,b⟩ | ⟨a,b⟩
  · have hit := endpointMatches w m n p k positive prime dvd knot unit (-2)
      (by decide) ((traceFree_congr congruent (-2)).mpr a)
    exact ⟨1, Or.inl rfl, total 1 hit, (affine_dvd congruent 5 (-1)).mpr b⟩
  · have hit := endpointMatches w m n p k positive prime dvd knot unit 2
      (by decide) ((traceFree_congr congruent 2).mpr a)
    exact ⟨-1, Or.inr rfl, total (-1) hit, (affine_dvd congruent 5 1).mpr b⟩

/-- If eight divides the power exponent, the writhe is four or minus
four and its sign specifies the twist count modulo eight. -/
theorem writhe_and_fullTwist_residue_of_unitJones_power_of_eight_dvd
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n) (dvd : 8 ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    ∃ s : Int, (s=1 ∨ s= -1) ∧
      writhe (fullTwistInsertion ((List.replicate n w).flatten) m) = 4*s ∧ (8 : Int) ∣ 5*m-s :=
  fullTwistedPower_writhe_of_smallPrimePower w m n 2 3 positive (by decide) (by decide)
    dvd knot unit

/-- If twenty-seven divides the power exponent, the writhe is four or
minus four and its sign specifies the twist count modulo twenty-seven. -/
theorem writhe_and_fullTwist_residue_of_unitJones_power_of_twentySeven_dvd
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n) (dvd : 27 ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    ∃ s : Int, (s=1 ∨ s= -1) ∧
      writhe (fullTwistInsertion ((List.replicate n w).flatten) m) = 4*s ∧ (27 : Int) ∣ 5*m-s :=
  fullTwistedPower_writhe_of_smallPrimePower w m n 3 3 positive (by decide) (by decide)
    dvd knot unit

private theorem split_two_prime_factors (p n : Nat) (notCube : ¬ p^3 ∣ n) :
    ∃ a k : Nat, (a=1 ∨ a=p ∨ a=p^2) ∧ n=a*k ∧ ¬ p ∣ k := by
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    by_cases h : p ∣ k
    · obtain ⟨l, rfl⟩ := h
      have reduced : ¬ p ∣ l := by
        rintro ⟨v,rfl⟩
        apply notCube
        exact ⟨v, by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]⟩
      exact ⟨p^2,l,Or.inr (Or.inr rfl),
        by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc], reduced⟩
    · exact ⟨p,k,Or.inr (Or.inl rfl),rfl,h⟩
  · exact ⟨1,n,Or.inl rfl,(Nat.one_mul _).symm,h⟩

private theorem dvd_thirtySix_of_no_large_factor (n : Nat) (notEight : ¬ 8 ∣ n)
    (notTwentySeven : ¬ 27 ∣ n) (small : ∀ d : Nat, d ∣ n → d.Coprime 6 → d=1) :
    n ∣ 36 := by
  obtain ⟨a,k,aSmall,nEq,odd⟩ := split_two_prime_factors 2 n notEight
  have kn : k ∣ n := ⟨a, by rw [nEq, Nat.mul_comm]⟩
  have kNoTwentySeven : ¬ 27 ∣ k := fun h => notTwentySeven (Nat.dvd_trans h kn)
  obtain ⟨b,l,bSmall,kEq,noThree⟩ := split_two_prime_factors 3 k kNoTwentySeven
  have lk : l ∣ k := ⟨b, by rw [kEq, Nat.mul_comm]⟩
  have noTwo : ¬ 2 ∣ l := fun h => odd (Nat.dvd_trans h lk)
  have cpTwo : l.Coprime 2 := by
    simpa only [Int.natAbs_natCast] using
      coprime_of_small_prime (p := 2) (c := (l : Int)) (by decide)
        (fun h => noTwo (Int.natCast_dvd_natCast.mp h))
  have cpThree : l.Coprime 3 := by
    simpa only [Int.natAbs_natCast] using
      coprime_of_small_prime (p := 3) (c := (l : Int)) (by decide)
        (fun h => noThree (Int.natCast_dvd_natCast.mp h))
  have lOne := small l (Nat.dvd_trans lk kn) (cpTwo.mul_right cpThree)
  have aDvd : a ∣ 4 := by rcases aSmall with rfl | rfl | rfl <;> decide
  have bDvd : b ∣ 9 := by rcases bSmall with rfl | rfl | rfl <;> decide
  rw [nEq,kEq,lOne,Nat.mul_one]
  exact Nat.mul_dvd_mul aDvd bDvd

/-- A unit-Jones full-twisted five-strand power has writhe of absolute
value four or a power exponent dividing thirty-six. -/
theorem powerExponent_dvd_thirtySix_or_writhe_abs_four_of_unitJones_fullTwisted_power
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    n ∣ 36 ∨ (writhe (fullTwistInsertion ((List.replicate n w).flatten) m)).natAbs = 4 := by
  by_cases writheFour : (writhe (fullTwistInsertion ((List.replicate n w).flatten) m)).natAbs = 4
  · exact Or.inr writheFour
  apply Or.inl
  have absFour (s : Int) (sign : s=1 ∨ s= -1)
      (wSign : writhe (fullTwistInsertion ((List.replicate n w).flatten) m) = 4*s) : False := by
    apply writheFour
    rcases sign with rfl | rfl <;> rw [wSign] <;> rfl
  have noEight : ¬ 8 ∣ n := by
    intro h
    obtain ⟨s,sign,wSign,_⟩ :=
      writhe_and_fullTwist_residue_of_unitJones_power_of_eight_dvd w m n positive h knot unit
    exact absFour s sign wSign
  have noTwentySeven : ¬ 27 ∣ n := by
    intro h
    obtain ⟨s,sign,wSign,_⟩ :=
      writhe_and_fullTwist_residue_of_unitJones_power_of_twentySeven_dvd w m n positive h knot unit
    exact absFour s sign wSign
  apply dvd_thirtySix_of_no_large_factor n noEight noTwentySeven
  intro d dvd cp
  by_cases large : 1 < d
  · exact (writheFour
      (writhe_abs_four_of_unitJones_fullTwisted_power_of_coprime_divisor w m n d positive large dvd cp knot unit)).elim
  · have dPos : 0 < d := Nat.pos_of_dvd_of_pos dvd positive
    omega

/-- The power exponent of a unit-Jones full-twisted five-strand knot is
bounded linearly in the absolute twist index. -/
theorem powerExponent_linear_bound_of_unitJones_fullTwisted_power
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    n ≤ max 36 (10*m.natAbs+2) := by
  rcases powerExponent_dvd_thirtySix_or_writhe_abs_four_of_unitJones_fullTwisted_power
    w m n positive knot unit with small | four
  · exact Nat.le_trans (Nat.le_of_dvd (by decide) small) (Nat.le_max_left ..)
  let power := (List.replicate n w).flatten
  change (writhe (fullTwistInsertion power m)).natAbs = 4 at four
  obtain ⟨s, sign, wSign⟩ : ∃ s : Int, (s=1 ∨ s= -1) ∧
      writhe (fullTwistInsertion power m) = 4*s := by
    rcases Int.natAbs_eq_iff.mp four with pos | neg
    · exact ⟨1, Or.inl rfl, pos⟩
    · exact ⟨-1, Or.inr rfl, neg⟩
  have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
  have scale := negativeHalfWrithe_power w n baseKnot
  change -(writhe power/2) = (n : Int)*(-(writhe w/2)) at scale
  rw [writhe_fullTwistInsertion] at wSign
  have half : writhe power/2+10*m = 2*s := by omega
  have divides : (n : Int) ∣ 2*s-10*m := ⟨writhe w/2, by grind only⟩
  have natDvd : n ∣ (2*s-10*m).natAbs := by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr divides
  have nz : 2*s-10*m ≠ 0 := by
    rcases sign with rfl | rfl <;> omega
  have unitSign : (2*s).natAbs = 2 := by
    rcases sign with rfl | rfl <;> decide
  calc
    n ≤ (2*s-10*m).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) natDvd
    _ ≤ (2*s).natAbs+(10*m).natAbs := Int.natAbs_sub_le ..
    _ = 10*m.natAbs+2 := by rw [unitSign, Int.natAbs_mul]; apply Nat.add_comm
    _ ≤ max 36 (10*m.natAbs+2) := Nat.le_max_right ..

/-- A single signed full twist can give a unit-Jones five-strand knot
only for power exponents dividing twelve. -/
theorem powerExponent_dvd_twelve_of_unitJones_single_fullTwist
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n) (single : m=1 ∨ m= -1)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    n ∣ 12 := by
  have intDvd := powerExponent_dvd_of_unitJones_fullTwisted_power w m n positive knot unit
  have nDvd : n ∣ 144 := by
    rcases single with rfl | rfl <;>
      exact Int.natAbs_dvd_natAbs.mpr intDvd
  have noEight : ¬ 8 ∣ n := by
    intro h
    obtain ⟨s, sign, _, residue⟩ :=
      writhe_and_fullTwist_residue_of_unitJones_power_of_eight_dvd w m n positive h knot unit
    omega
  have noNine : ¬ 9 ∣ n := by
    intro h
    have residue := fullTwistCount_emod_nine_of_unitJones_fullTwisted_power w m n h knot unit
    omega
  have noTwentySeven : ¬ 27 ∣ n := fun h => noNine (Nat.dvd_trans (by decide : 9 ∣ 27) h)
  have reduced : n ∣ 36 := by
    apply dvd_thirtySix_of_no_large_factor n noEight noTwentySeven
    intro d dvd cp
    have cp2 : d.Coprime 2 := cp.coprime_dvd_right (by decide)
    have cp3 : d.Coprime 3 := cp.coprime_dvd_right (by decide)
    have cp144 : d.Coprime 144 := (cp2.pow_right 4).mul_right (cp3.pow_right 2)
    have dDvd : d ∣ 144*1 := by simpa only [Nat.mul_one] using Nat.dvd_trans dvd nDvd
    exact Nat.eq_one_of_dvd_one (cp144.dvd_of_dvd_mul_left dDvd)
  have bound : n ≤ 36 := Nat.le_of_dvd (by decide) reduced
  have table : ∀ k : Fin 37, k.val ∣ 36 → ¬ 9 ∣ k.val → k.val ∣ 12 := by decide +kernel
  exact table ⟨n, by omega⟩ reduced noNine

private theorem traceCoefficients_of_primePower_residue
    (w : BraidWord 4) (m : Int) (n p k : Nat) (s : Int) (positive : 0 < n)
    (prime : p = 2 ∨ p = 3) (large : 5 ≤ p^k) (divides : p^k ∣ n)
    (sign : s = 1 ∨ s = -1) (residue : ((p^k : Nat) : Int) ∣ 5*m-s)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    ∀ d : Int, ((p : Int) ∣ coefficient (burauTracePolynomial power) d +
      (if d = s-5*m then 1 else 0)) ∧
      (p : Int) ∣ coefficient (oneThroughTracePolynomial power) d +
        (if d = -2*s-8*m then 1 else 0) - (if d = -(writhe power/2+18*m) then 1 else 0) := by
  let q := p^k
  let power := (List.replicate n w).flatten
  have qDvd : (q : Int) ∣ (n : Int) := Int.natCast_dvd_natCast.mpr divides
  have burauDvd (i : Int) (off : ¬ (q : Int) ∣ i) :
      (p : Int) ∣ coefficient (burauTracePolynomial power) i :=
    coeff_dvd_of_index prime (Int.dvd_trans qDvd (power_dvd_eulerTraceCoefficients w n positive i).1) off
  have baseKnot : IsKnot ⟨4,power⟩ := (fullTwistInsertion_isKnot_iff power m).mp knot
  let exponent := -(writhe power/2+10*m)
  have exponentResidue : (q : Int) ∣ exponent+2*s := by
    have scaled := negativeHalfWrithe_power w n baseKnot
    change -(writhe power/2) = (n : Int)*(-(writhe w/2)) at scaled
    have relative : exponent+2*s = (n : Int)*(-(writhe w/2))-2*(5*m-s) := by
      dsimp [exponent]
      omega
    rw [relative]
    exact Int.dvd_sub (Int.dvd_trans qDvd (Int.dvd_mul_right ..))
      (Int.dvd_trans residue (Int.dvd_mul_left ..))
  have noSmall (a : Int) (nonzero : 0 < a.natAbs) (small : a.natAbs < q) :
      ¬ (q : Int) ∣ a := by
    intro h
    have div : q ∣ a.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd nonzero div)) small
  have noTwo : ¬ (q : Int) ∣ 2*s := by
    apply noSmall
    · rcases sign with rfl | rfl <;> decide
    · change (2*s).natAbs < p^k
      rcases sign with rfl | rfl <;> change 2 < p^k <;> omega
  have noFour : ¬ (q : Int) ∣ 4*s := by
    apply noSmall
    · rcases sign with rfl | rfl <;> decide
    · change (4*s).natAbs < p^k
      rcases sign with rfl | rfl <;> change 4 < p^k <;> omega
  have burau (d : Int) : (p : Int) ∣ coefficient (burauTracePolynomial power) d +
      (if d = s-5*m then 1 else 0) := by
    by_cases on : (q : Int) ∣ d
    · let e := d+5*m+s
      have eShift : (q : Int) ∣ e-2*s := by
        rw [show e-2*s = d+(5*m-s) by dsimp [e]; omega]
        exact Int.dvd_add on residue
      have eNonzero : e ≠ 0 := by
        intro h
        rw [h, Int.zero_sub, Int.dvd_neg] at eShift
        exact noTwo eShift
      have eNotOpposite : e ≠ -2*s := by
        intro h
        rw [h, show -2*s-2*s = -(4*s) by omega, Int.dvd_neg] at eShift
        exact noFour eShift
      have base : coefficient [(-2,1),(0,1),(2,1)] e = (if d = s-5*m then 1 else 0) := by
        rcases sign with rfl | rfl
        · have opp : e ≠ -2 := by omega
          have hit : e = 2 ↔ d = 1-5*m := by omega
          simp [coefficient, eNonzero, opp, hit]
        · have opp : e ≠ 2 := by omega
          have hit : e = -2 ↔ d = -1-5*m := by omega
          simp [coefficient, eNonzero, opp, hit]
      have other : (p : Int) ∣ coefficient (burauTracePolynomial power) (d+2*s) := by
        apply burauDvd
        intro h
        exact noTwo (by simpa only [show d+2*s-d = 2*s by omega] using Int.dvd_sub h on)
      have through : (p : Int) ∣ coefficient (oneThroughTracePolynomial power) (e-8*m) := by
        apply coeff_dvd_of_index prime
        · exact Int.dvd_trans qDvd (power_dvd_eulerTraceCoefficients w n positive (e-8*m)).2
        · intro h
          have scaled : (q : Int) ∣ 5*(e-8*m) := Int.dvd_trans h (Int.dvd_mul_left ..)
          have left : (q : Int) ∣ 5*d := Int.dvd_trans on (Int.dvd_mul_left ..)
          have right : (q : Int) ∣ 3*(5*m-s) := Int.dvd_trans residue (Int.dvd_mul_left ..)
          have neutral := Int.dvd_sub left right
          have equal : 5*(e-8*m) - (5*d-3*(5*m-s)) = 2*s := by dsimp [e]; omega
          exact noTwo (equal ▸ Int.dvd_sub scaled neutral)
      have equation := unitJones_fullTwist_trace_coefficient power baseKnot m e unit
      have eNotExponent : e ≠ exponent := by
        intro h
        apply noFour
        have diff := Int.dvd_sub exponentResidue eShift
        rw [h, show exponent+2*s-(exponent-2*s) = 4*s by omega] at diff
        exact diff
      rw [base, ite_eq_right eNotExponent] at equation
      have sum := Int.dvd_neg.mpr (Int.dvd_add other through)
      have equal : coefficient (burauTracePolynomial power) d + (if d = s-5*m then 1 else 0) =
          -(coefficient (burauTracePolynomial power) (d+2*s) +
            coefficient (oneThroughTracePolynomial power) (e-8*m)) := by
        rcases sign with rfl | rfl
        · rw [show e-5*m+1 = d+2*1 by dsimp [e]; omega,
            show e-5*m-1 = d by dsimp [e]; omega] at equation
          omega
        · rw [show e-5*m+1 = d by dsimp [e]; omega,
            show e-5*m-1 = d+2*(-1) by dsimp [e]; omega] at equation
          omega
      exact equal ▸ sum
    · have noHit : d ≠ s-5*m := by
        intro equal
        apply on
        rw [equal, show s-5*m = -(5*m-s) by omega]
        exact Int.dvd_neg.mpr residue
      rw [ite_eq_right noHit, Int.add_zero]
      exact burauDvd d on
  refine fun d => ⟨burau d, ?_⟩
  let e := d+8*m
  have plus := burau (e-5*m+1)
  have minus := burau (e-5*m-1)
  have equation := unitJones_fullTwist_trace_coefficient power baseKnot m e unit
  have plusHit : (e-5*m+1 = s-5*m) ↔ e = s-1 := by omega
  have minusHit : (e-5*m-1 = s-5*m) ↔ e = s+1 := by omega
  simp only [plusHit] at plus
  simp only [minusHit] at minus
  have base : coefficient [(-2,1),(0,1),(2,1)] e =
      (if e = -2*s then 1 else 0) + (if e = s-1 then 1 else 0) + (if e = s+1 then 1 else 0) := by
    rcases sign with rfl | rfl <;> simp [coefficient] <;> omega
  rw [base, show e-8*m = d by dsimp [e]; omega] at equation
  have left : (d = -2*s-8*m) ↔ e = -2*s := by dsimp [e]; omega
  have right : (d = -(writhe power/2+18*m)) ↔ e = exponent := by dsimp [e,exponent]; omega
  change (p : Int) ∣ coefficient (oneThroughTracePolynomial power) d +
    (if d = -2*s-8*m then 1 else 0) - (if d = -(writhe power/2+18*m) then 1 else 0)
  simp only [left, right]
  have equal : coefficient (oneThroughTracePolynomial power) d + (if e = -2*s then 1 else 0) -
      (if e = exponent then 1 else 0) =
      -(coefficient (burauTracePolynomial power) (e-5*m+1) + (if e = s-1 then 1 else 0) +
        (coefficient (burauTracePolynomial power) (e-5*m-1) + (if e = s+1 then 1 else 0))) := by
    omega
  rw [equal]
  exact Int.dvd_neg.mpr (Int.dvd_add plus minus)

/-- For eighth and twenty-seventh powers the two possible one-through
monomials coincide, so the one-through trace vanishes modulo the prime. -/
theorem trace_coefficients_congruence_of_unitJones_fullTwisted_primePower
    (w : BraidWord 4) (m : Int) (n p k : Nat) (positive : 0 < n)
    (prime : p = 2 ∨ p = 3) (supported : p^k = 8 ∨ p^k = 27) (divides : p^k ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      writhe (fullTwistInsertion ((List.replicate n w).flatten) m) = 4*s ∧
      ∀ d : Int, ((p : Int) ∣ coefficient (burauTracePolynomial ((List.replicate n w).flatten)) d +
        (if d = s-5*m then 1 else 0)) ∧
        (p : Int) ∣ coefficient (oneThroughTracePolynomial ((List.replicate n w).flatten)) d := by
  obtain ⟨s, sign, total, residue⟩ :=
    fullTwistedPower_writhe_of_smallPrimePower w m n p k positive prime supported divides knot unit
  have large : 5 ≤ p^k := by rcases supported with h | h <;> omega
  have traces := traceCoefficients_of_primePower_residue w m n p k s positive prime large divides
    sign residue knot unit
  let power := (List.replicate n w).flatten
  have shifted : -(writhe power/2+18*m) = -2*s-8*m := by
    change writhe (fullTwistInsertion power m) = 4*s at total
    rw [writhe_fullTwistInsertion] at total
    omega
  refine ⟨s, sign, total, fun d => ⟨(traces d).1, ?_⟩⟩
  have through := (traces d).2
  change (p : Int) ∣ coefficient (oneThroughTracePolynomial power) d +
    (if d = -2*s-8*m then 1 else 0) - (if d = -(writhe power/2+18*m) then 1 else 0) at through
  rw [shifted, Int.add_sub_cancel] at through
  exact through

/-- The trace coefficients of a ninth power are determined modulo three
by the twist residue and the total writhe. The Burau trace is a negative
monomial. The one-through trace has two monomials with opposite signs,
which cancel exactly when the total writhe is the corresponding `4*s`. -/
theorem trace_coefficients_congruence_of_unitJones_fullTwisted_ninthPower
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n) (divides : 9 ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ ((9 : Int) ∣ 5*m-s) ∧
      ∀ d : Int, ((3 : Int) ∣ coefficient (burauTracePolynomial power) d +
        (if d = s-5*m then 1 else 0)) ∧
        (3 : Int) ∣ coefficient (oneThroughTracePolynomial power) d +
          (if d = -2*s-8*m then 1 else 0) - (if d = -(writhe power/2+18*m) then 1 else 0) := by
  have twist := fullTwistCount_emod_nine_of_unitJones_fullTwisted_power w m n divides knot unit
  obtain ⟨s, sign, residue⟩ : ∃ s : Int, (s = 1 ∨ s = -1) ∧ ((9 : Int) ∣ 5*m-s) := by
    rcases twist with two | seven
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  exact ⟨s, sign, residue, traceCoefficients_of_primePower_residue w m n 3 2 s positive
    (Or.inr rfl) (by decide) divides sign residue knot unit⟩

/-- For a unit-Jones full-twisted ninth power, vanishing of the one-through
trace modulo three is equivalent to the corresponding signed writhe four. -/
theorem oneThroughCoefficients_zero_iff_writhe_of_unitJones_ninthPower
    (w : BraidWord 4) (m : Int) (n : Nat) (positive : 0 < n) (divides : 9 ∣ n)
    (knot : IsKnot ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩)
    (unit : jonesCoefficient ⟨4,fullTwistInsertion ((List.replicate n w).flatten) m⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ ((9 : Int) ∣ 5*m-s) ∧
      ((∀ d : Int, (3 : Int) ∣ coefficient (oneThroughTracePolynomial power) d) ↔
        writhe (fullTwistInsertion power m) = 4*s) := by
  obtain ⟨s, sign, residue, traces⟩ :=
    trace_coefficients_congruence_of_unitJones_fullTwisted_ninthPower w m n positive divides knot unit
  refine ⟨s, sign, residue, ?_⟩
  let power := (List.replicate n w).flatten
  let normalized := -2*s-8*m
  let adjusted := -(writhe power/2+18*m)
  have exactWrithe : normalized = adjusted ↔ writhe (fullTwistInsertion power m) = 4*s := by
    have even := writhe_even_of_knot (fullTwistInsertion power m) knot
    rw [writhe_fullTwistInsertion] at even ⊢
    dsimp [normalized, adjusted]
    omega
  constructor
  · intro vanishes
    apply exactWrithe.mp
    apply Classical.byContradiction
    intro opposite
    have trace := (traces normalized).2
    change (3 : Int) ∣ coefficient (oneThroughTracePolynomial power) normalized +
      (if normalized = normalized then 1 else 0) - (if normalized = adjusted then 1 else 0) at trace
    rw [ite_eq_left rfl, ite_eq_right opposite, Int.sub_zero] at trace
    have atNormalized : (3 : Int) ∣ coefficient (oneThroughTracePolynomial power) normalized :=
      vanishes normalized
    have impossible := Int.dvd_sub trace atNormalized
    have residueOne : (3 : Int) ∣ 1 := by
      simpa only [show coefficient (oneThroughTracePolynomial power) normalized + 1 -
        coefficient (oneThroughTracePolynomial power) normalized = 1 by omega] using impossible
    exact (by decide : ¬ (3 : Int) ∣ 1) residueOne
  · intro wr d
    have trace := (traces d).2
    change (3 : Int) ∣ coefficient (oneThroughTracePolynomial power) d +
      (if d = normalized then 1 else 0) - (if d = adjusted then 1 else 0) at trace
    simp only [exactWrithe.mpr wr, Int.add_sub_cancel] at trace
    exact trace

end Jones.TL₅
