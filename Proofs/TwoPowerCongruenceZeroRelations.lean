import Proofs.TwoPowerCongruenceComponents

/-! A homogeneous equation on two unit coefficients is a signed relation
between two sources. Rounding mod-four residues to zero or a signed
unit solves all such equations over the integers and preserves parity.
Regions of sources linked by zero-target equations can be treated
independently when each meets at most one nonzero target. -/

namespace Jones.Khovanov.TwoPowerCongruence

open ComponentGraph (Connected)

/-- Source columns with a nonzero coefficient in a row. -/
def rowSources (a : Fin c → Int) : List (Fin c) :=
  (List.finRange c).filter fun s => a s != 0

theorem dot_rowSources (a x : Fin c → Int) :
    dot (rowSources a) a x = dot (List.finRange c) a x := by
  have every (cols : List (Fin c)) :
      dot (cols.filter fun s => a s != 0) a x = dot cols a x := by
    induction cols with
    | nil => rfl
    | cons s cols ih =>
      by_cases zero : a s = 0
      · simpa [dot,zero] using ih
      · simp only [dot] at ih ⊢
        simp [zero,ih]
  exact every _

private theorem dot_on_row_eq (a x y : Fin c → Int)
    (agree : ∀ s, a s ≠ 0 → x s = y s) :
    dot (List.finRange c) a x = dot (List.finRange c) a y := by
  unfold dot
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  by_cases zero : a s = 0
  · simp [zero]
  · rw [agree s zero]

private theorem dot_zero (a : Fin c → Int) : dot (List.finRange c) a (fun _ => 0) = 0 := by
  simp [dot,List.map_const',List.sum_replicate_int]

private def oddRepresentative (x : Int) : Int :=
  if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

private theorem round_congruent {x y : Int} (h : (4 : Int) ∣ x-y) :
    oddRepresentative x = oddRepresentative y := by
  have : x % 4 = y % 4 := by omega
  simp only [oddRepresentative,this]

private theorem round_neg (x : Int) : oddRepresentative (-x) = -oddRepresentative x := by
  unfold oddRepresentative
  rw [Int.neg_emod_eq_sub_emod,← Int.sub_emod_emod 4 x 4]
  have residues : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases residues with h | h | h | h <;> rw [h] <;> decide

private theorem round_parity (x : Int) : (2 : Int) ∣ x-oddRepresentative x := by
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,← Int.emod_emod_of_dvd x (by decide : (2 : Int) ∣ 4)]
  unfold oddRepresentative
  have residues : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases residues with h | h | h | h <;> rw [h] <;> decide

private theorem sign_of_unit {z : Int} (unit : z.natAbs ≤ 1) (nonzero : z ≠ 0) :
    z = 1 ∨ z = -1 := by omega

/-- At the given starting exponent, allow a singleton whose coefficient
is not divisible by the next power of two, or a pair with equal absolute
coefficients not divisible by the starting power of two. -/
def checkIncidenceColumn (baseExponent : Nat) (a : Fin c → Int) : Bool :=
  match rowSources a with
  | [] => true
  | [i] => a i % (2 : Int)^(baseExponent+1) != 0
  | [i,k] => ((a i).natAbs == (a k).natAbs) && (a i % (2 : Int)^baseExponent != 0)
  | _ => false

private theorem oddRepresentative_of_even {x : Int} (even : (2 : Int) ∣ x) :
    oddRepresentative x = 0 := by
  have first : x % 4 ≠ 1 := by omega
  have third : x % 4 ≠ 3 := by omega
  simp [oddRepresentative,first,third]

private theorem round_incidence_column (a x : Fin c → Int) (base : Nat)
    (checked : checkIncidenceColumn (base+1) a = true)
    (modular : (2 : Int)^(base+2) ∣ dot (List.finRange c) a x) :
    dot (List.finRange c) a (oddRepresentative ∘ x) = 0 := by
  rw [← dot_rowSources a x] at modular
  rw [← dot_rowSources a]
  cases shape : rowSources a with
  | nil => rfl
  | cons i rest =>
    rw [shape] at modular
    cases rest with
    | nil =>
      have bounded : ¬ (2 : Int)^(base+2) ∣ a i := by
        simpa only [checkIncidenceColumn,shape,bne_iff_ne,Int.dvd_iff_emod_eq_zero] using checked
      have scaled : (2 : Int)^((base+1)+1) ∣ a i*x i := by simpa [dot] using modular
      have even : (2 : Int) ∣ x i := by
        simpa only [Int.pow_one] using two_pow_dvd_of_mul_of_not_dvd (base+1) 1 (a i) (x i) bounded scaled
      simp [dot,oddRepresentative_of_even even]
    | cons k rest =>
      cases rest with
      | cons l rest => simp [checkIncidenceColumn,shape] at checked
      | nil =>
        have conditions : (a i).natAbs = (a k).natAbs ∧ ¬ (2 : Int)^(base+1) ∣ a i := by
          simpa only [checkIncidenceColumn,shape,Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne,
            Int.dvd_iff_emod_eq_zero] using checked
        have cancel (t : Int) (product : (2 : Int)^(base+2) ∣ a i*t) : (4 : Int) ∣ t :=
          two_pow_dvd_of_mul_of_not_dvd base 2 (a i) t conditions.2 product
        have equation : (2 : Int)^(base+2) ∣ a i*x i + a k*x k := by simpa [dot] using modular
        change a i * oddRepresentative (x i) + (a k * oddRepresentative (x k) + 0) = 0
        rcases Int.natAbs_eq_natAbs_iff.mp conditions.1.symm with same | opposite
        · rw [same,← Int.mul_add] at equation
          have pair := round_congruent (x := x i) (y := -(x k))
            (by simpa only [Int.sub_neg] using cancel _ equation)
          rw [round_neg] at pair
          rw [Int.add_zero,same,← Int.mul_add,show oddRepresentative (x i) + oddRepresentative (x k) = 0 by omega,
            Int.mul_zero]
        · rw [opposite,Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub] at equation
          have pair := round_congruent (cancel _ equation)
          rw [opposite,Int.neg_mul,Int.add_zero,pair,Int.add_right_neg]

private theorem checkIncidenceColumn_of_unit (a : Fin c → Int) (base : Nat)
    (unitMatrix : ∀ s, (a s).natAbs ≤ 1) (size : (rowSources a).length ≤ 2) :
    checkIncidenceColumn (base+1) a = true := by
  have sign (s : Fin c) (hs : s ∈ rowSources a) : a s = 1 ∨ a s = -1 :=
    sign_of_unit (unitMatrix s) (by simpa using (List.mem_filter.mp hs).2)
  have notDvd (s : Fin c) (hs : s ∈ rowSources a) (j : Nat) : ¬ (2 : Int)^(j+1) ∣ a s := by
    intro divides
    have two := Int.dvd_trans (two_pow_dvd_of_le (by omega : 1 ≤ j+1)) divides
    rcases sign s hs with h | h <;> rw [h] at two <;> omega
  cases shape : rowSources a with
  | nil => simp [checkIncidenceColumn,shape]
  | cons i rest =>
    have hi : i ∈ rowSources a := shape ▸ List.mem_cons_self
    cases rest with
    | nil =>
      simpa only [checkIncidenceColumn,shape,bne_iff_ne,Int.dvd_iff_emod_eq_zero] using notDvd i hi (base+1)
    | cons k rest =>
      have hk : k ∈ rowSources a := shape ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have empty : rest = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [shape,List.length_cons,List.length_cons] at size
        omega
      subst rest
      have same : (a i).natAbs = (a k).natAbs := by
        rcases sign i hi with h | h <;> rcases sign k hk with g | g <;> simp [h,g]
      simpa only [checkIncidenceColumn,shape,Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne,
        Int.dvd_iff_emod_eq_zero] using And.intro same (notDvd i hi base)

private theorem round_homogeneous (a x : Fin c → Int)
    (unitMatrix : ∀ s, (a s).natAbs ≤ 1) (size : (rowSources a).length ≤ 2)
    (modFour : (4 : Int) ∣ dot (List.finRange c) a x) :
    dot (List.finRange c) a (oddRepresentative ∘ x) = 0 :=
  round_incidence_column a x 0 (checkIncidenceColumn_of_unit a 0 unitMatrix size) modFour

private theorem round_pairing (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (base k : Nat) (checked : ∀ s, checkIncidenceColumn (base+1) (fun i => a i s) = true)
    (start : Soluble (base+1) (List.finRange r) a b)
    (exactPairings : ∀ w : Fin r → Int, (∀ i, (w i).natAbs ≤ 1) →
      (∀ s, dot (List.finRange r) w (fun i => a i s) = 0) →
        (2 : Int)^(base+k+1) ∣ dot (List.finRange r) w b)
    (w : Fin r → Int) (modular : ∀ s, (2 : Int)^(base+k+1) ∣ dot (List.finRange r) w (fun i => a i s)) :
    (2 : Int)^(base+k+1) ∣ dot (List.finRange r) w b := by
  induction k generalizing w with
  | zero => exact soluble_pairing_dvd (base+1) _ a b start w modular
  | succ k ih =>
    let rows := List.finRange r
    let z i := oddRepresentative (w i)
    let y i := (w i - z i) / 2
    have small (i : Fin r) : (z i).natAbs ≤ 1 := by
      unfold z oddRepresentative
      split <;> (try split) <;> decide
    have zero (s : Fin c) : dot rows z (fun i => a i s) = 0 := by
      rw [dot_comm]
      apply round_incidence_column _ w base (checked s)
      rw [dot_comm]
      exact Int.dvd_trans (two_pow_dvd_of_le (by omega : base+2 ≤ base+(k+1)+1)) (modular s)
    have eq (i : Fin r) : w i = z i + 2 * y i := by
      have even := Int.mul_ediv_cancel' (round_parity (w i))
      change 2 * y i = w i - z i at even
      omega
    have pairing (v : Fin r → Int) : dot rows w v = dot rows z v + 2 * dot rows y v := by
      rw [show w = (fun i => z i + 2 * y i) from funext eq,dot_add,dot_scale]
    have lower (s : Fin c) : (2 : Int)^(base+k+1) ∣ dot rows y (fun i => a i s) := by
      have divides := modular s
      rw [pairing,zero,Int.zero_add,show base+(k+1)+1 = (base+k+1)+1 by omega,
        Int.pow_succ ((2 : Int)) (base+k+1),Int.mul_comm _ 2,
        even_multiple_iff] at divides
      exact divides
    have byInduction := ih
      (fun z hz hzero => Int.dvd_trans (two_pow_dvd_of_le (by omega : base+k+1 ≤ base+(k+1)+1))
        (exactPairings z hz hzero))
      y lower
    have twice := (even_multiple_iff _ _).mpr byInduction
    rw [Int.mul_comm 2,← Int.pow_succ] at twice
    rw [pairing]
    exact Int.dvd_add (exactPairings z small zero) twice

/-- For checked incidence columns, solvability at the starting exponent
and pairings with small integral annihilators determine all higher lifts. -/
theorem soluble_checked_incidence_iff (a : Fin r → Fin c → Int) (b : Fin r → Int) (base k : Nat)
    (checked : ∀ s, checkIncidenceColumn (base+1) (fun i => a i s) = true) :
    Soluble (base+k+1) (List.finRange r) a b ↔ Soluble (base+1) (List.finRange r) a b ∧
      ∀ w : Fin r → Int, (∀ i, (w i).natAbs ≤ 1) →
        (∀ s, dot (List.finRange r) w (fun i => a i s) = 0) →
        (2 : Int)^(base+k+1) ∣ dot (List.finRange r) w b := by
  constructor
  · intro h
    obtain ⟨x,rows⟩ := h
    refine ⟨⟨x,fun i hi => Int.dvd_trans (two_pow_dvd_of_le (by omega : base+1 ≤ base+k+1))
      (rows i hi)⟩,?_⟩
    intro w _ zero
    exact soluble_pairing_dvd (base+k+1) _ a b ⟨x,rows⟩ w (fun s => by rw [zero]; exact Int.dvd_zero _)
  · rintro ⟨start,exactPairings⟩
    exact (soluble_iff_annihilator_dvd (base+k+1) a b).mpr
      (round_pairing a b base k checked start exactPairings)

/-- For unit incidence columns, the starting exponent is one. -/
theorem soluble_incidence_iff (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (incidence : ∀ s, (rowSources (fun i => a i s)).length ≤ 2)
    (k : Nat) :
    Soluble (k+1) (List.finRange r) a b ↔ Soluble 1 (List.finRange r) a b ∧
      ∀ w : Fin r → Int, (∀ i, (w i).natAbs ≤ 1) →
        (∀ s, dot (List.finRange r) w (fun i => a i s) = 0) →
        (2 : Int)^(k+1) ∣ dot (List.finRange r) w b := by
  simpa only [Nat.zero_add] using soluble_checked_incidence_iff a b 0 k
    (fun s => checkIncidenceColumn_of_unit _ 0 (fun i => unitMatrix i s) (incidence s))

/-- A finite threshold at or above the starting exponent gives an
integral left annihilator detecting failure at the next exponent. -/
theorem threshold_checked_incidence_obstruction (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (base : Nat) (checked : ∀ s, checkIncidenceColumn (base+1) (fun i => a i s) = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    ∃ w : Fin r → Int, (∀ i, (w i).natAbs ≤ 1) ∧
      (∀ s, dot (List.finRange r) w (fun i => a i s) = 0) ∧
      (2 : Int)^e ∣ dot (List.finRange r) w b ∧
      ¬ (2 : Int)^(e+1) ∣ dot (List.finRange r) w b := by
  have endpoint := (threshold_eq_some_iff e r c a b).mp finite
  have start := (threshold_valid (base+1) r c a b).mpr (by rw [finite]; exact started)
  have exponent : base + (e-base) + 1 = e+1 := by omega
  have fails : ¬ ∀ w : Fin r → Int, (∀ i, (w i).natAbs ≤ 1) →
      (∀ s, dot (List.finRange r) w (fun i => a i s) = 0) →
      (2 : Int)^(e+1) ∣ dot (List.finRange r) w b :=
    fun all => endpoint.2 (by
      have lift := (soluble_checked_incidence_iff a b base (e-base) checked).mpr
        ⟨start,by simpa only [exponent] using all⟩
      simpa only [exponent] using lift)
  obtain ⟨w,hw⟩ := Classical.not_forall.mp fails
  have unit : ∀ i, (w i).natAbs ≤ 1 := Classical.byContradiction fun miss => hw (fun h => (miss h).elim)
  have zero : ∀ s, dot (List.finRange r) w (fun i => a i s) = 0 :=
    Classical.byContradiction fun miss => hw (fun _ h => (miss h).elim)
  have divides := soluble_pairing_dvd e _ a b endpoint.1 w (fun s => by rw [zero]; exact Int.dvd_zero _)
  exact ⟨w,unit,zero,divides,fun h => hw (fun _ _ => h)⟩

theorem threshold_incidence_obstruction (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (incidence : ∀ s, (rowSources (fun i => a i s)).length ≤ 2)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    ∃ w : Fin r → Int, (∀ i, (w i).natAbs ≤ 1) ∧
      (∀ s, dot (List.finRange r) w (fun i => a i s) = 0) ∧
      (2 : Int)^e ∣ dot (List.finRange r) w b ∧
      ¬ (2 : Int)^(e+1) ∣ dot (List.finRange r) w b :=
  threshold_checked_incidence_obstruction a b 0
    (fun s => checkIncidenceColumn_of_unit _ 0 (fun i => unitMatrix i s) (incidence s)) e finite positive

private theorem dot_unit_le_abs_sum (xs : List ι) (a b : ι → Int)
    (unitA : ∀ i, (a i).natAbs ≤ 1) :
    (dot xs a b).natAbs ≤ (xs.map fun i => (b i).natAbs).sum := by
  induction xs with
  | nil => simp [dot]
  | cons i xs ih =>
    change (a i * b i + dot xs a b).natAbs ≤ (b i).natAbs + (xs.map fun k => (b k).natAbs).sum
    have entry : (a i * b i).natAbs ≤ (b i).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (unitA i)) (by simp)
    have bound := Int.natAbs_add_le (a i * b i) (dot xs a b)
    omega

private theorem targetL1Norm_eq_nonzeroCount (b : Fin r → Int) (unitTarget : ∀ i, (b i).natAbs ≤ 1) :
    targetL1Norm b = nonzeroCount b := by
  have count (xs : List (Fin r)) :
      (xs.map fun i => (b i).natAbs).sum = (xs.filter fun i => b i != 0).length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      by_cases zero : b i = 0
      · simp [zero,ih]
      · have unit := unitTarget i
        have nonzero : (b i).natAbs ≠ 0 := fun h => zero (Int.natAbs_eq_zero.mp h)
        have one : (b i).natAbs = 1 := by omega
        simp [zero,one,ih,Nat.add_comm]
  exact count _

theorem threshold_checked_incidence_weight_bound (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (base : Nat)
    (checked : ∀ s, checkIncidenceColumn (base+1) (fun i => a i s) = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ targetL1Norm b := by
  obtain ⟨w,unit,_,divides,fails⟩ := threshold_checked_incidence_obstruction a b base checked e finite started
  let value := dot (List.finRange r) w b
  have nonzero : value ≠ 0 := fun h =>
    fails (show (2 : Int)^(e+1) ∣ value by rw [h]; exact Int.dvd_zero _)
  have order : 2^e ≤ value.natAbs := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (fun h => nonzero (Int.natAbs_eq_zero.mp h)))
    (by simpa only [Int.natAbs_pow,show (2 : Int).natAbs = 2 by decide] using Int.natAbs_dvd_natAbs.mpr divides)
  exact Nat.le_trans order (dot_unit_le_abs_sum (List.finRange r) w b unit)

theorem threshold_checked_incidence_order_bound (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitTarget : ∀ i, (b i).natAbs ≤ 1) (base : Nat)
    (checked : ∀ s, checkIncidenceColumn (base+1) (fun i => a i s) = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ nonzeroCount b :=
  (targetL1Norm_eq_nonzeroCount b unitTarget) ▸
    threshold_checked_incidence_weight_bound a b base checked e finite started

theorem threshold_incidence_order_bound (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (incidence : ∀ s, nonzeroCount (fun i => a i s) ≤ 2)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    2^e ≤ nonzeroCount b :=
  threshold_checked_incidence_order_bound a b unitTarget 0
    (fun s => checkIncidenceColumn_of_unit _ 0 (fun i => unitMatrix i s) (incidence s)) e finite positive

/-- Incidence check, nonzero target count, and absolute target weight
among active components. -/
structure IncidenceProfile where
  checked : Bool
  maxTargets : Nat
  maxTargetWeight : Nat
  deriving Repr

/-- Check the incidence shape only in components meeting the target. -/
def activeIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let blocks := activeSupportBlocks a b
  ⟨blocks.all (fun B => (List.finRange (blockColumns c B).length).all fun s =>
    checkIncidenceColumn baseExponent (fun i => blockMatrix a B i s)),
    (blocks.map fun B => nonzeroCount (blockTarget b B)).foldr max 0,
    (blocks.map fun B => targetL1Norm (blockTarget b B)).foldr max 0⟩

theorem threshold_checked_incidence_weight_bound_of_active_blocks (a : Fin r → Fin c → Int)
    (b : Fin r → Int) (base : Nat) (checked : (activeIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (activeIncidenceProfile a b (base+1)).maxTargetWeight := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  simp only [activeIncidenceProfile] at checked
  have onColumn (s : Fin (blockColumns c B).length) :=
    List.all_eq_true.mp (List.all_eq_true.mp checked B active) s (List.mem_finRange s)
  exact Nat.le_trans (threshold_checked_incidence_weight_bound (blockMatrix a B) (blockTarget b B)
    base onColumn e exactThreshold started) (targetWeight_blockTarget_le_active a b active)

theorem threshold_checked_incidence_order_bound_of_active_blocks (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitTarget : ∀ i, (b i).natAbs ≤ 1) (base : Nat)
    (checked : (activeIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (activeIncidenceProfile a b (base+1)).maxTargets := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  simp only [activeIncidenceProfile] at checked
  have onBlock := List.all_eq_true.mp checked B active
  have onColumn (s : Fin (blockColumns c B).length) :=
    List.all_eq_true.mp onBlock s (List.mem_finRange s)
  exact Nat.le_trans (threshold_checked_incidence_order_bound (blockMatrix a B) (blockTarget b B)
    (blockTarget_unit b B unitTarget) base onColumn e exactThreshold started)
    (nonzeroCount_blockTarget_le_active a b active)

/-- In the component attaining a finite positive threshold, the number
of nonzero targets bounds the order when each column is a signed incidence. -/
theorem threshold_incidence_order_bound_of_active_blocks (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (incidence : activeSupportMaxColumnSupport a b ≤ 2)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    2^e ≤ activeSupportTargetCount a b := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  obtain ⟨matrixUnit,targetUnit⟩ := blockSystem_unit a b B unitMatrix unitTarget
  have width := Nat.le_trans (maxColumnSupport_block_le_active a b active) incidence
  exact Nat.le_trans (threshold_incidence_order_bound (blockMatrix a B) (blockTarget b B)
    matrixUnit targetUnit (fun s => Nat.le_trans (nonzeroCount_column_le_max (blockMatrix a B) s) width)
    e exactThreshold positive) (nonzeroCount_blockTarget_le_active a b active)

private def zeroTargetMatrix (a : Fin r → Fin c → Int) (b : Fin r → Int) : Fin r → Fin c → Int :=
  fun i s => if b i = 0 then a i s else 0

/-- Connectivity through only the zero-target equations. -/
def ZeroTargetConnected (a : Fin r → Fin c → Int) (b : Fin r → Int) (s t : Fin c) : Prop :=
  Connected (supportEdges (zeroTargetMatrix a b)) (1,s.val) (1,t.val)

/-- No component linked by zero-target rows meets two distinct
nonzero-target equations. -/
def ZeroTargetSeparates (a : Fin r → Fin c → Int) (b : Fin r → Int) : Prop :=
  ∀ i j s t, b i ≠ 0 → b j ≠ 0 → a i s ≠ 0 → a j t ≠ 0 → ZeroTargetConnected a b s t → i = j

private theorem zero_target_relation (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {i : Fin r} (zero : b i = 0) {s t : Fin c} (first : a i s ≠ 0) (second : a i t ≠ 0) :
    ZeroTargetConnected a b s t :=
  .trans (.symm (.edge (supportEdge_of_nonzero (a := zeroTargetMatrix a b)
    (i := i) (s := s) (by simpa [zeroTargetMatrix,zero] using first))))
    (.edge (supportEdge_of_nonzero (a := zeroTargetMatrix a b) (i := i) (s := t)
    (by simpa [zeroTargetMatrix,zero] using second)))

private def rowRegion (a : Fin r → Fin c → Int) (b : Fin r → Int) (i : Fin r) (s : Fin c) : Prop :=
  ∃ t, a i t ≠ 0 ∧ ZeroTargetConnected a b t s

private theorem sum_row_solutions (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (rounded : Fin r → Fin c → Int) (coeff : Fin r → Int) (rows : List (Fin r)) (nodup : rows.Nodup)
    (odd : ∀ i ∈ rows, coeff i % 2 = 1)
    (isolated : ∀ i ∈ rows, ∀ k, dot (List.finRange c) (a k) (rounded i) = if i = k then coeff i else 0) :
    ∃ m : Int, m % 2 = 1 ∧ ∃ x : Fin c → Int,
      ∀ k, dot (List.finRange c) (a k) x = m * (if k ∈ rows then b k else 0) := by
  induction rows with
  | nil =>
    exact ⟨1,by decide,fun _ => 0,fun _ => by simp [dot_zero]⟩
  | cons i rows ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nodup
    obtain ⟨m,hm,x,eq⟩ := ih distinct
      (fun j hj => odd j (List.mem_cons_of_mem _ hj))
      (fun j hj => isolated j (List.mem_cons_of_mem _ hj))
    have modCoeff := odd i List.mem_cons_self
    refine ⟨m * coeff i,by simp [Int.mul_emod,hm,modCoeff],
      fun s => coeff i * x s + (m * b i) * rounded i s,fun k => ?_⟩
    rw [dot_add_right,dot_scale_right,dot_scale_right,eq,isolated i List.mem_cons_self]
    by_cases same : k = i
    · subst k
      simp only [absent,ite_false,Int.mul_zero,ite_true,Int.zero_add,List.mem_cons_self]
      ac_rfl
    · have flipped : i ≠ k := Ne.symm same
      simp only [flipped,ite_false,Int.mul_zero,Int.add_zero,List.mem_cons,same,false_or]
      rw [← Int.mul_assoc,Int.mul_comm (coeff i) m]

private theorem odd_denominator_of_separated_parity_lift (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (separate : ZeroTargetSeparates a b) {x f : Fin c → Int}
    (sol : ∀ i ∈ List.finRange r, (2 : Int) ∣ b i - dot (List.finRange c) (a i) x)
    (parity : ∀ s, (2 : Int) ∣ x s - f s)
    (homogeneous : ∀ i, b i = 0 → dot (List.finRange c) (a i) f = 0) :
    SolubleWithOddDenominator (List.finRange r) a b := by
  classical
  let rounded (i : Fin r) (s : Fin c) := if rowRegion a b i s then f s else 0
  let coeff (i : Fin r) := dot (List.finRange c) (a i) f
  let rows := (List.finRange r).filter fun i => b i != 0
  have row_mem (i : Fin r) : i ∈ rows ↔ b i ≠ 0 := by simp [rows]
  have odd (i : Fin r) (hi : i ∈ rows) : coeff i % 2 = 1 := by
    have d := sol i (List.mem_finRange i)
    have same := dot_mod_right (List.finRange c) 2 (a i) x f (fun s _ => parity s)
    have target := oddTarget i ((row_mem i).mp hi)
    change dot (List.finRange c) (a i) f % 2 = 1
    omega
  have isolated (i : Fin r) (hi : i ∈ rows) (k : Fin r) :
      dot (List.finRange c) (a k) (rounded i) = if i = k then coeff i else 0 := by
    by_cases same : i = k
    · subst k
      simp only [ite_true,coeff]
      apply dot_on_row_eq
      intro s hs
      exact ite_eq_left ⟨s,hs,.refl _⟩
    · rw [ite_eq_right same]
      by_cases zero : b k = 0
      · by_cases touches : ∃ t, a k t ≠ 0 ∧ rowRegion a b i t
        · obtain ⟨t,kt,root,hit,path⟩ := touches
          have rowEq : dot (List.finRange c) (a k) (rounded i) = coeff k :=
            dot_on_row_eq _ _ _ (fun s ks =>
              ite_eq_left ⟨root,hit,.trans path (zero_target_relation a b zero kt ks)⟩)
          exact rowEq.trans (homogeneous k zero)
        · rw [dot_on_row_eq (a k) (rounded i) (fun _ => 0) (fun s hs =>
            ite_eq_right (fun linked => touches ⟨s,hs,linked⟩)),dot_zero]
      · rw [dot_on_row_eq (a k) (rounded i) (fun _ => 0) (fun s hs =>
          ite_eq_right (fun ⟨t,ht,path⟩ => same (separate i k t s ((row_mem i).mp hi) zero ht hs path))),dot_zero]
  obtain ⟨m,hm,y,eq⟩ :=
    sum_row_solutions a b rounded coeff rows ((List.nodup_finRange r).filter _) odd isolated
  refine ⟨m,y,hm,fun k _ => ?_⟩
  by_cases zero : b k = 0 <;> simpa [row_mem,zero] using eq k

/-- A mod-four solution lifts with an odd denominator if unit zero-target
rows have at most two sources and the relations they impose separate
the nonzero targets. The latter must be odd. -/
theorem odd_denominator_of_separated_zero_target_pairs (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (pairs : ∀ i, b i = 0 → (rowSources (a i)).length ≤ 2)
    (separate : ZeroTargetSeparates a b)
    (modFour : Soluble 2 (List.finRange r) a b) :
    SolubleWithOddDenominator (List.finRange r) a b := by
  obtain ⟨x,sol⟩ := modFour
  apply odd_denominator_of_separated_parity_lift a b oddTarget separate
    (x := x) (f := oddRepresentative ∘ x)
  · intro i hi
    exact Int.dvd_trans (by decide : (2 : Int) ∣ (2 : Int)^2) (sol i hi)
  · exact fun s => round_parity (x s)
  · intro i zero
    have mod : (4 : Int) ∣ dot (List.finRange c) (a i) x := by
      have d := sol i (List.mem_finRange i)
      simpa [zero] using d
    exact round_homogeneous (a i) x (unitMatrix i) (pairs i zero) mod

private theorem unit_mul_mod_two {a : Int} (sign : a = 1 ∨ a = -1) (x : Int) :
    (a * x) % 2 = x % 2 := by
  rcases sign with rfl | rfl <;> simp [Int.neg_one_mul]

private theorem pair_parities {a b x y : Int} (first : a = 1 ∨ a = -1) (second : b = 1 ∨ b = -1)
    (even : (2 : Int) ∣ a*x + b*y) : x % 2 = y % 2 := by
  have residue := Int.dvd_iff_emod_eq_zero.mp even
  rw [Int.add_emod,unit_mul_mod_two first,unit_mul_mod_two second] at residue
  omega

private theorem signed_parity {g : Int} (odd : g % 2 = 1) (x : Int) :
    (2 : Int) ∣ x - g * (x % 2) := by
  rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod,odd,Int.one_mul]
  simp

private theorem signed_parity_homogeneous (a x g : Fin c → Int)
    (unitMatrix : ∀ s, (a s).natAbs ≤ 1) (size : (rowSources a).length ≤ 2)
    (even : (2 : Int) ∣ dot (List.finRange c) a x)
    (homogeneous : dot (List.finRange c) a g = 0) :
    dot (List.finRange c) a (fun s => g s * (x s % 2)) = 0 := by
  rw [← dot_rowSources a x] at even
  rw [← dot_rowSources a g] at homogeneous
  rw [← dot_rowSources a]
  have sign (s : Fin c) (hs : s ∈ rowSources a) : a s = 1 ∨ a s = -1 :=
    sign_of_unit (unitMatrix s) (by simpa using (List.mem_filter.mp hs).2)
  cases eq : rowSources a with
  | nil => rfl
  | cons s cols =>
    have ss := sign s (eq ▸ List.mem_cons_self)
    rw [eq] at even homogeneous
    cases cols with
    | nil =>
      change (2 : Int) ∣ a s*x s + 0 at even
      have evenX := Int.dvd_iff_emod_eq_zero.mp even
      rw [Int.add_zero,unit_mul_mod_two ss] at evenX
      change a s * (g s * (x s % 2)) + 0 = 0
      simp [evenX]
    | cons t cols =>
      have ts := sign t (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have empty : cols = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [eq,List.length_cons,List.length_cons] at size
        omega
      subst cols
      change (2 : Int) ∣ a s*x s + (a t*x t + 0) at even
      have agree := pair_parities ss ts (by simpa only [Int.add_zero] using even)
      change a s*g s + (a t*g t + 0) = 0 at homogeneous
      change a s * (g s * (x s % 2)) + (a t * (g t * (x t % 2)) + 0) = 0
      rw [agree,← Int.mul_assoc,← Int.mul_assoc,Int.add_zero,← Int.add_mul]
      simp only [Int.add_zero] at homogeneous
      rw [homogeneous,Int.zero_mul]

/-- If the homogeneous pair rows admit a simultaneous assignment
of odd coordinates, the separated system lifts from modulus two. -/
theorem odd_denominator_of_separated_balanced_zero_target_pairs (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (pairs : ∀ i, b i = 0 → (rowSources (a i)).length ≤ 2)
    (separate : ZeroTargetSeparates a b)
    (g : Fin c → Int) (oddSigns : ∀ s, g s % 2 = 1)
    (balances : ∀ i, b i = 0 → dot (List.finRange c) (a i) g = 0)
    (modTwo : Soluble 1 (List.finRange r) a b) : SolubleWithOddDenominator (List.finRange r) a b := by
  obtain ⟨x,sol⟩ := modTwo
  apply odd_denominator_of_separated_parity_lift a b oddTarget separate
    (x := x) (f := fun s => g s * (x s % 2)) sol (fun s => signed_parity (oddSigns s) (x s))
  intro i zero
  have even : (2 : Int) ∣ dot (List.finRange c) (a i) x := by simpa [zero] using sol i (List.mem_finRange i)
  exact signed_parity_homogeneous (a i) x g (unitMatrix i) (pairs i zero) even (balances i zero)

/-- Check row size and separation of the nonzero equations by the
zero-target support graph. -/
def checkSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int) : Bool :=
  let rows := List.finRange r
  (rows.all fun i => b i != 0 || decide ((rowSources (a i)).length ≤ 2)) &&
    ((supportBlocks (zeroTargetMatrix a b)).all fun B =>
      decide ((rows.filter fun i => b i != 0 && (blockColumns c B).any fun s => a i s != 0).length ≤ 1))

theorem separated_zero_target_pair_conditions (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (checked : checkSeparatedZeroTargetPairs a b = true) :
    (∀ i, b i = 0 → (rowSources (a i)).length ≤ 2) ∧ ZeroTargetSeparates a b := by
  simp only [checkSeparatedZeroTargetPairs,Bool.and_eq_true] at checked
  obtain ⟨short,disjoint⟩ := checked
  have pairs (i : Fin r) (zero : b i = 0) : (rowSources (a i)).length ≤ 2 := by
    simpa [zero] using List.all_eq_true.mp short i (List.mem_finRange i)
  have separate : ZeroTargetSeparates a b := by
    intro i j s t bi bj ais ajt path
    obtain ⟨B,hB,hs,ht⟩ := connected_columns_in_supportBlock (zeroTargetMatrix a b) path
    let active := (List.finRange r).filter fun k =>
      b k != 0 && (blockColumns c B).any fun u => a k u != 0
    have size : active.length ≤ 1 := of_decide_eq_true (List.all_eq_true.mp disjoint B hB)
    have incident (k : Fin r) (bk : b k ≠ 0) (u : Fin c) (hu : u ∈ blockColumns c B)
        (aku : a k u ≠ 0) : k ∈ active :=
      List.mem_filter.mpr ⟨List.mem_finRange _,by
        rw [Bool.and_eq_true]
        exact ⟨by simpa using bk,List.any_eq_true.mpr ⟨u,hu,by simpa using aku⟩⟩⟩
    have ti := incident i bi s hs ais
    have tj := incident j bj t ht ajt
    have positive := List.length_pos_of_mem ti
    obtain ⟨k,single⟩ := List.length_eq_one_iff.mp (by omega : active.length = 1)
    exact (List.mem_singleton.mp (single ▸ ti)).trans (List.mem_singleton.mp (single ▸ tj)).symm
  exact ⟨pairs,separate⟩

theorem threshold_none_of_checkSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (checked : checkSeparatedZeroTargetPairs a b = true)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (modFour : Soluble 2 (List.finRange r) a b) : threshold r c a b = none := by
  obtain ⟨pairs,separate⟩ := separated_zero_target_pair_conditions a b checked
  exact (threshold_none_iff r c a b).mpr
    (odd_denominator_of_separated_zero_target_pairs a b unitMatrix oddTarget pairs separate modFour)

end Jones.Khovanov.TwoPowerCongruence
