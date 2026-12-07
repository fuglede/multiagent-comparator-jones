import Proofs.FourStrandFoldKernelBurau

/-!
# Detection for a product of two folding-kernel powers

The four trace-compatible cases in the forward order and every case
in the reverse order are cyclically equivalent to a seed with a power
of the first kernel generator as its only correction.
-/

namespace Jones.TL₄

open ArtinWord (ofWord ofWord_append Cyclic conjugate conjugate_mul conjugate_inv
  conjugate_eq_iff conjugate_mul_self mul_assoc mul_one one_mul mul_inv inv_mul inv_mul_rev inv_inv)

local notation "X" => foldKernelFirst
local notation "Y" => foldKernelSecond
private abbrev r := ofWord (fifthPowerReferenceSeed .positive)
private abbrev firstPower (s : Sign) (n : Nat) := ofWord (List.replicate n (foldKernelFirstWord s)).flatten
private abbrev secondPower (s : Sign) (n : Nat) := ofWord (List.replicate n (foldKernelSecondWord s)).flatten

private theorem firstPower_succ (s : Sign) (n : Nat) :
    firstPower s (n+1) = ofWord (foldKernelFirstWord s)*firstPower s n := by
  change ofWord (List.replicate (n+1) (foldKernelFirstWord s)).flatten = _
  rw [List.replicate_succ,List.flatten_cons,ofWord_append]

private theorem secondPower_one : secondPower .positive 1 = Y := by
  change ofWord (foldKernelSecondWord .positive) = Y
  exact ofWord_foldKernelSecondWord .positive

private def FirstPower (u : ArtinWord 3) : Prop := ∃ s n, u = firstPower s n

private theorem firstPower_mem (s : Sign) (n : Nat) : FirstPower (firstPower s n) := ⟨s,n,rfl⟩

private theorem firstPower_x : FirstPower X := by
  refine ⟨.positive,1,?_⟩
  exact (ofWord_foldKernelFirstWord .positive).symm

private theorem firstPower_prepend {u : ArtinWord 3} (hu : FirstPower u) (s : Sign) :
    FirstPower (ofWord (foldKernelFirstWord s)*u) := by
  obtain ⟨h,n,rfl⟩ := hu
  by_cases same : s = h
  · subst h
    exact ⟨s,n+1,(firstPower_succ s n).symm⟩
  cases n with
  | zero =>
    refine ⟨s,1,?_⟩
    rw [firstPower_succ]
    rfl
  | succ n =>
    refine ⟨h,n,?_⟩
    rw [firstPower_succ,← mul_assoc,ofWord_foldKernelFirstWord,ofWord_foldKernelFirstWord]
    cases s <;> cases h <;> simp_all

private theorem FirstPower.mul {u v : ArtinWord 3} (hu : FirstPower u) (hv : FirstPower v) :
    FirstPower (u*v) := by
  obtain ⟨s,n,rfl⟩ := hu
  induction n with
  | zero =>
    change FirstPower (1*v)
    rwa [one_mul]
  | succ n ih =>
    rw [firstPower_succ,mul_assoc]
    exact firstPower_prepend ih s

private theorem conjugate_self_inv : conjugate r X⁻¹ = Y⁻¹*(X*X) := by
  have action : conjugate r X = X⁻¹*(X⁻¹*Y) := foldKernel_positiveReference_conjugation.1
  rw [conjugate_inv,action,inv_mul_rev,inv_mul_rev,inv_inv,mul_assoc]

private theorem reference_second_inv : conjugate r Y⁻¹ = X := by
  have action : conjugate r Y = X⁻¹ := foldKernel_positiveReference_conjugation.2
  rw [conjugate_inv,action,inv_inv]

private theorem r_mul (v : ArtinWord 3) : r*v = conjugate r v*r :=
  (conjugate_mul_self r v).symm

private theorem cyclic_conjugate (a q : ArtinWord 3) : Cyclic a (conjugate q a) :=
  (Cyclic.of_intertwiner (conjugate_mul_self q a)).symm

private theorem cycle_of_second_one (u : ArtinWord 3) (hu : FirstPower u) :
    ∃ k, FirstPower k ∧ Cyclic ((u*Y)*r) (k*r) := by
  refine ⟨(X*u)*(X*X), (firstPower_x.mul hu).mul (firstPower_x.mul firstPower_x),?_⟩
  have move := cyclic_conjugate ((u*Y)*r) X
  have eq : conjugate X ((u*Y)*r) = ((X*u)*(X*X))*r := by
    change (X*((u*Y)*r))*X⁻¹ = _
    simp only [mul_assoc]
    rw [r_mul X⁻¹,conjugate_self_inv]
    simp only [mul_assoc]
    rw [← mul_assoc Y Y⁻¹,mul_inv,one_mul]
  rwa [eq] at move

private theorem cycle_of_first_inverse (s : Sign) (n : Nat) :
    ∃ k, FirstPower k ∧ Cyclic ((X⁻¹*secondPower s n)*r) (k*r) := by
  let rest := secondPower s n*Y⁻¹
  refine ⟨(X*X)*(firstPower s.flip n*X),
    (firstPower_x.mul firstPower_x).mul ((firstPower_mem s.flip n).mul firstPower_x),?_⟩
  have move := cyclic_conjugate ((X⁻¹*secondPower s n)*r) X
  have push : conjugate X ((X⁻¹*secondPower s n)*r) = rest*((X*X)*r) := by
    change (X*((X⁻¹*secondPower s n)*r))*X⁻¹ = _
    simp only [mul_assoc,rest]
    rw [← mul_assoc X X⁻¹,mul_inv,one_mul,r_mul X⁻¹,conjugate_self_inv]
    simp only [mul_assoc]
  have rotate := Cyclic.cycle rest ((X*X)*r)
  have pull : ((X*X)*r)*rest = ((X*X)*(firstPower s.flip n*X))*r := by
    rw [mul_assoc,r_mul rest]
    dsimp only [rest]
    rw [conjugate_mul,reference_second_inv]
    have hp : conjugate r (secondPower s n) = firstPower s.flip n :=
      positiveReference_conjugate_secondWord_power s n
    rw [hp,← mul_assoc]
  rw [push] at move
  rw [pull] at rotate
  exact move.trans rotate

private theorem cycle_of_second_first (s h : Sign) (n m : Nat) :
    ∃ k, FirstPower k ∧ Cyclic ((secondPower h m*firstPower s n)*r) (k*r) := by
  refine ⟨firstPower s n*firstPower h.flip m,(firstPower_mem s n).mul (firstPower_mem h.flip m),?_⟩
  have move := Cyclic.cycle (secondPower h m) (firstPower s n*r)
  have hp : conjugate r (secondPower h m) = firstPower h.flip m :=
    positiveReference_conjugate_secondWord_power h m
  rwa [← mul_assoc (secondPower h m),mul_assoc (firstPower s n),r_mul (secondPower h m),hp,← mul_assoc] at move

private theorem detect_firstPower_cycle (v : BraidWord 3) {k : ArtinWord 3}
    (hk : FirstPower k) (cycle : Cyclic (ofWord v) (k*r))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  obtain ⟨s,n,rfl⟩ := hk
  let target := (List.replicate n (foldKernelFirstWord s)).flatten ++ fifthPowerReferenceSeed .positive
  have changeSeed : Cyclic (ofWord v) (ofWord target) := cycle
  have move := signedFullTwist_power_markov_of_cyclic changeSeed (-2) 5
  exact move.trans (normalized_fifthPower_isUnknot_of_first_kernel_power
    target s n (ofWord_append _ _) ((jonesCoefficient_markov move).symm.trans unit))

private theorem secondPower_generated (s : Sign) (n : Nat) : GeneratedFoldKernel (secondPower s n) := by
  induction n with
  | zero => exact .one
  | succ n ih =>
    change GeneratedFoldKernel (ofWord (List.replicate (n+1) (foldKernelSecondWord s)).flatten)
    rw [List.replicate_succ,List.flatten_cons,ofWord_append,ofWord_foldKernelSecondWord]
    cases s
    · exact .mul .second ih
    · exact .mul (.inv .second) ih

/-- The normalized fifth power has unknot closure when it has unit Jones
and its seed factor is a power of the first kernel generator followed
by a power of the second. -/
theorem normalized_fifthPower_isUnknot_of_twoRun_kernel_factor
    (v : BraidWord 3) (s h : Sign) (n m : Nat)
    (factor : ofWord v = ofWord (twoRunKernelSeed s h n m))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  have seedFactor : ofWord (twoRunKernelSeed s h n m) = (firstPower s n*secondPower h m)*r := by
    simp only [twoRunKernelSeed,ofWord_append,mul_assoc]
  have ofSeed : Cyclic (ofWord v) (ofWord (twoRunKernelSeed s h n m)) := factor ▸ .refl _
  have move := signedFullTwist_power_markov_of_cyclic ofSeed (-2) 5
  have concreteUnit := (jonesCoefficient_markov move).symm.trans unit
  have trace := (normalized_fifthPower_unitJones_iff_standardTrace_of_kernel_factor
    .positive (twoRunKernelSeed s h n m)
    ((foldKernelFirstWord_power_generated s n).mul (secondPower_generated h m)) seedFactor).mp concreteUnit
  have exponents := twoRunKernelSeed_trace_exponents s h n m trace
  have wordEq := factor.trans seedFactor
  rcases exponents with hp | hp | hq | hq
  · have zero : n = 0 := by cases s <;> simp [Sign.exponent] at hp <;> omega
    subst n
    change ofWord v = (1*secondPower h m)*r at wordEq
    rw [one_mul] at wordEq
    exact normalized_fifthPower_isUnknot_of_second_kernel_power v h m wordEq unit
  · have neg : s = .negative ∧ n = 1 := by cases s <;> simp [Sign.exponent] at hp ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := neg
    have firstInv : firstPower .negative 1 = X⁻¹ := ofWord_foldKernelFirstWord .negative
    rw [firstInv] at wordEq
    obtain ⟨k,hk,cycle⟩ := cycle_of_first_inverse h m
    rw [← wordEq] at cycle
    exact detect_firstPower_cycle v hk cycle unit
  · have zero : m = 0 := by cases h <;> simp [Sign.exponent] at hq <;> omega
    subst m
    change ofWord v = (firstPower s n*1)*r at wordEq
    rw [mul_one] at wordEq
    exact normalized_fifthPower_isUnknot_of_first_kernel_power v s n wordEq unit
  · have pos : h = .positive ∧ m = 1 := by cases h <;> simp [Sign.exponent] at hq ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := pos
    rw [secondPower_one] at wordEq
    obtain ⟨k,hk,cycle⟩ := cycle_of_second_one _ (firstPower_mem s n)
    rw [← wordEq] at cycle
    exact detect_firstPower_cycle v hk cycle unit

/-- The reverse product order reduces to a first-generator power without
any trace classification. -/
theorem normalized_fifthPower_isUnknot_of_reverse_twoRun_kernel_factor
    (v : BraidWord 3) (s h : Sign) (n m : Nat)
    (factor : ofWord v = (ofWord (List.replicate m (foldKernelSecondWord h)).flatten *
      ofWord (List.replicate n (foldKernelFirstWord s)).flatten)*ofWord (fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  obtain ⟨k,hk,cycle⟩ := cycle_of_second_first s h n m
  rw [← factor] at cycle
  exact detect_firstPower_cycle v hk cycle unit

/-- The same two-run exclusion holds for the negative reference and
either order of the mirrored generators. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_twoRun_kernel_factor
    (v : BraidWord 3) (s h : Sign) (n m : Nat)
    (factor : ofWord (v.map Crossing.mirror) = ofWord (twoRunKernelSeed s h n m) ∨
      ofWord (v.map Crossing.mirror) = (ofWord (List.replicate m (foldKernelSecondWord h)).flatten *
        ofWord (List.replicate n (foldKernelFirstWord s)).flatten)*ofWord (fifthPowerReferenceSeed .positive))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro target targetUnit
  rcases factor with forward | backward
  · exact normalized_fifthPower_isUnknot_of_twoRun_kernel_factor
      (v.map Crossing.mirror) s h n m forward targetUnit
  · exact normalized_fifthPower_isUnknot_of_reverse_twoRun_kernel_factor
      (v.map Crossing.mirror) s h n m backward targetUnit

end Jones.TL₄
