import Proofs.JonesTwistBounds
import Proofs.KhovanovAdequacy

/-!
# Unit Jones polynomials among signed twists

Quantum parity fixes the parity of every unit twist exponent.
Rebasing by a block of negative crossings lets the natural-number
twist recurrence compare arbitrary integer exponents.
-/

namespace Jones

/-- Insert the indicated signed power of one generator. -/
def signedTwistWord (front back : BraidWord n) (i : Fin n) (k : Int) : BraidWord n :=
  front ++ List.replicate k.natAbs ⟨i,if 0 ≤ k then .positive else .negative⟩ ++ back

private theorem mixedTwists_cancel (front back : BraidWord n) (i : Fin n) (a b : Nat) :
    MarkovEquivalent
      ⟨n,front ++ List.replicate a ⟨i,.negative⟩ ++ List.replicate b ⟨i,.positive⟩ ++ back⟩
      ⟨n,front ++ List.replicate (a-b) ⟨i,.negative⟩ ++ List.replicate (b-a) ⟨i,.positive⟩ ++ back⟩ := by
  induction a generalizing b with
  | zero =>
    simp
    exact .refl _
  | succ a ih =>
    cases b with
    | zero =>
      simp
      exact .refl _
    | succ b =>
      let u := front ++ List.replicate a (⟨i,.negative⟩ : Crossing n)
      let v := List.replicate b (⟨i,.positive⟩ : Crossing n) ++ back
      have step := MarkovEquivalent.step (.artin (BraidStep.context u v (BraidStep.cancel i .negative)))
      have one : MarkovEquivalent
          ⟨n,front ++ List.replicate (a+1) ⟨i,.negative⟩ ++ List.replicate (b+1) ⟨i,.positive⟩ ++ back⟩
          ⟨n,front ++ List.replicate a ⟨i,.negative⟩ ++ List.replicate b ⟨i,.positive⟩ ++ back⟩ := by
        rw [List.replicate_succ' (a := (⟨i,.negative⟩ : Crossing n)),
          List.replicate_succ (a := (⟨i,.positive⟩ : Crossing n))]
        simpa only [u,v,List.append_assoc,List.cons_append,List.nil_append,Sign.flip] using step
      exact one.trans (by simpa only [Nat.succ_sub_succ_eq_sub] using ih b)

private theorem signedTwist_as_positive (front back : BraidWord n) (i : Fin n) (k : Int)
    (offset : Nat) (bound : -(offset : Int) ≤ k) :
    MarkovEquivalent ⟨n,signedTwistWord front back i k⟩
      ⟨n,twistWord (front ++ List.replicate offset ⟨i,.negative⟩) back i (k+offset).toNat⟩ := by
  let count := (k+offset).toNat
  have size : (count : Int) = k+offset := Int.toNat_of_nonneg (by omega)
  have h := (mixedTwists_cancel front back i offset count).symm
  by_cases nonnegative : 0 ≤ k
  · have neg : offset-count = 0 := by omega
    have pos : count-offset = k.natAbs := by
      have := Int.natAbs_of_nonneg nonnegative
      omega
    simpa [signedTwistWord,twistWord,count,nonnegative,neg,pos,List.append_assoc] using h
  · have neg : offset-count = k.natAbs := by
      have := Int.ofNat_natAbs_of_nonpos (show k ≤ 0 by omega)
      omega
    have pos : count-offset = 0 := by omega
    simpa [signedTwistWord,twistWord,count,nonnegative,neg,pos,List.append_assoc] using h

private theorem writhe_signedTwist (front back : BraidWord n) (i : Fin n) (k : Int) :
    Khovanov.writhe (signedTwistWord front back i k) =
      Khovanov.writhe front + k + Khovanov.writhe back := by
  by_cases nonnegative : 0 ≤ k
  · simp [Khovanov.writhe,signedTwistWord,nonnegative,List.map_append,List.sum_append,
      List.sum_replicate_int,Sign.exponent,Int.natAbs_of_nonneg nonnegative,Int.add_assoc]
  · simp [Khovanov.writhe,signedTwistWord,nonnegative,List.map_append,List.sum_append,
      List.sum_replicate_int,Sign.exponent,Int.ofNat_natAbs_of_nonpos (show k ≤ 0 by omega),
      Int.add_assoc]

private theorem parity_of_unit_signedTwist (front back : BraidWord n) (i : Fin n) (k : Int)
    (unit : jonesCoefficient ⟨n,signedTwistWord front back i k⟩ = oneCoefficient) :
    (Khovanov.writhe front + k + Khovanov.writhe back + n) % 2 = 0 := by
  let b : Braid := ⟨n,signedTwistWord front back i k⟩
  have parity := Khovanov.Adequacy.quantumParity_writhe_gaps b
  change Khovanov.Adequacy.quantumParity b =
    (Khovanov.writhe (signedTwistWord front back i k) + n) % 2 at parity
  rw [writhe_signedTwist] at parity
  by_cases zero : Khovanov.Adequacy.quantumParity b = 0
  · exact parity.symm.trans zero
  · have off : (0 : Int) % 4 ≠ 2 * Khovanov.Adequacy.quantumParity b := by omega
    have vanish := Khovanov.Adequacy.jonesCoefficient_zero_outside_residue b 0 off
    change jonesCoefficient ⟨n,signedTwistWord front back i k⟩ 0 = 0 at vanish
    simp [unit,oneCoefficient] at vanish

/-- Two distinct signed twists in the same word context can both have
unit Jones coefficients only if their exponents differ by two. -/
theorem unitJones_signedTwist_distance (front back : BraidWord n) (i : Fin n) {a b : Int}
    (increasing : a < b)
    (first : jonesCoefficient ⟨n,signedTwistWord front back i a⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨n,signedTwistWord front back i b⟩ = oneCoefficient) : b = a+2 := by
  let offset := a.natAbs
  have nonnegA : -(offset : Int) ≤ a := by
    rcases Int.natAbs_eq a with h | h <;> omega
  have nonnegB : -(offset : Int) ≤ b := by omega
  let a' := (a+offset).toNat
  let b' := (b+offset).toNat
  have sizeA : (a' : Int) = a+offset := Int.toNat_of_nonneg (by omega)
  have sizeB : (b' : Int) = b+offset := Int.toNat_of_nonneg (by omega)
  have parityA := parity_of_unit_signedTwist front back i a first
  have parityB := parity_of_unit_signedTwist front back i b second
  let before := front ++ List.replicate offset (⟨i,.negative⟩ : Crossing n)
  have aMarkov : MarkovEquivalent ⟨n,signedTwistWord front back i a⟩
      ⟨n,twistWord before back i a'⟩ := signedTwist_as_positive front back i a offset nonnegA
  have bMarkov : MarkovEquivalent ⟨n,signedTwistWord front back i b⟩
      ⟨n,twistWord before back i b'⟩ := signedTwist_as_positive front back i b offset nonnegB
  have aUnit : jonesCoefficient ⟨n,twistWord before back i a'⟩ = oneCoefficient :=
    (jonesCoefficient_markov aMarkov).symm.trans first
  have bUnit : jonesCoefficient ⟨n,twistWord before back i b'⟩ = oneCoefficient :=
    (jonesCoefficient_markov bMarkov).symm.trans second
  have order : a' < b' := by omega
  have parity : a' % 2 = b' % 2 := by omega
  have difference := unitJones_twist_distance before back i order parity aUnit bUnit
  omega

/-- No signed braid twist family contains three different unit Jones twists. -/
theorem no_three_unitJones_signedTwists (front back : BraidWord n) (i : Fin n) {a b c : Int}
    (ab : a < b) (bc : b < c)
    (first : jonesCoefficient ⟨n,signedTwistWord front back i a⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨n,signedTwistWord front back i b⟩ = oneCoefficient)
    (third : jonesCoefficient ⟨n,signedTwistWord front back i c⟩ = oneCoefficient) : False := by
  have near := unitJones_signedTwist_distance front back i ab first second
  have far := unitJones_signedTwist_distance front back i (Int.lt_trans ab bc) first third
  omega

/-- In a twist family with a known unknot, only the neighboring exponents
two crossings away can give another unit Jones braid with nontrivial closure. -/
theorem unitJones_signedTwist_candidate (front back : BraidWord n) (i : Fin n) {a b : Int}
    (base : IsUnknot ⟨n,signedTwistWord front back i a⟩)
    (nontrivial : ¬ IsUnknot ⟨n,signedTwistWord front back i b⟩)
    (unit : jonesCoefficient ⟨n,signedTwistWord front back i b⟩ = oneCoefficient) :
    b = a-2 ∨ b = a+2 := by
  have baseUnit := jonesCoefficient_eq_one_of_isUnknot base
  have different : b ≠ a := fun eq => nontrivial (eq.symm ▸ base)
  by_cases greater : a < b
  · exact .inr (unitJones_signedTwist_distance front back i greater baseUnit unit)
  · have less : b < a := by omega
    have distance := unitJones_signedTwist_distance front back i less unit baseUnit
    exact .inl (by omega)

/-- The two-strand family attains the bound at exponents `-1` and `1`. -/
theorem unitJones_signedTwist_bound_sharp :
    jonesCoefficient ⟨1,signedTwistWord [] [] 0 (-1)⟩ = oneCoefficient ∧
      jonesCoefficient ⟨1,signedTwistWord [] [] 0 1⟩ = oneCoefficient := by
  have single (s : Sign) : jonesCoefficient ⟨1,[⟨0,s⟩]⟩ = oneCoefficient :=
    jonesCoefficient_eq_one_of_isUnknot (.symm (.step (.stabilize [] s)))
  exact ⟨single .negative,single .positive⟩

end Jones
