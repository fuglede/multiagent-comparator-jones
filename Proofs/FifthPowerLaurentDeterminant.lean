import Proofs.IntegerLaurentRing

/-!
The determinant of `I - A^5` is a polynomial in the three
characteristic coefficients of a three-dimensional matrix. If the two
trace coefficients occupy distinct degree residues, their fifth powers
cannot cancel at the highest degree.
-/

namespace Jones.MatrixTraceDerivatives

open Lean.Grind

/-- The fifth power sum of three eigenvalues from their elementary
symmetric coefficients. The same polynomial applies to matrix traces. -/
def fifthPowerSum {K : Type} [CommRing K] (a b d : K) : K :=
  a^5-5*a^3*b+5*a*b^2+5*a^2*d-5*b*d

/-- The determinant of `I - A^5`, expressed through the characteristic
coefficients of `A`. -/
def fifthDeterminant {K : Type} [CommRing K] (a b d : K) : K :=
  1-fifthPowerSum a b d+fifthPowerSum b (a*d) (d^2)-d^5

end Jones.MatrixTraceDerivatives

namespace Jones.SparseLaurent

open Lean.Grind MatrixTraceDerivatives

private def remainder (a b d : Laurent) : Laurent :=
  1 + 5*(a^3*b) - 5*(a*b^2) - 5*(a^2*d) + 5*(b*d) -
    5*(b^3*(a*d)) + 5*(b*(a*d)^2) + 5*(b^2*d^2) - 5*((a*d)*d^2) - d^5

private theorem degreeLE_remainder {a b d : Laurent} {h : Int}
    (ha : DegreeLE a h) (hb : DegreeLE b h) (hd : DegreeLE d (h-1)) (hpos : 1 ≤ h) :
    DegreeLE (remainder a b d) (5*h-1) := by
  have c := DegreeLE.one.mono (show 0 ≤ 5*h-1 by omega)
  have t1 := (((ha.pow 3).mul hb).int_mul 5).mono (show 3*h+h ≤ 5*h-1 by omega)
  have t2 := ((ha.mul (hb.pow 2)).int_mul 5).mono (show h+2*h ≤ 5*h-1 by omega)
  have t3 := (((ha.pow 2).mul hd).int_mul 5).mono (show 2*h+(h-1) ≤ 5*h-1 by omega)
  have t4 := ((hb.mul hd).int_mul 5).mono (show h+(h-1) ≤ 5*h-1 by omega)
  have t5 := (((hb.pow 3).mul (ha.mul hd)).int_mul 5).mono (show 3*h+(h+(h-1)) ≤ 5*h-1 by omega)
  have t6 := ((hb.mul ((ha.mul hd).pow 2)).int_mul 5).mono (show h+2*(h+(h-1)) ≤ 5*h-1 by omega)
  have t7 := (((hb.pow 2).mul (hd.pow 2)).int_mul 5).mono (show 2*h+2*(h-1) ≤ 5*h-1 by omega)
  have t8 := ((((ha.mul hd).mul (hd.pow 2))).int_mul 5).mono (show h+(h-1)+2*(h-1) ≤ 5*h-1 by omega)
  have t9 := (hd.pow 5).mono (show 5*(h-1) ≤ 5*h-1 by omega)
  exact ((((((((c.add t1).sub t2).sub t3).add t4).sub t5).add t6).add t7).sub t8).sub t9

/-- At five times the degree bound, only the unmixed fifth powers of
the two trace coefficients can contribute. -/
theorem laurentCoefficient_fifthDeterminant {a b d : Laurent} {h : Int}
    (ha : DegreeLE a h) (hb : DegreeLE b h) (hd : DegreeLE d (h-1)) (hpos : 1 ≤ h) :
    laurentCoefficient (fifthDeterminant a b d) (5*h) =
      -(laurentCoefficient a h)^5+(laurentCoefficient b h)^5 := by
  have expand : fifthDeterminant a b d = (-(a^5)+b^5)+remainder a b d := by
    unfold fifthDeterminant fifthPowerSum remainder
    grind only
  have powerA := laurentCoefficient_pow_at_degree ha 5
  have powerB := laurentCoefficient_pow_at_degree hb 5
  change laurentCoefficient (a^5) (5*h) = _ at powerA
  change laurentCoefficient (b^5) (5*h) = _ at powerB
  rw [expand,laurentCoefficient_add,laurentCoefficient_add,laurentCoefficient_neg,
    powerA,powerB,degreeLE_remainder ha hb hd hpos _ (by omega), Int.add_zero]

private theorem degreeLE_ofPolynomial {p : Polynomial} {h : Int}
    (hp : ∀ term ∈ p, term.1 ≤ h) : DegreeLE (ofPolynomial p) h := by
  intro e he
  rw [laurentCoefficient_ofPolynomial]
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨d,c⟩ := term
    have bound := hp (d,c) (by simp)
    change (if e = d then c else 0)+coefficient p e = 0
    simp [show e ≠ d by omega, ih (fun x mem => hp x (List.mem_cons_of_mem _ mem))]

private theorem coefficient_at_most_one {a b : Laurent}
    (disjoint : ∀ e : Int, laurentCoefficient a e = 0 ∨ laurentCoefficient b e = 0)
    {h : Int} (total : DegreeLE (a+b) h) : DegreeLE a h ∧ DegreeLE b h := by
  have each (e : Int) (he : h < e) : laurentCoefficient a e = 0 ∧ laurentCoefficient b e = 0 := by
    have sum := total e he
    rw [laurentCoefficient_add] at sum
    rcases disjoint e with zero | zero <;> omega
  exact ⟨fun e he => (each e he).1,fun e he => (each e he).2⟩

private theorem trace_degrees {a b d : Laurent} {limit : Int} (hlimit : 1 ≤ limit)
    (hd : DegreeLE d (limit-1)) (norm : DegreeLE (fifthDeterminant a b d) (5*limit))
    (disjoint : ∀ e : Int, laurentCoefficient a e = 0 ∨ laurentCoefficient b e = 0) :
    DegreeLE a limit ∧ DegreeLE b limit := by
  apply coefficient_at_most_one disjoint
  intro e he
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨h,above,top,bound⟩ := exists_highest_degree nonzero
  obtain ⟨ha,hb⟩ := coefficient_at_most_one disjoint bound
  have dBound := hd.mono (show limit-1 ≤ h-1 by omega)
  have boundary := laurentCoefficient_fifthDeterminant ha hb dBound (by omega)
  rw [norm _ (by omega)] at boundary
  rw [laurentCoefficient_add] at top
  rcases disjoint h with zero | zero
  · rw [zero,Int.zero_pow (by decide : 5 ≠ 0),Int.neg_zero,Int.zero_add] at boundary
    have vanish : laurentCoefficient b h = 0 :=
      Classical.byContradiction fun ne => Int.pow_ne_zero ne boundary.symm
    exact top (by rw [zero,vanish,Int.add_zero])
  · rw [zero,Int.zero_pow (by decide : 5 ≠ 0),Int.add_zero] at boundary
    have vanish : laurentCoefficient a h = 0 :=
      Classical.byContradiction fun ne => Int.pow_ne_zero ne (Int.neg_eq_zero.mp boundary.symm)
    exact top (by rw [zero,vanish,Int.add_zero])

private theorem eq_negOne_of_fifth_eq_negOne (c : Int) (power : c^5 = -1) : c = -1 := by
  have dvd : c ∣ (-1 : Int) := ⟨c^4,by rw [← Int.pow_succ', power]⟩
  have unit := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr dvd)
  have neg : c < 0 := by
    by_cases nonneg : 0 ≤ c
    · have h : 0 ≤ c^5 := Int.pow_nonneg nonneg
      omega
    · omega
  omega

/-- In the normalized writhe-one equation the two reindexed trace
coefficients have disjoint residue classes. The exact determinant bound
then forces the standard seed trace to be `-t^2`. -/
theorem coefficient_of_fifthDeterminant_eq (p : Polynomial)
    (norm : fifthDeterminant (ofPolynomial (reindex p 5 (-8)))
      (-ofPolynomial (reindex p (-5) 9)) (-monomial 1) = ofPolynomial [(-5,1),(0,1),(5,1),(10,1)]) :
    coefficient p = coefficient [(2,-1)] := by
  let a := ofPolynomial (reindex p 5 (-8))
  let b := -ofPolynomial (reindex p (-5) 9)
  let d := -monomial 1
  have aCoeff (e : Int) : laurentCoefficient a (5*e-8) = coefficient p e :=
    (congrFun (laurentCoefficient_ofPolynomial _) _).trans (coefficient_reindex p (by decide) (-8) e)
  have bCoeff (e : Int) : laurentCoefficient b (-5*e+9) = -coefficient p e := by
    rw [show b = -ofPolynomial (reindex p (-5) 9) by rfl,laurentCoefficient_neg,
      laurentCoefficient_ofPolynomial,coefficient_reindex p (by decide)]
  have aZero (e : Int) (wrong : e%5 ≠ 2) : laurentCoefficient a e = 0 := by
    exact (congrFun (laurentCoefficient_ofPolynomial _) _).trans
      (coefficient_reindex_eq_zero p 5 (-8) e (fun x h => wrong (by omega)))
  have bZero (e : Int) (wrong : e%5 ≠ 4) : laurentCoefficient b e = 0 := by
    rw [show b = -ofPolynomial (reindex p (-5) 9) by rfl,laurentCoefficient_neg,
      laurentCoefficient_ofPolynomial,coefficient_reindex_eq_zero p (-5) 9 e (fun x h => wrong (by omega))]
    rfl
  have disjoint (e : Int) : laurentCoefficient a e = 0 ∨ laurentCoefficient b e = 0 := by
    by_cases ha : e%5 = 2
    · exact Or.inr (bZero e (by omega))
    · exact Or.inl (aZero e ha)
  have hd : DegreeLE d (2-1) := (degreeLE_ofPolynomial (p := [(1,1)]) (by decide +kernel)).neg
  have bound : DegreeLE (fifthDeterminant a b d) (5*2) := by
    rw [norm]
    exact degreeLE_ofPolynomial (by decide +kernel)
  obtain ⟨ha,hb⟩ := trace_degrees (limit := 2) (by decide) hd bound disjoint
  have top := laurentCoefficient_fifthDeterminant ha hb hd (by decide)
  have exactTop : laurentCoefficient (fifthDeterminant a b d) 10 = 1 := by
    rw [norm,laurentCoefficient_ofPolynomial]
    decide +kernel
  change laurentCoefficient (fifthDeterminant a b d) 10 =
    -(laurentCoefficient a 2)^5+(laurentCoefficient b 2)^5 at top
  rw [exactTop,bZero 2 (by decide),Int.zero_pow (by decide : 5 ≠ 0),Int.add_zero] at top
  have c := aCoeff 2
  change laurentCoefficient a 2 = coefficient p 2 at c
  rw [c] at top
  have value : coefficient p 2 = -1 := eq_negOne_of_fifth_eq_negOne _ (by omega)
  funext e
  have target : coefficient [(2,-1)] e = if e = 2 then -1 else 0 := by simp [coefficient]
  rw [target]
  rcases Int.lt_trichotomy e 2 with small | rfl | large
  · have zero := hb _ (show 2 < -5*e+9 by omega)
    rw [bCoeff] at zero
    simp [show e ≠ 2 by omega,show coefficient p e = 0 by omega]
  · simpa using value
  · have zero := ha _ (show 2 < 5*e-8 by omega)
    rw [aCoeff] at zero
    simp [show e ≠ 2 by omega,zero]

end Jones.SparseLaurent
