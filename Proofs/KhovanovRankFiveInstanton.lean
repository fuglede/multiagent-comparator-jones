import Proofs.KhovanovParity
import Proofs.KhovanovTangleModuleCone

/-! Rank-five Alexander and unreduced-rank deductions. The geometric inputs
are stated as hypotheses, using the second grading of a basis for the
Alexander degree and the parity of the first grading for the Euler sign. -/

namespace Jones.Khovanov.SmallRank

private theorem length_split_alexander (basis : BigradedBasis) (g : Int) (positive : 0 < g) :
    basis.length = quantumRank basis g + quantumRank basis (-g) + quantumRank basis 0 +
      (basis.filter fun x => x.2 != g && x.2 != -g && x.2 != 0).length := by
  have different : g ≠ -g := by omega
  have nonzero : g ≠ 0 := by omega
  have negNonzero : -g ≠ 0 := by omega
  induction basis with
  | nil => rfl
  | cons x rest ih =>
    simp only [quantumRank, List.countP_cons, List.filter_cons, List.length_cons] at ih ⊢
    by_cases top : x.2 = g
    · simp [top, different, nonzero]
      omega
    · by_cases bottom : x.2 = -g
      · simp [bottom, Ne.symm different, negNonzero]
        omega
      · by_cases center : x.2 = 0
        · simp [center, Ne.symm nonzero, Ne.symm negNonzero]
          omega
        · simp [top, bottom, center]
          omega

/-- Five generators and unit Alexander Euler characteristic force two
generators in each extreme degree and one in degree zero. The genus-one
classification with a two-dimensional top summand excludes genus one. -/
theorem rank_five_alexander_profile (basis : BigradedBasis) (genus : Nat)
    (rank : basis.length = 5) (positive : 0 < genus)
    (topNonempty : 0 < quantumRank basis genus)
    (symmetry : quantumRank basis (-(genus : Int)) = quantumRank basis genus)
    (alexanderUnit : rankEulerCoefficient basis = oneCoefficient)
    (genusOneClassification : genus = 1 → quantumRank basis 1 = 2 →
      rankEulerCoefficient basis 1 = 2 ∨ rankEulerCoefficient basis 1 = -2) :
    2 ≤ genus ∧ ∀ q : Int, quantumRank basis q =
      if q = 0 then 1 else if q = (genus : Int) ∨ q = -(genus : Int) then 2 else 0 := by
  have gPos : (0 : Int) < (genus : Int) := by omega
  have topEven := quantumRank_eq_abs_euler_add_canceled basis genus
  rw [alexanderUnit, oneCoefficient, ite_eq_right (show (genus : Int) ≠ 0 by omega)] at topEven
  have centerOdd := quantumRank_eq_abs_euler_add_canceled basis 0
  rw [alexanderUnit, oneCoefficient, ite_eq_left rfl] at centerOdd
  have split := length_split_alexander basis genus gPos
  rw [rank, symmetry] at split
  have top : quantumRank basis genus = 2 := by omega
  have bottom : quantumRank basis (-(genus : Int)) = 2 := symmetry.trans top
  have center : quantumRank basis 0 = 1 := by omega
  have gLarge : 2 ≤ genus := by
    apply Classical.byContradiction
    intro h
    have one : genus = 1 := by omega
    have topAtOne : quantumRank basis 1 = 2 := by simpa [one] using top
    have coefficient := genusOneClassification one topAtOne
    rw [alexanderUnit, show oneCoefficient 1 = 0 from rfl] at coefficient
    omega
  refine ⟨gLarge, fun q => ?_⟩
  by_cases zero : q = 0
  · simp [zero, center]
  by_cases upper : q = (genus : Int)
  · rw [ite_eq_right zero, ite_eq_left (Or.inl upper), upper]
    exact top
  by_cases lower : q = -(genus : Int)
  · rw [ite_eq_right zero, ite_eq_left (Or.inr lower), lower]
    exact bottom
  rw [ite_eq_right zero, ite_eq_right (by simp [upper, lower])]
  apply List.countP_eq_zero.mpr
  intro x present atQ
  have qEq : x.2 = q := beq_iff_eq.mp atQ
  have restSize : (basis.filter fun x => x.2 != (genus : Int) && x.2 != -(genus : Int) && x.2 != 0).length = 0 :=
    by omega
  have inRest : x ∈ basis.filter (fun x => x.2 != (genus : Int) && x.2 != -(genus : Int) && x.2 != 0) :=
    List.mem_filter.mpr ⟨present, by simp [qEq, zero, upper, lower]⟩
  rw [List.eq_nil_of_length_eq_zero restSize] at inRest
  exact List.not_mem_nil inRest

/-- A degree-one or degree-minus-one map has zero rank when the only
occupied levels are `-g`, zero, and `g`, with `g ≥ 2`. The rank witness
expresses that a nonzero homogeneous block has a source and target. -/
theorem rank_zero_of_alexander_gaps (basis : BigradedBasis) (g : Int) (large : 2 ≤ g)
    (support : ∀ q : Int, 0 < quantumRank basis q → q = 0 ∨ q = g ∨ q = -g)
    (mapRank : Nat) (witness : 0 < mapRank →
      ∃ q r : Int, 0 < quantumRank basis q ∧ 0 < quantumRank basis r ∧
        (r = q+1 ∨ r = q-1)) :
    mapRank = 0 := by
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨q, r, source, target, step⟩ := witness (by omega)
  rcases support q source with hq | hq | hq <;>
    rcases support r target with hr | hr | hr <;> omega

/-- The cone of the sum of the two first Alexander maps has rank ten
in the rank-five case. Its rank loss is twice the rank of the cone map. -/
theorem unreduced_instanton_rank_of_rank_five (basis : BigradedBasis) (genus : Nat)
    (rank : basis.length = 5) (positive : 0 < genus)
    (topNonempty : 0 < quantumRank basis genus)
    (symmetry : quantumRank basis (-(genus : Int)) = quantumRank basis genus)
    (alexanderUnit : rankEulerCoefficient basis = oneCoefficient)
    (genusOneClassification : genus = 1 → quantumRank basis 1 = 2 →
      rankEulerCoefficient basis 1 = 2 ∨ rankEulerCoefficient basis 1 = -2)
    (coneMapRank unreducedRank : Nat)
    (firstAlexanderMaps : 0 < coneMapRank →
      ∃ q r : Int, 0 < quantumRank basis q ∧ 0 < quantumRank basis r ∧
        (r = q+1 ∨ r = q-1))
    (coneBalance : unreducedRank + 2 * coneMapRank = 2 * basis.length) :
    2 ≤ genus ∧ unreducedRank = 10 := by
  obtain ⟨large, profile⟩ :=
    rank_five_alexander_profile basis genus rank positive topNonempty symmetry alexanderUnit genusOneClassification
  have support (q : Int) (occupied : 0 < quantumRank basis q) :
      q = 0 ∨ q = (genus : Int) ∨ q = -(genus : Int) := by
    rw [profile] at occupied
    split at occupied
    next zero => exact Or.inl zero
    next =>
      split at occupied
      next side => exact Or.inr side
      next => omega
  have zero := rank_zero_of_alexander_gaps basis genus (by omega) support coneMapRank firstAlexanderMaps
  exact ⟨large, by omega⟩

/-- At reduced rational rank five, unreduced instanton rank ten forces
unreduced Khovanov rank ten, spectral-sequence collapse, and no exponent-one
rational Bar–Natan torsion. Both rank-deficit formulas are explicit inputs. -/
theorem unreduced_rank_five_collapse (unreducedKh connectingRank firstOrderSummands : Nat)
    (pageDifferentials : List Nat)
    (instantonBalance : unreducedKh = 10 + 2 * pageDifferentials.sum)
    (basepointBalance : unreducedKh + 2 * connectingRank = 2 * 5)
    (torsionBalance : unreducedKh + 2 * firstOrderSummands = 2 * 5) :
    unreducedKh = 10 ∧ connectingRank = 0 ∧ firstOrderSummands = 0 ∧
      ∀ r ∈ pageDifferentials, r = 0 := by
  have sumZero : pageDifferentials.sum = 0 := by omega
  exact ⟨by omega, by omega, by omega, List.sum_eq_zero_iff_forall_eq_nat.mp sumZero⟩

/-- The comparison of torsion-summand counts for a proper rational tangle
replacement applies when no source summand has exponent one. -/
theorem replacement_rank_ge_five (sourceTorsion targetTorsion firstOrderSummands targetRank : Nat)
    (sourceRank : 1 + 2 * sourceTorsion = 5)
    (replacementRank : targetRank = 1 + 2 * targetTorsion)
    (firstOrderZero : firstOrderSummands = 0)
    (compareTorsion : firstOrderSummands = 0 → sourceTorsion ≤ targetTorsion) :
    5 ≤ targetRank := by
  have comparison := compareTorsion firstOrderZero
  omega

/-- At the rank-five Alexander profile, next-to-top nonvanishing gives
an unreduced instanton lower bound of ten. The nonvanishing implication
is the geometric input from Bhat–Li–Ye, Proposition 1.10. -/
theorem unreduced_instanton_rank_ge_ten_of_next_to_top (basis : BigradedBasis) (genus : Nat)
    (rank : basis.length = 5) (large : 2 ≤ genus)
    (profile : ∀ q : Int, quantumRank basis q =
      if q = 0 then 1 else if q = (genus : Int) ∨ q = -(genus : Int) then 2 else 0)
    (unreducedRank : Nat)
    (nextToTopNonvanishing : unreducedRank ≤ basis.length + 2 * quantumRank basis genus →
      0 < quantumRank basis ((genus : Int) - 1)) : 10 ≤ unreducedRank := by
  have atTop : quantumRank basis genus = 2 := by
    rw [profile]
    simp [show genus ≠ 0 by omega]
  have nextToTop : quantumRank basis ((genus : Int) - 1) = 0 := by
    rw [profile]
    have aboveZero : (genus : Int) - 1 ≠ 0 := by omega
    have belowTop : (genus : Int) - 1 ≠ (genus : Int) := by omega
    have aboveBottom : (genus : Int) - 1 ≠ -(genus : Int) := by omega
    simp [aboveZero, belowTop, aboveBottom]
  apply Classical.byContradiction
  intro tooSmall
  have nonzero := nextToTopNonvanishing (by omega)
  omega

/-- The nonvanishing theorem suffices for the unreduced rank-five
comparison. The two spectral-sequence ranks, connecting map rank and
exponent-one Bar–Natan summand count are all determined. -/
theorem unreduced_rank_five_of_next_to_top (basis : BigradedBasis) (genus : Nat)
    (rank : basis.length = 5) (positive : 0 < genus)
    (topNonempty : 0 < quantumRank basis genus)
    (symmetry : quantumRank basis (-(genus : Int)) = quantumRank basis genus)
    (alexanderUnit : rankEulerCoefficient basis = oneCoefficient)
    (genusOneClassification : genus = 1 → quantumRank basis 1 = 2 →
      rankEulerCoefficient basis 1 = 2 ∨ rankEulerCoefficient basis 1 = -2)
    (unreducedInst unreducedKh connectingRank firstOrderSummands : Nat)
    (pageDifferentials : List Nat)
    (nextToTopNonvanishing : unreducedInst ≤ basis.length + 2 * quantumRank basis genus →
      0 < quantumRank basis ((genus : Int) - 1))
    (instantonBalance : unreducedKh = unreducedInst + 2 * pageDifferentials.sum)
    (basepointBalance : unreducedKh + 2 * connectingRank = 2 * 5)
    (torsionBalance : unreducedKh + 2 * firstOrderSummands = 2 * 5) :
    2 ≤ genus ∧ unreducedInst = 10 ∧ unreducedKh = 10 ∧ connectingRank = 0 ∧
      firstOrderSummands = 0 ∧ ∀ r ∈ pageDifferentials, r = 0 := by
  obtain ⟨large, profile⟩ :=
    rank_five_alexander_profile basis genus rank positive topNonempty symmetry alexanderUnit genusOneClassification
  have lower := unreduced_instanton_rank_ge_ten_of_next_to_top basis genus rank large profile
    unreducedInst nextToTopNonvanishing
  have ten : unreducedInst = 10 := by omega
  rw [ten] at instantonBalance
  exact ⟨large, ten, unreduced_rank_five_collapse unreducedKh connectingRank firstOrderSummands
    pageDifferentials instantonBalance basepointBalance torsionBalance⟩

/-- At reduced rational rank five, the unreduced rank bound and the
Bar–Natan rank balance rule out a lower-rank replacement whenever the
two maps factor multiplication by H. -/
theorem replacement_rank_ge_five_of_unreduced_rank {m n : Nat}
    {powers : Fin m → Nat} {target : Fin n → Nat}
    (f : TangleModule.LinearMap powers target) (g : TangleModule.LinearMap target powers)
    (sourceFactor : ∀ u, g (f u) = TangleModule.mulH u)
    (targetFactor : ∀ v, f (g v) = TangleModule.mulH v)
    (sourceRank : 1 + 2 * m = 5) (positive : ∀ i, 0 < powers i)
    (unreducedKh : Nat) (atLeastTen : 10 ≤ unreducedKh)
    (torsionBalance : unreducedKh + 2 * (List.ofFn powers).count 1 = 2 * 5)
    (targetRank : Nat) (targetBalance : targetRank = 1 + 2 * n) : 5 ≤ targetRank :=
  TangleModule.replacement_rank_ge_five_of_factorization f g sourceFactor targetFactor
    sourceRank positive (by omega) targetRank targetBalance

/-- The unreduced cone has rank at most twice the reduced cone rank.
At reduced rank five, an instanton abutment of rank at least ten
forces collapse and excludes summands of exponent one. -/
theorem cone_rank_five_collapse {m : Nat} {powers : Fin m → Nat}
    (positive : ∀ i, 0 < powers i) (reducedRank : TangleModule.coneRank powers 1 = 5)
    (instantonRank : Nat) (atLeastTen : 10 ≤ instantonRank) (pageDifferentials : List Nat)
    (instantonBalance : TangleModule.coneRank powers 2 = instantonRank + 2 * pageDifferentials.sum) :
    instantonRank = 10 ∧ TangleModule.coneRank powers 2 = 10 ∧ (List.ofFn powers).count 1 = 0 ∧
      ∀ r ∈ pageDifferentials, r = 0 := by
  have balance := TangleModule.coneRank_two_balance positive
  rw [reducedRank] at balance
  have sumZero : pageDifferentials.sum = 0 := by omega
  exact ⟨by omega, by omega, by omega, List.sum_eq_zero_iff_forall_eq_nat.mp sumZero⟩

/-- The cone models and the two factorization maps suffice to rule out
a proper rational replacement of smaller reduced rank. -/
theorem replacement_rank_ge_five_of_cones {m n : Nat}
    {powers : Fin m → Nat} {target : Fin n → Nat}
    (f : TangleModule.LinearMap powers target) (g : TangleModule.LinearMap target powers)
    (sourceFactor : ∀ u, g (f u) = TangleModule.mulH u)
    (targetFactor : ∀ v, f (g v) = TangleModule.mulH v)
    (positive : ∀ i, 0 < powers i) (targetPositive : ∀ i, 0 < target i)
    (reducedRank : TangleModule.coneRank powers 1 = 5)
    (unreducedRank : 10 ≤ TangleModule.coneRank powers 2) : 5 ≤ TangleModule.coneRank target 1 := by
  rw [TangleModule.coneRank_one positive] at reducedRank
  apply replacement_rank_ge_five_of_unreduced_rank f g sourceFactor targetFactor reducedRank positive
    (TangleModule.coneRank powers 2) unreducedRank
  · have balance := TangleModule.coneRank_two_balance positive
    rwa [TangleModule.coneRank_one positive, reducedRank] at balance
  · exact TangleModule.coneRank_one targetPositive

/-- Combine the rank-five Alexander and instanton inputs with the rational
cone identifications and the replacement maps. The Alexander basis and
the source reduced cone have the same rank. The source unreduced cone
is the input of the unreduced instanton spectral sequence. -/
theorem rank_five_tangle_obstruction {m n : Nat}
    (basis : BigradedBasis) (genus : Nat) (rank : basis.length = 5)
    (positiveGenus : 0 < genus) (topNonempty : 0 < quantumRank basis genus)
    (symmetry : quantumRank basis (-(genus : Int)) = quantumRank basis genus)
    (alexanderUnit : rankEulerCoefficient basis = oneCoefficient)
    (genusOneClassification : genus = 1 → quantumRank basis 1 = 2 →
      rankEulerCoefficient basis 1 = 2 ∨ rankEulerCoefficient basis 1 = -2)
    (unreducedInst connectingRank : Nat) (pageDifferentials : List Nat)
    (nextToTopNonvanishing : unreducedInst ≤ basis.length + 2 * quantumRank basis genus →
      0 < quantumRank basis ((genus : Int) - 1))
    (powers : Fin m → Nat) (target : Fin n → Nat)
    (positive : ∀ i, 0 < powers i) (targetPositive : ∀ i, 0 < target i)
    (reducedRank : TangleModule.coneRank powers 1 = basis.length)
    (instantonBalance : TangleModule.coneRank powers 2 = unreducedInst + 2 * pageDifferentials.sum)
    (basepointBalance : TangleModule.coneRank powers 2 + 2 * connectingRank = 2 * TangleModule.coneRank powers 1)
    (f : TangleModule.LinearMap powers target) (g : TangleModule.LinearMap target powers)
    (sourceFactor : ∀ u, g (f u) = TangleModule.mulH u)
    (targetFactor : ∀ v, f (g v) = TangleModule.mulH v) :
    2 ≤ genus ∧
      (∀ q : Int, quantumRank basis q =
        if q = 0 then 1 else if q = (genus : Int) ∨ q = -(genus : Int) then 2 else 0) ∧
      unreducedInst = 10 ∧ TangleModule.coneRank powers 2 = 10 ∧ connectingRank = 0 ∧
      (List.ofFn powers).count 1 = 0 ∧ (∀ r ∈ pageDifferentials, r = 0) ∧
      5 ≤ TangleModule.coneRank target 1 := by
  obtain ⟨large,profile⟩ := rank_five_alexander_profile basis genus rank positiveGenus topNonempty
    symmetry alexanderUnit genusOneClassification
  have lower := unreduced_instanton_rank_ge_ten_of_next_to_top basis genus rank large
    profile unreducedInst nextToTopNonvanishing
  have sourceFive := reducedRank.trans rank
  obtain ⟨tenInst,tenCone,noFirstOrder,collapse⟩ :=
    cone_rank_five_collapse positive sourceFive unreducedInst lower pageDifferentials instantonBalance
  rw [tenCone,sourceFive] at basepointBalance
  have targetLower := replacement_rank_ge_five_of_cones f g sourceFactor targetFactor positive
    targetPositive sourceFive (by omega)
  exact ⟨large,profile,tenInst,tenCone,by omega,noFirstOrder,collapse,targetLower⟩

/-- Equal rational and mod-two ranks force the 2-primary summand count
in the universal-coefficient rank formula to vanish. -/
theorem universal_coefficients_at_rank_five (rationalRank twoTorsion : Nat)
    (rationalLower : 5 ≤ rationalRank)
    (universalCoefficients : 5 = rationalRank + 2 * twoTorsion) :
    rationalRank = 5 ∧ twoTorsion = 0 := by omega

/-- A mod-two split into two reduced copies gives unreduced rank ten.
When the rational rank is also ten, universal coefficients force the
unreduced 2-primary summand count to vanish. -/
theorem unreduced_two_torsion_zero_of_rank_five (unreducedRat unreducedModTwo twoTorsion : Nat)
    (rationalRank : unreducedRat = 10) (modTwoSplit : unreducedModTwo = 2 * 5)
    (universalCoefficients : unreducedModTwo = unreducedRat + 2 * twoTorsion) :
    twoTorsion = 0 := by omega

end Jones.Khovanov.SmallRank
