import Proofs.KhovanovEuler

namespace Jones.Khovanov

/-- Each basis vector contributes its homological and quantum degrees. A bidegree
appears with multiplicity equal to the dimension there. -/
abbrev BigradedBasis := List (Int × Int)

def parityRank (basis : BigradedBasis) (q parity : Int) : Nat :=
  basis.countP fun g => g.2 == q && g.1 % 2 == parity

def quantumRank (basis : BigradedBasis) (q : Int) : Nat :=
  basis.countP fun g => g.2 == q

def rankEulerCoefficient (basis : BigradedBasis) (q : Int) : Int :=
  (parityRank basis q 0 : Int) - parityRank basis q 1

/-- The nonzero groups in a fixed quantum degree have a common homological parity. -/
def QuantumParityPure (basis : BigradedBasis) : Prop :=
  ∀ a ∈ basis, ∀ b ∈ basis, a.2 = b.2 → a.1 % 2 = b.1 % 2

/-- Diagonals separated by multiples of four give the same parity at fixed quantum degree. -/
theorem QuantumParityPure.of_diagonals_mod_four {basis : BigradedBasis} (δ : Int)
    (support : ∀ g ∈ basis, (g.2 - 2 * g.1) % 4 = δ % 4) :
    QuantumParityPure basis := by
  intro a ha b hb hq
  have ha' := support a ha
  have hb' := support b hb
  omega

theorem quantumRank_eq_add_parityRank (basis : BigradedBasis) (q : Int) :
    quantumRank basis q = parityRank basis q 0 + parityRank basis q 1 := by
  induction basis with
  | nil => rfl
  | cons g basis ih =>
    simp only [quantumRank, parityRank, List.countP_cons] at ih ⊢
    by_cases hq : g.2 = q
    · by_cases he : g.1 % 2 = 0
      · simp [hq, he]
        omega
      · have ho : g.1 % 2 = 1 := by omega
        simp [hq, ho]
        omega
    · simpa [hq] using ih

theorem quantumParityPure_iff (basis : BigradedBasis) :
    QuantumParityPure basis ↔ ∀ q, parityRank basis q 0 = 0 ∨ parityRank basis q 1 = 0 := by
  constructor
  · intro hp q
    by_cases h0 : parityRank basis q 0 = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < parityRank basis q 0 := by omega
      obtain ⟨a, ha, haq, hap⟩ : ∃ a ∈ basis, a.2 = q ∧ a.1 % 2 = 0 := by
        simpa [parityRank] using hpos
      apply List.countP_eq_zero.mpr
      intro b hb heq
      have ⟨hbq, hbp⟩ : b.2 = q ∧ b.1 % 2 = 1 := by simpa using heq
      have hpar := hp a ha b hb (haq.trans hbq.symm)
      omega
  · intro hp a ha b hb hq
    have mem_has_parity {g : Int × Int} (hg : g ∈ basis) (h : g.2 = a.2)
        (k : Int) (hk : parityRank basis a.2 k = 0) : g.1 % 2 ≠ k := by
      have hz := List.countP_eq_zero.mp hk g hg
      simpa [h] using hz
    rcases hp a.2 with he | ho
    · have ha' := mem_has_parity ha rfl 0 he
      have hb' := mem_has_parity hb hq.symm 0 he
      omega
    · have ha' := mem_has_parity ha rfl 1 ho
      have hb' := mem_has_parity hb hq.symm 1 ho
      omega

/-- At fixed quantum degree, each opposite-parity pair accounts for exactly two
generators beyond the absolute Euler coefficient. -/
theorem quantumRank_eq_abs_euler_add_canceled (basis : BigradedBasis) (q : Int) :
    quantumRank basis q = (rankEulerCoefficient basis q).natAbs +
      2 * min (parityRank basis q 0) (parityRank basis q 1) := by
  rw [quantumRank_eq_add_parityRank, rankEulerCoefficient]
  by_cases h : parityRank basis q 0 ≤ parityRank basis q 1
  · rw [Nat.min_eq_left h]
    have hAbs := Int.ofNat_natAbs_of_nonpos
      (a := (parityRank basis q 0 : Int) - parityRank basis q 1) (by omega)
    omega
  · rw [Nat.min_eq_right (by omega)]
    have hAbs := Int.ofNat_natAbs_of_nonneg
      (a := (parityRank basis q 0 : Int) - parityRank basis q 1) (by omega)
    omega

/-- Under purity, the unsigned quantum rank is the absolute Euler coefficient. -/
theorem quantumRank_eq_natAbs_euler {basis : BigradedBasis}
    (pure : QuantumParityPure basis) (q : Int) :
    quantumRank basis q = (rankEulerCoefficient basis q).natAbs := by
  rw [quantumRank_eq_abs_euler_add_canceled]
  rcases (quantumParityPure_iff basis).1 pure q with h | h <;> simp [h]

theorem length_eq_one_of_parityPure_unit {basis : BigradedBasis}
    (pure : QuantumParityPure basis) (unit : rankEulerCoefficient basis = oneCoefficient) :
    basis.length = 1 := by
  have hRank (q : Int) : quantumRank basis q = if q = 0 then 1 else 0 := by
    rw [quantumRank_eq_natAbs_euler pure, unit, oneCoefficient]
    split <;> rfl
  have hSupport : ∀ g ∈ basis, g.2 = 0 := by
    intro g hg
    by_cases h : g.2 = 0
    · exact h
    · have hz : quantumRank basis g.2 = 0 := by simp [hRank, h]
      have hnot := List.countP_eq_zero.mp hz g hg
      simp at hnot
  have hLength : quantumRank basis 0 = basis.length :=
    List.countP_eq_length.mpr (by simpa using hSupport)
  simpa [hLength] using hRank 0

/-- The basis and rank-one detector are the external reduced Khovanov inputs.
The coefficient bridge and the deduction from the parity hypothesis are checked here. -/
theorem isUnknot_of_jones_unit_of_parityPure
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (basis : BigradedBasis) (pure : QuantumParityPure basis)
    (eulerMatch : rankEulerCoefficient basis = reducedChainEulerCoefficient b)
    (rankOneDetects : IsKnot b → basis.length = 1 → IsUnknot b) : IsUnknot b := by
  apply rankOneDetects knot
  apply length_eq_one_of_parityPure_unit pure
  exact eulerMatch.trans ((jonesCoefficient_eq_one_iff b).1 unit)

end Jones.Khovanov
