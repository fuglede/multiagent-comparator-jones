import Proofs.FourStrandSquaredSevenFiveLongFifthSumOneCertificate

/-! A nonzero high Laurent coefficient excludes the opposite first-fifth sum-one row. -/

namespace Jones.TL₄.FoldKernelTransfer

open SparseLaurent AffineLaurent LaurentCornerMatrix Lean.Grind FirstFifthSumOne

private theorem shift_bounds (s z : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) :
    -1 ≤ firstFifthSumOneShift s z ∧ firstFifthSumOneShift s z ≤ 1 := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> decide

private theorem region_cover (s z c d : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (cLong : c ≤ -3 ∨ 3 ≤ c) (dLong : d ≤ -3 ∨ 3 ≤ d)
    (fLong : 1-d ≤ -3 ∨ 3 ≤ 1-d) (bSign : (-d-c)*d < 0)
    (gLong : 1-d-2*c+firstFifthSumOneShift s z ≤ -3 ∨ 3 ≤ 1-d-2*c+firstFifthSumOneShift s z)
    (gSign : 0 < (-d-c)*(1-d-2*c+firstFifthSumOneShift s z)) :
    ∃ r : Region, ∃ x y : Int, 0 ≤ x ∧ 0 ≤ y ∧
      (regionExponents s z r).1.degree x y = c ∧ (regionExponents s z r).2.degree x y = d := by
  let shift := firstFifthSumOneShift s z
  have bounds := shift_bounds s z sign diff
  change (1-d-2*c+shift ≤ -3 ∨ 3 ≤ 1-d-2*c+shift) at gLong
  change 0 < (-d-c)*(1-d-2*c+shift) at gSign
  rcases dLong with lowD | highD
  · rcases cLong with lowC | highC
    · refine ⟨.negativeNegative,-3-c,-3-d,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega
    · have bPositive : 0 < -d-c := by
        apply Classical.byContradiction
        intro nonpos
        have nonneg := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : -d-c ≤ 0) (by omega : d ≤ 0)
        omega
      have gPositive := Int.pos_of_mul_pos_right gSign bPositive
      have gLarge : 3 ≤ 1-d-2*c+shift := by rcases gLong with lo | hi <;> omega
      refine ⟨.positiveNegative,c-3,-2+shift-2*c-d,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      change _ ∧ -2*(c-3)+(-1)*(-2+shift-2*c-d)+(-8+shift)=d
      constructor <;> omega
  · rcases cLong with lowC | highC
    · have bNegative : -d-c < 0 := by
        apply Classical.byContradiction
        intro nonneg
        have prod := Int.mul_nonneg (by omega : 0 ≤ -d-c) (by omega : 0 ≤ d)
        omega
      have gNegative : 1-d-2*c+shift < 0 := by
        apply Classical.byContradiction
        intro nonneg
        have prod := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt bNegative) (by omega : 0 ≤ 1-d-2*c+shift)
        omega
      have gSmall : 1-d-2*c+shift ≤ -3 := by rcases gLong with lo | hi <;> omega
      refine ⟨.negativePositive,-3-c,d-4-shift+2*c,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      change _ ∧ 2*(-3-c)+1*(d-4-shift+2*c)+(10+shift)=d
      constructor <;> omega
    · have dBound : 4 ≤ d := by rcases fLong with lo | hi <;> omega
      refine ⟨.positivePositive,c-3,d-4,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega

private theorem high_degree (s z : Int) (r : Region) (x y : Int) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) : 16 < (leading s z r).degree x y := by
  have ⟨lo,hi⟩ := shift_bounds s z sign diff
  rcases diff with rfl | rfl <;> cases r <;> simp only [leading,Exponent.degree] <;> omega

/-- The exact cleared trace of the sum-one row has a nonzero coefficient
above the degree bound of the required trace. The input run lengths are
in kernel-generator copies, so the normalized signed square exponents
appear doubled. -/
theorem firstFifthOppositeSumOne_trace_ne (s z c d : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (cLong : c ≤ -3 ∨ 3 ≤ c) (dLong : d ≤ -3 ∨ 3 ≤ d)
    (fLong : 1-d ≤ -3 ∨ 3 ≤ 1-d) (bSign : (-d-c)*d < 0)
    (gLong : 1-d-2*c+firstFifthSumOneShift s z ≤ -3 ∨ 3 ≤ 1-d-2*c+firstFifthSumOneShift s z)
    (gSign : 0 < (-d-c)*(1-d-2*c+firstFifthSumOneShift s z))
    (r₁ r₂ r₃ r₄ r₅ r₆ r₇ : KernelRun) (first : r₁.second = false)
    (alt : Alternating r₁ [r₂,r₃,r₄,r₅,r₆,r₇])
    (values : [r₁,r₂,r₃,r₄,r₅,r₆,r₇].map (fun r => r.sign.exponent*(r.copies:Int)) =
      [2*s,2*s*(-d-c),2*s*c,2*s*d,-2*s,2*s*(1-d),2*s*(1-d-2*c+firstFifthSumOneShift s z)]) :
    trace (wordMatrix (kernelRunsSeed [r₁,r₂,r₃,r₄,r₅,r₆,r₇])) ≠ -(monomial 2) := by
  intro target
  obtain ⟨r,x,y,nx,ny,hc,hd⟩ := region_cover s z c d sign diff cLong dLong fLong bSign gLong gSign
  have nonzero := leading_eq s z r x y nx ny sign diff
  have above := high_degree s z r x y nx ny sign diff
  have exponentValues : ((firstExponent s)::remainingExponents s z).map (fun e => e.degree c d) =
      [r₁,r₂,r₃,r₄,r₅,r₆,r₇].map (fun r => r.sign.exponent*(r.copies:Int)) := by
    rw [values]
    simp only [firstExponent,remainingExponents,List.map_cons,List.map_nil,
      degree_scale,degree_add,degree_fixed,List.cons.injEq,and_true]
    simp only [Exponent.degree,Int.one_mul,Int.zero_mul,Int.zero_add,Int.add_zero]
    repeat' constructor <;> grind only
  have numerator := affineKernelTrace_eq c d (firstExponent s) (remainingExponents s z) r₁ _ alt exponentValues
  rw [first,target] at numerator
  have specializeRegion : specialize x y (regionTrace s z r) =
      specialize c d (affineKernelTrace false (firstExponent s) (remainingExponents s z)) := by
    unfold regionTrace
    rw [specialize_rebase,hc,hd]
  rw [specializeRegion,numerator] at nonzero
  have monoBound : DegreeLE (monomial 2) 2 := degreeLE_ofPolynomial (by decide : ∀ t ∈ ([(2,1)] : Polynomial), t.1 ≤ 2)
  have targetBound : DegreeLE (-(monomial 2)) 2 := by
    intro j hj
    rw [laurentCoefficient_neg,monoBound j hj,Int.neg_zero]
  have bound : DegreeLE (basisFactor^7 * -(monomial 2)) 16 := (basisFactor_bound.pow 7).mul targetBound
  change laurentCoefficient (basisFactor^7 * -(monomial 2)) ((leading s z r).degree x y) = -1 at nonzero
  rw [bound _ above] at nonzero
  omega

end Jones.TL₄.FoldKernelTransfer
