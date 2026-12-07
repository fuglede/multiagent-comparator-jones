import Proofs.FourStrandSquaredSevenFiveLongFifthEqualCertificate

/-! The two equal-sign sums have trace coefficients outside the required range. -/

namespace Jones.TL₄.FoldKernelTransfer

open SparseLaurent LaurentCornerMatrix Lean.Grind FirstFifthEqual
open AffineLaurent (Exponent specialize degree_scale degree_add degree_fixed)

private theorem degree_on_region (s z : Int) (r : Region) (x y : Int) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) : 16 < (leading s z r).degree x y := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> cases r <;>
    simp [leading,shift,Exponent.degree] <;> omega

private theorem region_cover (s z X D T : Int) (left : T= -1 ∨ (T= -2 ∧ z=0 ∧ 5 ≤ X))
    (xLong : X ≤ -1 ∨ 5 ≤ X) (dLong : D ≤ -3 ∨ 3 ≤ D)
    (fLong : T-D ≤ -3 ∨ 3 ≤ T-D) (bLong : D-X*T ≤ -3 ∨ 3 ≤ D-X*T)
    (gLong : D-X*T+T-X+shift s z ≤ -3 ∨ 3 ≤ D-X*T+T-X+shift s z)
    (df : D*(T-D) < 0) (bd : 0 < (D-X*T)*D) (bg : 0 < (D-X*T)*(D-X*T+T-X+shift s z)) :
    ∃ r ∈ regions z, ∃ x y : Int, 0 ≤ x ∧ 0 ≤ y ∧ sum r=T ∧
      (regionExponents s z r).1.degree x y=X ∧ (regionExponents s z r).2.degree x y=D := by
  let shiftValue := shift s z
  rcases left with rfl | ⟨rfl,z0,xHigh⟩
  · have negB : D < 0 → D+X ≤ -3 := by
      intro neg
      have bNeg := Int.neg_of_mul_pos_left bd neg
      rcases bLong with lo | hi <;> omega
    have posB : 0 < D → 3 ≤ D+X := by
      intro pos
      have bPos := Int.pos_of_mul_pos_left bd pos
      rcases bLong with lo | hi <;> omega
    rcases dLong with lowD | highD
    · rcases xLong with lowX | highX
      · have fPos := Int.pos_of_mul_neg_right df (by omega : D < 0)
        have below : D ≤ -4 := by rcases fLong with lo | hi <;> omega
        refine ⟨.minusOneNegativeNegative,by simp [regions],-1-X,-4-D,by omega,by omega,rfl,?_⟩
        simp only [regionExponents,Exponent.degree]
        constructor <;> omega
      · have bBound := negB (by omega)
        refine ⟨.minusOnePositiveNegative,by simp [regions],X-5,-3-X-D,by omega,by omega,rfl,?_⟩
        simp only [regionExponents,Exponent.degree]
        constructor <;> omega
    · rcases xLong with lowX | highX
      · have bBound := posB (by omega)
        refine ⟨.minusOneNegativePositive,by simp [regions],-1-X,D+X-3,by omega,by omega,rfl,?_⟩
        simp only [regionExponents,Exponent.degree]
        constructor <;> omega
      · have bPos := Int.pos_of_mul_pos_left bd (by omega : 0 < D)
        have gPos := Int.pos_of_mul_pos_right bg bPos
        have gLarge : 4-shiftValue ≤ D := by rcases gLong with lo | hi <;> dsimp only [shiftValue] <;> omega
        refine ⟨.minusOnePositivePositive,by simp [regions],X-5,D-4+shiftValue,by omega,by omega,rfl,?_⟩
        simp only [regionExponents,Exponent.degree,shiftValue]
        constructor <;> omega
  · rcases dLong with lowD | highD
    · have bNeg := Int.neg_of_mul_pos_left bd (by omega : D < 0)
      have bBound : D ≤ -3-2*X := by rcases bLong with lo | hi <;> omega
      refine ⟨.minusTwoNegative,by simp [regions,z0],X-5,-3-2*X-D,by omega,by omega,rfl,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega
    · refine ⟨.minusTwoPositive,by simp [regions,z0],X-5,D-3,by omega,by omega,rfl,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega

/-- The trace of the equal-sign rows differs from the target. For the
negative prefix sum and positive fourth exponent, use the reciprocal trace. -/
theorem firstFifthEqual_trace_ne (s z X D T : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (left : T= -1 ∨ (T= -2 ∧ z=0 ∧ 5 ≤ X)) (xLong : X ≤ -1 ∨ 5 ≤ X)
    (dLong : D ≤ -3 ∨ 3 ≤ D) (fLong : T-D ≤ -3 ∨ 3 ≤ T-D)
    (bLong : D-X*T ≤ -3 ∨ 3 ≤ D-X*T)
    (gLong : D-X*T+T-X+shift s z ≤ -3 ∨ 3 ≤ D-X*T+T-X+shift s z)
    (df : D*(T-D) < 0) (bd : 0 < (D-X*T)*D) (bg : 0 < (D-X*T)*(D-X*T+T-X+shift s z))
    (r₁ r₂ r₃ r₄ r₅ r₆ r₇ : KernelRun) (first : r₁.second = false)
    (alt : Alternating r₁ [r₂,r₃,r₄,r₅,r₆,r₇])
    (values : [r₁,r₂,r₃,r₄,r₅,r₆,r₇].map (fun r => r.sign.exponent*(r.copies:Int)) =
      [2*s,2*s*(D-X*T),2*s*(X-2),2*s*D,2*s,2*s*(T-D),2*s*(D-X*T+T-X+shift s z)]) :
    trace (wordMatrix (kernelRunsSeed [r₁,r₂,r₃,r₄,r₅,r₆,r₇])) ≠ -(monomial 2) := by
  intro target
  obtain ⟨r,mem,x,y,nx,ny,tValue,xValue,dValue⟩ :=
    region_cover s z X D T left xLong dLong fLong bLong gLong df bd bg
  have actual := leading_eq s z r x y nx ny sign diff mem
  have above := degree_on_region s z r x y nx ny sign diff
  have exponentValues : ((firstExponent s)::remainingExponents s z T).map (fun e => e.degree X D) =
      [r₁,r₂,r₃,r₄,r₅,r₆,r₇].map (fun r => r.sign.exponent*(r.copies:Int)) := by
    rw [values]
    simp only [firstExponent,remainingExponents,List.map_cons,List.map_nil,
      degree_scale,degree_add,degree_fixed,List.cons.injEq,and_true]
    simp only [Exponent.degree,Int.one_mul,Int.zero_mul,Int.zero_add,Int.add_zero]
    repeat' constructor <;> grind only
  have exactTrace := affineKernelTrace_eq X D (firstExponent s) (remainingExponents s z T) r₁ _ alt exponentValues
  rw [first,target] at exactTrace
  change specialize X D (affineKernelTrace false (firstExponent s) (remainingExponents s z T)) =
    basisFactor^7 * -(monomial 2) at exactTrace
  rw [specialize_regionTrace s z r x y X D xValue dValue,tValue,exactTrace] at actual
  have monoBound (n : Int) : DegreeLE (-(monomial n)) n := by
    have base : DegreeLE (monomial n) n := degreeLE_ofPolynomial (by simp : ∀ t ∈ ([(n,1)] : Polynomial), t.1 ≤ n)
    intro j hj
    rw [laurentCoefficient_neg,base j hj,Int.neg_zero]
  cases h : useReciprocal r
  · have bound : DegreeLE (basisFactor^7 * -(monomial 2)) 16 := (basisFactor_bound.pow 7).mul (monoBound 2)
    simp only [h,Bool.false_eq_true,ite_false] at actual
    rw [bound _ above] at actual
    omega
  · have bound : DegreeLE ((reciprocal basisFactor)^7 * -(monomial (-2))) (-2) :=
      (reciprocal_basisFactor_bound.pow 7).mul (monoBound (-2))
    simp only [h,ite_true,reciprocal_mul,reciprocal_pow,reciprocal_neg,reciprocal_monomial] at actual
    rw [bound _ (by omega)] at actual
    omega

end Jones.TL₄.FoldKernelTransfer
