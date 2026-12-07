import Proofs.TemperleyLiebLoopJones
import Proofs.JonesCrossingSkein
import Proofs.JonesValueAtOne

/-! Skein relations in the three marked signs of an outer triple.
After deleting two of the marked crossings, the last one destabilizes.
This makes every mixed two-sign difference depend on the same narrower
closed braid. -/

namespace Jones.OuterTripleSkein

open TemperleyLiebLoop (outerTripleBraidWord)

/-- Incorporate the three monomial factors in the normalized skein
relation into the coefficient of an outer-triple signing. -/
def phasedJones (a b c : BraidWord n) (s t u : Sign) (e : Int) : Int :=
  jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩
    (e - 4*t.exponent - 4*u.exponent - 4*s.exponent)

private def deletedFirst (a b c : BraidWord n) (t u : Sign) : BraidWord (n+1) :=
  a.map Crossing.widen ++ ⟨Fin.last n,t⟩ ::
    (b.map Crossing.widen ++ ⟨Fin.last n,u⟩ :: c.map Crossing.widen)

private def phasedDeletedFirst (a b c : BraidWord n) (t u : Sign) (e : Int) : Int :=
  jonesCoefficient ⟨n+1,deletedFirst a b c t u⟩ (e - 4*t.exponent - 4*u.exponent)

/-- The polynomial of the narrower braid obtained by concatenating
the three interior blocks. -/
def innerJones (a b c : BraidWord n) : Int → Int := jonesCoefficient ⟨n,a ++ b ++ c⟩

private theorem innerJones_cycle (a b c : BraidWord n) : innerJones a b c = innerJones b c a := by
  simpa only [innerJones,List.append_assoc] using jonesCoefficient_cycle a (b++c)

private theorem jones_single_outer (a b c : BraidWord n) (u : Sign) :
    jonesCoefficient ⟨n+1,a.map Crossing.widen ++ b.map Crossing.widen ++
      ⟨Fin.last n,u⟩ :: c.map Crossing.widen⟩ = innerJones a b c := by
  have rotate := jonesCoefficient_cycle
    (a.map Crossing.widen ++ b.map Crossing.widen ++ [⟨Fin.last n,u⟩]) (c.map Crossing.widen)
  have trim := jonesCoefficient_stabilize (c++a++b) u
  calc
    _ = jonesCoefficient ⟨n+1,(c++a++b).map Crossing.widen ++ [⟨Fin.last n,u⟩]⟩ := by
      simpa only [List.append_assoc,List.map_append,List.singleton_append] using rotate
    _ = jonesCoefficient ⟨n,c++a++b⟩ := trim
    _ = innerJones a b c := innerJones_cycle c a b

theorem phasedJones_cycle (a b c : BraidWord n) (s t u : Sign) :
    phasedJones a b c s t u = phasedJones b c a t u s := by
  have move : jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩ =
      jonesCoefficient ⟨n+1,outerTripleBraidWord b c a t u s⟩ := by
    simpa only [outerTripleBraidWord,List.append_assoc,List.cons_append] using
      jonesCoefficient_cycle (⟨Fin.last n,s⟩ :: a.map Crossing.widen)
        (⟨Fin.last n,t⟩ :: (b.map Crossing.widen ++ ⟨Fin.last n,u⟩ :: c.map Crossing.widen))
  funext e
  unfold phasedJones
  rw [move,show e - 4*t.exponent - 4*u.exponent - 4*s.exponent =
    e - 4*u.exponent - 4*s.exponent - 4*t.exponent by omega]

private theorem switch_first (a b c : BraidWord n) (t u : Sign) (e : Int) :
    phasedJones a b c .positive t u e - phasedJones a b c .negative t u e =
      phasedDeletedFirst a b c t u (e+2) - phasedDeletedFirst a b c t u (e-2) := by
  unfold phasedJones phasedDeletedFirst
  rw [show e+2-4*t.exponent-4*u.exponent = (e-4*t.exponent-4*u.exponent)+2 by omega,
    show e-2-4*t.exponent-4*u.exponent = (e-4*t.exponent-4*u.exponent)-2 by omega]
  exact jonesCoefficient_skein [] (deletedFirst a b c t u) (Fin.last n) (e-4*t.exponent-4*u.exponent)

private theorem switch_deleted (a b c : BraidWord n) (u : Sign) (e : Int) :
    phasedDeletedFirst a b c .positive u e - phasedDeletedFirst a b c .negative u e =
      innerJones a b c (e-4*u.exponent+2) - innerJones a b c (e-4*u.exponent-2) := by
  have skein := jonesCoefficient_skein (a.map Crossing.widen)
    (b.map Crossing.widen ++ ⟨Fin.last n,u⟩::c.map Crossing.widen) (Fin.last n) (e-4*u.exponent)
  have shifted (t : Sign) : e-4*t.exponent-4*u.exponent = (e-4*u.exponent)-4*t.exponent := by omega
  unfold phasedDeletedFirst deletedFirst
  rw [shifted,shifted]
  have trim : jonesCoefficient ⟨n+1,a.map Crossing.widen ++
      (b.map Crossing.widen ++ ⟨Fin.last n,u⟩::c.map Crossing.widen)⟩ = innerJones a b c := by
    simpa only [List.append_assoc] using jones_single_outer a b c u
  rwa [trim] at skein

/-- Apply the difference of the two opposite shifts in the Jones
skein relation twice. -/
def secondDifference (coeff : Int → Int) (e : Int) : Int :=
  coeff (e+4) - 2*coeff e + coeff (e-4)

/-- The mixed difference in the first two signs is the second
skein difference of the narrower braid. -/
theorem first_two_signs (a b c : BraidWord n) (u : Sign) (e : Int) :
    phasedJones a b c .positive .positive u e - phasedJones a b c .negative .positive u e -
      (phasedJones a b c .positive .negative u e - phasedJones a b c .negative .negative u e) =
      secondDifference (innerJones a b c) (e-4*u.exponent) := by
  rw [switch_first,switch_first]
  have upper := switch_deleted a b c u (e+2)
  have lower := switch_deleted a b c u (e-2)
  unfold secondDifference
  rw [show e+2-4*u.exponent+2 = e-4*u.exponent+4 by omega,
    show e+2-4*u.exponent-2 = e-4*u.exponent by omega] at upper
  rw [show e-2-4*u.exponent+2 = e-4*u.exponent by omega,
    show e-2-4*u.exponent-2 = e-4*u.exponent-4 by omega] at lower
  omega

/-- The same narrower skein difference controls the second and third
signs. -/
theorem last_two_signs (a b c : BraidWord n) (s : Sign) (e : Int) :
    phasedJones a b c s .positive .positive e - phasedJones a b c s .negative .positive e -
      (phasedJones a b c s .positive .negative e - phasedJones a b c s .negative .negative e) =
      secondDifference (innerJones a b c) (e-4*s.exponent) := by
  have first := first_two_signs b c a s e
  simpa only [← phasedJones_cycle a b c,← innerJones_cycle a b c] using first

/-- The same narrower skein difference controls the first and third
signs. -/
theorem first_last_signs (a b c : BraidWord n) (t : Sign) (e : Int) :
    phasedJones a b c .positive t .positive e - phasedJones a b c .negative t .positive e -
      (phasedJones a b c .positive t .negative e - phasedJones a b c .negative t .negative e) =
      secondDifference (innerJones a b c) (e-4*t.exponent) := by
  have first := first_two_signs c a b t e
  simp only [phasedJones_cycle c a b,innerJones_cycle c a b] at first
  omega

private theorem sub_negative_four (e : Int) : e-(-4) = e+4 := by omega

/-- Interpret the positive-sign flag in the signing formula. -/
def signFromPositive (positive : Bool) : Sign := if positive then .positive else .negative

/-- Every signing of the outer triple is determined by the all-negative
signing, the three single switches, and the same narrower Jones trace.
The Boolean arguments select positive sign at the marked crossings. -/
theorem phasedJones_sign_formula (a b c : BraidWord n) (p q r : Bool) (e : Int) :
    let base := phasedJones a b c .negative .negative .negative e
    let x := phasedJones a b c .positive .negative .negative e - base
    let y := phasedJones a b c .negative .positive .negative e - base
    let z := phasedJones a b c .negative .negative .positive e - base
    let pair := secondDifference (innerJones a b c) (e+4)
    let extra := secondDifference (innerJones a b c) (e-4) - pair
    phasedJones a b c (signFromPositive p) (signFromPositive q) (signFromPositive r) e =
      base + (if p then x else 0) + (if q then y else 0) + (if r then z else 0) +
        (if p && q then pair else 0) + (if p && r then pair else 0) + (if q && r then pair else 0) +
        (if p && q && r then extra else 0) := by
  have ab := first_two_signs a b c .negative e
  have ac := first_last_signs a b c .negative e
  have bc := last_two_signs a b c .negative e
  have high := first_two_signs a b c .positive e
  simp only [Sign.exponent,Int.mul_neg,Int.mul_one,sub_negative_four] at ab ac bc high
  cases p <;> cases q <;> cases r <;> simp [signFromPositive] <;> omega

/-- Exchanging the first two opposite signs has the same coefficient
defect in either signing of the third crossing, after the skein shifts. -/
theorem swap_defect (a b c : BraidWord n) (e : Int) :
    phasedJones a b c .positive .negative .positive e - phasedJones a b c .negative .positive .positive e =
      phasedJones a b c .positive .negative .negative e - phasedJones a b c .negative .positive .negative e := by
  have ac := first_last_signs a b c .negative e
  have bc := last_two_signs a b c .negative e
  omega

/-- A swap of opposite signs preserves the Jones polynomial in one
signing of the third crossing exactly when it preserves it in the other. -/
theorem swap_preserves_iff (a b c : BraidWord n) :
    jonesCoefficient ⟨n+1,outerTripleBraidWord a b c .positive .negative .positive⟩ =
      jonesCoefficient ⟨n+1,outerTripleBraidWord a b c .negative .positive .positive⟩ ↔
    jonesCoefficient ⟨n+1,outerTripleBraidWord a b c .positive .negative .negative⟩ =
      jonesCoefficient ⟨n+1,outerTripleBraidWord a b c .negative .positive .negative⟩ := by
  constructor
  · intro equality
    funext e
    have swapped := swap_defect a b c (e-4)
    simp only [phasedJones,Sign.exponent,Int.mul_neg,Int.mul_one,sub_negative_four] at swapped
    rw [show e-4+4-4-4 = e-8 by omega,show e-4-4-4+4 = e-8 by omega,
      show e-4+4+4-4 = e by omega,show e-4-4+4+4 = e by omega,equality] at swapped
    omega
  · intro equality
    funext e
    have swapped := swap_defect a b c (e+4)
    simp only [phasedJones,Sign.exponent,Int.mul_neg,Int.mul_one,sub_negative_four] at swapped
    rw [show e+4+4-4-4 = e by omega,show e+4-4-4+4 = e by omega,
      show e+4+4+4-4 = e+8 by omega,show e+4-4+4+4 = e+8 by omega,equality] at swapped
    omega

private theorem secondDifference_injective_of_support {f g : Int → Int} (bound : Int)
    (endSupport : ∀ e, bound < e → f e = 0 ∧ g e = 0)
    (equal : secondDifference f = secondDifference g) : f = g := by
  let forward (h : Int → Int) (e : Int) := h (e+4) - h e
  have sameForward : forward f = forward g := by
    apply CoefficientSupport.eq_of_periodic_difference 4 bound (by decide)
    · intro e above
      simp only [forward,(endSupport e above).1,(endSupport e above).2,
        (endSupport (e+4) (by omega)).1,(endSupport (e+4) (by omega)).2]
    · intro e
      have step := congrFun equal (e+4)
      simp only [secondDifference,show e+4-4 = e by omega] at step
      dsimp only [forward]
      omega
  apply CoefficientSupport.eq_of_periodic_difference 4 bound (by decide)
  · intro e above
    rw [(endSupport e above).1,(endSupport e above).2]
  · intro e
    have same := congrFun sameForward e
    dsimp only [forward] at same
    omega

private def phasedUnit (s t u : Sign) (e : Int) : Int :=
  oneCoefficient (e-4*t.exponent-4*u.exponent-4*s.exponent)

private theorem unit_mixed_difference (e : Int) (u : Sign) :
    phasedUnit .positive .positive u e - phasedUnit .negative .positive u e -
      (phasedUnit .positive .negative u e - phasedUnit .negative .negative u e) =
      secondDifference (loopPowerCoefficient 2) (e-4*u.exponent) := by
  let d := e-4*u.exponent
  change oneCoefficient (e-4*1-4*u.exponent-4*1) -
      oneCoefficient (e-4*1-4*u.exponent-4*(-1)) -
      (oneCoefficient (e-4*(-1)-4*u.exponent-4*1) -
        oneCoefficient (e-4*(-1)-4*u.exponent-4*(-1))) =
      secondDifference (loopPowerCoefficient 2) d
  rw [show e-4*1-4*u.exponent-4*1 = d-8 by dsimp [d]; omega,
    show e-4*1-4*u.exponent-4*(-1) = d by dsimp [d]; omega,
    show e-4*(-1)-4*u.exponent-4*1 = d by dsimp [d]; omega,
    show e-4*(-1)-4*u.exponent-4*(-1) = d+8 by dsimp [d]; omega]
  simp only [secondDifference,loopPowerCoefficient,Int.sub_eq_add_neg,Int.add_assoc,Int.reduceAdd,Int.add_zero]
  omega

/-- If all four signings with the third sign fixed have unit Jones
polynomial, the inner closure has the polynomial of the three-component
unlink. -/
theorem innerJones_of_unit_face (a b c : BraidWord n) (u : Sign)
    (unit : ∀ s t, jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩ = oneCoefficient) :
    innerJones a b c = loopPowerCoefficient 2 := by
  let inner := (⟨n,a++b++c⟩ : Braid)
  apply secondDifference_injective_of_support (max (CoefficientSupport.exponentInterval inner).2 4)
  · intro e above
    have aboveInner : (CoefficientSupport.exponentInterval inner).2 < e :=
      Int.lt_of_le_of_lt (Int.le_max_left _ _) above
    have aboveLoop : 4 < e := Int.lt_of_le_of_lt (Int.le_max_right _ _) above
    exact ⟨CoefficientSupport.jonesCoefficient_outside inner e (.inr aboveInner),
      CoefficientSupport.loopPowerCoefficient_outside 2 e (by omega)⟩
  · funext d
    let e := d+4*u.exponent
    have mixed := first_two_signs a b c u e
    have reference := unit_mixed_difference e u
    have phase (s t : Sign) : phasedJones a b c s t u e = phasedUnit s t u e := by
      unfold phasedJones phasedUnit
      rw [unit s t]
    rw [phase,phase,phase,phase] at mixed
    have shift : e-4*u.exponent = d := by dsimp [e]; omega
    rw [shift] at mixed reference
    exact mixed.symm.trans reference

private def defect (a b c : BraidWord n) (s t u : Sign) (e : Int) : Int :=
  phasedJones a b c s t u e - phasedUnit s t u e

private theorem defect_mixed_zero (a b c : BraidWord n) (u : Sign) (e : Int)
    (inner : innerJones a b c = loopPowerCoefficient 2) :
    defect a b c .positive .positive u e - defect a b c .negative .positive u e -
      (defect a b c .positive .negative u e - defect a b c .negative .negative u e) = 0 := by
  have mixed := first_two_signs a b c u e
  rw [inner] at mixed
  have reference := unit_mixed_difference e u
  unfold defect
  omega

/-- Seven unit Jones signings of an outer triple force the eighth
signing to have unit Jones polynomial as well. -/
theorem eighth_unit_of_seven (a b c : BraidWord n) (s t u : Sign)
    (other : ∀ s' t' u', s' ≠ s ∨ t' ≠ t ∨ u' ≠ u →
      jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s' t' u'⟩ = oneCoefficient) :
    jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩ = oneCoefficient := by
  have opposite : u.flip ≠ u := by cases u <;> decide
  have inner := innerJones_of_unit_face a b c u.flip (fun s' t' => other s' t' u.flip (.inr (.inr opposite)))
  funext e
  let d := e+4*t.exponent+4*u.exponent+4*s.exponent
  have mixed := defect_mixed_zero a b c u d inner
  have vanish (s' t' : Sign) (different : s' ≠ s ∨ t' ≠ t) : defect a b c s' t' u d = 0 := by
    have unit : jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s' t' u⟩ = oneCoefficient :=
      other s' t' u (different.elim Or.inl (fun ne => .inr (.inl ne)))
    simp only [defect,phasedJones,phasedUnit,unit,Int.sub_self]
  have zero : defect a b c s t u d = 0 := by
    cases s <;> cases t
    · have np := vanish .negative .positive (by decide)
      have pn := vanish .positive .negative (by decide)
      have nn := vanish .negative .negative (by decide)
      omega
    · have pp := vanish .positive .positive (by decide)
      have np := vanish .negative .positive (by decide)
      have nn := vanish .negative .negative (by decide)
      omega
    · have pp := vanish .positive .positive (by decide)
      have pn := vanish .positive .negative (by decide)
      have nn := vanish .negative .negative (by decide)
      omega
    · have pp := vanish .positive .positive (by decide)
      have pn := vanish .positive .negative (by decide)
      have np := vanish .negative .positive (by decide)
      omega
  change jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩
      (d-4*t.exponent-4*u.exponent-4*s.exponent) -
    oneCoefficient (d-4*t.exponent-4*u.exponent-4*s.exponent) = 0 at zero
  rw [show d-4*t.exponent-4*u.exponent-4*s.exponent = e by dsimp [d]; omega] at zero
  exact Int.sub_eq_zero.mp zero

/-- If the narrower concatenation closes to a knot, each choice of
third sign has at least one nonunit signing of the first two crossings. -/
theorem nonunit_on_each_last_sign_of_inner_knot (a b c : BraidWord n)
    (knot : IsKnot ⟨n,a++b++c⟩) (u : Sign) :
    ∃ s t : Sign, jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩ ≠ oneCoefficient := by
  apply Classical.byContradiction
  intro absent
  have unit (s t : Sign) :
      jonesCoefficient ⟨n+1,outerTripleBraidWord a b c s t u⟩ = oneCoefficient :=
    Classical.byContradiction (fun nonunit => absent ⟨s,t,nonunit⟩)
  have inner := innerJones_of_unit_face a b c u unit
  let b₀ : Braid := ⟨n,a++b++c⟩
  have coefficients : SparseLaurent.coefficient (ExactEvaluator.referencePolynomial b₀) =
      SparseLaurent.coefficient (SparseLaurent.loopPolynomial 2) := by
    funext e
    rw [ExactEvaluator.referencePolynomial_correct,SparseLaurent.coefficient_loopPolynomial]
    exact congrFun inner e
  have values := SparseLaurent.weightedSum_congr coefficients (fun _ => 1)
  change SparseLaurent.valueAtOne (ExactEvaluator.referencePolynomial b₀) =
    SparseLaurent.valueAtOne (SparseLaurent.loopPolynomial 2) at values
  rw [jones_value_at_one_of_knot b₀ knot] at values
  exact (by decide +kernel : (1 : Int) ≠ SparseLaurent.valueAtOne (SparseLaurent.loopPolynomial 2)) values

end Jones.OuterTripleSkein
