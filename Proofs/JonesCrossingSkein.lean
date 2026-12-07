import Proofs.JonesMarkovInvariance
import Proofs.JonesCoefficientSupport

/-!
# Coefficient skein relation at a braid crossing

The oriented smoothing deletes the crossing. The cap-and-cup
contributions cancel between the two normalized state sums.
-/

namespace Jones

open SmoothingBlockReduction

private abbrev State (n : Nat) := Rows n × Int

private def capCoefficient (i : Fin n) (word : BraidWord n) (e : Int) : Int :=
  ((bracketStates word).map fun (rows,a) =>
    loopPowerCoefficient (componentCount ((i,.capCup)::rows) - 1) (e-a)).sum

private theorem bracketCoefficient_crossing (i : Fin n) (s : Sign) (word : BraidWord n) (e : Int) :
    bracketCoefficient (⟨i,s⟩ :: word) e =
      bracketCoefficient word (e-s.exponent) + capCoefficient i word (e+s.exponent) := by
  simp only [bracketCoefficient,capCoefficient,bracketStates,List.map_flatMap]
  generalize bracketStates word = states
  induction states with
  | nil => rfl
  | cons state states ih =>
    obtain ⟨rows,a⟩ := state
    simp only [List.flatMap_cons,List.cons_append,List.map_nil,List.nil_append,
      List.map_cons,List.sum_cons,componentCount_vertical_cons] at ih ⊢
    rw [show e - (a + s.exponent) = e - s.exponent - a by omega,
      show e - (a - s.exponent) = e + s.exponent - a by omega]
    omega

private theorem jonesCoefficient_skein_cons (i : Fin n) (word : BraidWord n) (e : Int) :
    jonesCoefficient ⟨n,⟨i,.positive⟩ :: word⟩ (e-4) -
        jonesCoefficient ⟨n,⟨i,.negative⟩ :: word⟩ (e+4) =
      jonesCoefficient ⟨n,word⟩ (e+2) - jonesCoefficient ⟨n,word⟩ (e-2) := by
  let d := (word.map fun c => c.sign.exponent).sum
  change (if (1+d) % 2 = 0 then 1 else -1) *
      bracketCoefficient (⟨i,.positive⟩ :: word) (e-4+3*(1+d)) -
    (if (-1+d) % 2 = 0 then 1 else -1) *
      bracketCoefficient (⟨i,.negative⟩ :: word) (e+4+3*(-1+d)) =
    (if d % 2 = 0 then 1 else -1) * bracketCoefficient word (e+2+3*d) -
    (if d % 2 = 0 then 1 else -1) * bracketCoefficient word (e-2+3*d)
  rw [bracketCoefficient_crossing,bracketCoefficient_crossing]
  simp only [Sign.exponent]
  rw [show e-4+3*(1+d)-1 = e-2+3*d by omega,
    show e+4+3*(-1+d)-(-1) = e+2+3*d by omega,
    show e-4+3*(1+d)+1 = e+3*d by omega,
    show e+4+3*(-1+d)+(-1) = e+3*d by omega]
  by_cases even : d % 2 = 0
  · have left : (1+d) % 2 ≠ 0 := by omega
    have right : (-1+d) % 2 ≠ 0 := by omega
    simp only [even,left,right,ite_false,ite_true,Int.neg_mul,Int.one_mul]
    omega
  · have left : (1+d) % 2 = 0 := by omega
    have right : (-1+d) % 2 = 0 := by omega
    simp only [even,left,right,ite_false,ite_true,Int.neg_mul,Int.one_mul]
    omega

/-- In the variable A, the coefficient form of
`A^4 V₊ - A⁻⁴ V₋ = (A⁻² - A²) V₀` at a crossing in any context. -/
theorem jonesCoefficient_skein (front back : BraidWord n) (i : Fin n) (e : Int) :
    jonesCoefficient ⟨n,front ++ ⟨i,.positive⟩ :: back⟩ (e-4) -
        jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ (e+4) =
      jonesCoefficient ⟨n,front ++ back⟩ (e+2) - jonesCoefficient ⟨n,front ++ back⟩ (e-2) := by
  rw [jonesCoefficient_cycle front (⟨i,.positive⟩ :: back),
    jonesCoefficient_cycle front (⟨i,.negative⟩ :: back),jonesCoefficient_cycle front back]
  exact jonesCoefficient_skein_cons i (back ++ front) e

private theorem switch_eq_iff {p m z : Braid}
    (skein : ∀ e, jonesCoefficient p (e-4) - jonesCoefficient m (e+4) =
      jonesCoefficient z (e+2) - jonesCoefficient z (e-2)) :
    jonesCoefficient p = jonesCoefficient m ↔
      ∀ e, jonesCoefficient z e = -jonesCoefficient m (e-2) - jonesCoefficient m (e+2) := by
  constructor
  · intro same
    let f := jonesCoefficient z
    let g (e : Int) := -jonesCoefficient m (e-2) - jonesCoefficient m (e+2)
    let bound := max (CoefficientSupport.exponentInterval z).2
      ((CoefficientSupport.exponentInterval m).2 + 2)
    have vanish (e : Int) (above : bound < e) : f e = g e := by
      have hz := Int.le_max_left (CoefficientSupport.exponentInterval z).2
        ((CoefficientSupport.exponentInterval m).2 + 2)
      have hm := Int.le_max_right (CoefficientSupport.exponentInterval z).2
        ((CoefficientSupport.exponentInterval m).2 + 2)
      dsimp [bound] at above
      dsimp [f,g]
      rw [CoefficientSupport.jonesCoefficient_outside z _ (.inr (by omega)),
        CoefficientSupport.jonesCoefficient_outside m _ (.inr (by omega)),
        CoefficientSupport.jonesCoefficient_outside m _ (.inr (by omega))]
      rfl
    have period (e : Int) : f e - g e = f (e+4) - g (e+4) := by
      have h := skein (e+2)
      rw [same,show e+2-4 = e-2 by omega,show e+2+4 = e+4+2 by omega,
        show e+2+2 = e+4 by omega,show e+2-2 = e by omega] at h
      dsimp only [f,g]
      rw [show e+4-2 = e+2 by omega]
      omega
    exact congrFun (CoefficientSupport.eq_of_periodic_difference 4 bound (by decide) vanish period)
  · intro smoothing
    funext e
    have h := skein (e+4)
    rw [smoothing,smoothing] at h
    simp only [show e+4-4 = e by omega,
      show e+4+2-2 = e+4 by omega,show e+4+2+2 = e+4+4 by omega,
      show e+4-2-2 = e by omega,show e+4-2+2 = e+4 by omega] at h
    omega

/-- A crossing change preserves the full Jones polynomial exactly when
the oriented smoothing contributes one extra loop factor. -/
theorem jonesCoefficient_switch_eq_iff (front back : BraidWord n) (i : Fin n) :
    jonesCoefficient ⟨n,front ++ ⟨i,.positive⟩ :: back⟩ =
        jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ ↔
      ∀ e, jonesCoefficient ⟨n,front ++ back⟩ e =
        -jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ (e-2) -
          jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ (e+2) :=
  switch_eq_iff (jonesCoefficient_skein front back i)

/-- At a crossing whose switch unknots the closure, unit Jones coefficients
are equivalent to the oriented smoothing having the two-component unlink
coefficients `-A² - A⁻²`. -/
theorem unitJones_iff_smoothing_of_switch_unknot (front back : BraidWord n)
    (i : Fin n) (s : Sign) (switched : IsUnknot ⟨n,front ++ ⟨i,s.flip⟩ :: back⟩) :
    jonesCoefficient ⟨n,front ++ ⟨i,s⟩ :: back⟩ = oneCoefficient ↔
      jonesCoefficient ⟨n,front ++ back⟩ = loopPowerCoefficient 1 := by
  have unit := jonesCoefficient_eq_one_of_isUnknot switched
  have eq := jonesCoefficient_switch_eq_iff front back i
  cases s with
  | positive =>
    change jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: back⟩ = oneCoefficient at unit
    rw [unit] at eq
    exact eq.trans ⟨fun h => funext h,fun h => congrFun h⟩
  | negative =>
    change jonesCoefficient ⟨n,front ++ ⟨i,.positive⟩ :: back⟩ = oneCoefficient at unit
    rw [unit] at eq
    constructor
    · intro same
      have smoothing := eq.mp same.symm
      rw [same] at smoothing
      exact funext smoothing
    · intro smoothing
      have skein := jonesCoefficient_skein front back i
      rw [unit,smoothing] at skein
      funext e
      have h := skein (e-4)
      simp only [loopPowerCoefficient,show e-4+4 = e by omega,show e-4+2-2 = e-4 by omega,
        show e-4+2+2 = e by omega,show e-4-2-2 = e-4-4 by omega,
        show e-4-2+2 = e-4 by omega] at h
      omega

end Jones
