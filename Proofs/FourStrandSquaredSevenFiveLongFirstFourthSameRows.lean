import Proofs.FourStrandSquaredSevenFiveLongFirstFourthSameArithmetic
import Proofs.FourStrandSquaredSevenTwoLong
import Proofs.IntegerQuadraticRoots

/-! Resolve the finite and degenerate cases of the first-fourth quadratic. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- Recover the signed seed after normalizing the two equal single squares. -/
def fiveLongFirstFourthSameExponents (s e f z c : Int) (i : Fin 7) : Int :=
  let x := e+2
  let b := -(1+c+x*f)
  let originalZ := if s=1 then z else 1-z
  let g := originalZ+s*(b+1+f-x)
  (#v[s,s*b,s*c,s,s*(x-1-c),s*f,g])[i.val]

private def finiteCheck : Bool :=
  fiveLongFirstFourthSameFinitePairs.all fun (e,f) => ([0,1] : List Int).all fun z =>
    (integerQuadraticRoots 12 (fiveLongFirstFourthSameLinear id e f z)
      (fiveLongFirstFourthSameConstant id e f z)).all fun c =>
        ([1,-1] : List Int).all fun s =>
          !sevenSquaredTraceTest65537Table (fiveLongFirstFourthSameExponents s e f z c)

set_option maxHeartbeats 850000 in
private theorem finiteCheck_checked : finiteCheck = true := by decide +kernel

/-- The trace modulo 65537 rejects every integer root at a remaining finite parameter pair. -/
theorem fiveLongFirstFourthSame_finite_rejected (s e f z c : Int)
    (sign : s=1 ∨ s= -1) (difference : z=0 ∨ z=1)
    (finite : (e,f) ∈ fiveLongFirstFourthSameFinitePairs)
    (root : 12*c*c+fiveLongFirstFourthSameLinear id e f z*c+fiveLongFirstFourthSameConstant id e f z=0) :
    sevenSquaredTraceTest65537Table (fiveLongFirstFourthSameExponents s e f z c)=false := by
  have zMem : z ∈ ([0,1] : List Int) := by simpa using difference
  have sMem : s ∈ ([1,-1] : List Int) := by simpa using sign
  have roots := mem_integerQuadraticRoots_of_root _ _ _ _ (by decide : (12 : Int) ≠ 0) root
  have checkedPair := List.all_eq_true.mp finiteCheck_checked _ finite
  have checkedZ := List.all_eq_true.mp checkedPair _ zMem
  have checkedRoot := List.all_eq_true.mp checkedZ _ roots
  have result := List.all_eq_true.mp checkedRoot _ sMem
  simpa only [Bool.not_eq_true'] using result

private theorem fourth_row (b c f z δ : Int) (difference : z=0 ∨ z=1)
    (bValue : b=-(1+c+(-4+2)*f)) (bLong : b ≤ -3 ∨ 3 ≤ b) (opposite : b*c < 0)
    (δBound : -1 ≤ δ) (terminal : 0 < b*(δ+b+1+f-(-4+2)))
    (root : 12*c*c+fiveLongFirstFourthSameLinear id (-4) f z*c+
      fiveLongFirstFourthSameConstant id (-4) f z=0) : False := by
  let u := c-2*f
  have bEq : b= -1-u := by rw [bValue]; dsimp [u]; omega
  have uCase : u ≤ -4 ∨ 2 ≤ u := by omega
  have relation : (9+6*z)*f = 12*u*u+(18-12*z)*u-3-18*z := by
    have polynomial : 12*c*c+fiveLongFirstFourthSameLinear id (-4) f z*c+
        fiveLongFirstFourthSameConstant id (-4) f z =
        (12*u*u+(18-12*z)*u-3-18*z)-(9+6*z)*f := by
      simp only [fiveLongFirstFourthSameLinear,fiveLongFirstFourthSameConstant,id_eq,u]
      grind only
    rw [polynomial] at root
    omega
  rcases uCase with negative | positive
  · have squareBound : -4*u ≤ u*u := by
      rw [Int.mul_comm (-4) u]
      exact Int.mul_le_mul_of_nonpos_left (by omega) negative
    have scaled : (9+6*z)*c = 24*(u*u)+(45-18*z)*u-6-36*z := by
      calc
        _ = (9+6*z)*u+2*((9+6*z)*f) := by dsimp [u]; grind only
        _ = _ := by rw [relation]; grind only
    have cPos : 0 < c := by
      rcases difference with rfl | rfl <;> simp at scaled <;> omega
    have bPos : 0 < b := by omega
    have product := Int.mul_pos bPos cPos
    omega
  · have squareBound : 2*u ≤ u*u := by
      rw [Int.mul_comm 2 u]
      exact Int.mul_le_mul_of_nonneg_left positive (by omega)
    have scaled : (9+6*z)*(f-u+1) =
        12*(u*u)+(9-18*z)*u+6-12*z := by
      calc
        _ = (9+6*z)*f-(9+6*z)*u+(9+6*z) := by grind only
        _ = _ := by rw [relation]; grind only
    have floor : 0 < f-u+1 := by
      rcases difference with rfl | rfl <;> simp at scaled <;> omega
    have gPos : 0 < δ+b+1+f-(-4+2) := by omega
    have bNeg : b < 0 := by omega
    have product := Int.mul_neg_of_neg_of_pos bNeg gPos
    omega

/-- Sign constraints eliminate the rows for shifts minus four, minus three and minus one. -/
theorem fiveLongFirstFourthSame_special_rows (e f z c b δ : Int)
    (difference : z=0 ∨ z=1) (special : -4 ≤ e ∧ e ≤ 0)
    (bValue : b=-(1+c+(e+2)*f)) (bLong : b ≤ -3 ∨ 3 ≤ b) (cNonzero : c ≠ 0)
    (opposite : b*c < 0) (δBound : -1 ≤ δ)
    (terminal : 0 < b*(δ+b+1+f-(e+2)))
    (root : 12*c*c+fiveLongFirstFourthSameLinear id e f z*c+fiveLongFirstFourthSameConstant id e f z=0) :
    e= -2 ∨ e=0 := by
  have cases : e= -4 ∨ e= -3 ∨ e= -2 ∨ e= -1 ∨ e=0 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (fourth_row b c f z δ difference bValue bLong opposite δBound terminal root)
  · have factor :
        2*(c-f+1)*(6*c-12*f+3-6*z)=0 := by
      calc
        _ = 12*c*c+fiveLongFirstFourthSameLinear id (-3) f z*c+fiveLongFirstFourthSameConstant id (-3) f z := by
          simp only [fiveLongFirstFourthSameLinear,fiveLongFirstFourthSameConstant,id_eq]
          grind only
        _ = 0 := root
    rw [Int.mul_assoc] at factor
    rcases Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp factor).resolve_left (by decide)) with first | second
    · simp at bValue
      omega
    · omega
  · exact Or.inl rfl
  · have factor : c*(12*c-12*f+18-12*z)=0 := by
      calc
        _ = 12*c*c+fiveLongFirstFourthSameLinear id (-1) f z*c+fiveLongFirstFourthSameConstant id (-1) f z := by
          simp only [fiveLongFirstFourthSameLinear,fiveLongFirstFourthSameConstant,id_eq]
          grind only
        _ = 0 := root
    have impossible := (Int.mul_eq_zero.mp factor).resolve_left cNonzero
    omega
  · exact Or.inr rfl

end Jones.TL₄.FoldKernelTransfer
