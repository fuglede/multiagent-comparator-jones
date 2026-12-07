import Proofs.IntegerQuadraticRoots
import Proofs.IntegerSignPolynomial

/-! Integer root obstruction for the zero-sum first-fourth case. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind IntegerSignPolynomial
attribute [local instance] Lean.Grind.Ring.intCast

private def slope [Sub K] [Mul K] (k : Int → K) (z : Int) (f : K) : K :=
  k 8*f*f-k (30-4*z)*f-k (11+14*z)

private def constant [Add K] [Mul K] (k : Int → K) (z : Int) (f : K) : K :=
  (f+k 1)*(k (26+12*z)*f+k (13+28*z))

/-- The area-reduced third derivative uses this quadratic in the
normalized second exponent. -/
def fiveLongFirstFourthZeroSumQuadratic [Add K] [Sub K] [Mul K]
    (k : Int → K) (z : Int) (b f : K) : K :=
  k (-72)*b*b+k 4*(slope k z f)*b-constant k z f

/-- Coefficient specialization of the zero-sum quadratic. -/
theorem map_fiveLongFirstFourthZeroSumQuadratic [Add A] [Sub A] [Mul A] [Add K] [Sub K] [Mul K]
    (map : A → K) (cA : Int → A) (cK : Int → K) (map_const : ∀ n, map (cA n) = cK n)
    (map_add : ∀ x y, map (x+y) = map x+map y) (map_sub : ∀ x y, map (x-y) = map x-map y)
    (map_mul : ∀ x y, map (x*y) = map x*map y) (z : Int) (b f : A) :
    map (fiveLongFirstFourthZeroSumQuadratic cA z b f) =
      fiveLongFirstFourthZeroSumQuadratic cK z (map b) (map f) := by
  simp only [fiveLongFirstFourthZeroSumQuadratic,slope,constant,map_const,map_add,map_sub,map_mul]

private theorem no_between_squares (lo n : Int) (pos : 0 ≤ lo)
    (lower : lo*lo < n*n) (upper : n*n < (lo+1)*(lo+1)) : False := by
  let r : Int := n.natAbs
  have nonneg : 0 ≤ r := by omega
  have square : r*r = n*n := Int.natAbs_mul_self' n
  by_cases small : r ≤ lo
  · have le := Int.mul_self_le_mul_self nonneg small
    omega
  · have le := Int.mul_self_le_mul_self (a := lo+1) (b := r) (by omega) (by omega)
    omega

private def lowerSquareRoot [Sub K] [Mul K] (k : Int → K) (z : Int) (f : K) : K :=
  slope k z f-k (30+13*z)

private def discrim [Add K] [Sub K] [Mul K] (k : Int → K) (z : Int) (f : K) : K :=
  slope k z f*slope k z f-k 18*constant k z f

private def squareMargin [Add K] [Sub K] [Mul K] (k : Int → K) (z : Int) (f : K) (i : Fin 3) : K :=
  let lo := lowerSquareRoot k z f
  let d := discrim k z f
  if i=0 then lo else if i=1 then d-lo*lo else (lo+k 1)*(lo+k 1)-d

private def marginRay (z base : Int) (i : Fin 3) : IntegerSignPolynomial :=
  squareMargin const z (if base < 0 then const base-var 0 else const base+var 0) i

private theorem ray_checked (z base : Int) (diff : z=0 ∨ z=1) (sign : base=1000 ∨ base= -1000) :
    (List.finRange 3).all (fun i => (marginRay z base i).positive) = true := by
  rcases diff with rfl | rfl <;> rcases sign with rfl | rfl <;> decide +kernel

private theorem margin_pos (z f : Int) (diff : z=0 ∨ z=1) (large : 1000 ≤ f ∨ f ≤ -1000)
    (i : Fin 3) : 0 < squareMargin id z f i := by
  let base : Int := if 1000 ≤ f then 1000 else -1000
  let u := fun _ : Nat => if base < 0 then base-f else f-base
  have side : base=1000 ∨ base= -1000 := by unfold base; split <;> omega
  have nonneg (i : Nat) : 0 ≤ u i := by
    rcases large with hp | hn
    · simp [u,base,hp] <;> omega
    · have hp : ¬ 1000 ≤ f := by omega
      simp [u,base,hp] <;> omega
  have restored : (if base < 0 then base-u 0 else base+u 0) = f := by
    by_cases h : base < 0 <;> simp [u,h] <;> omega
  have eval : (marginRay z base i).eval u = squareMargin id z f i := by
    unfold marginRay
    have exponent : (if base < 0 then const base-var 0 else const base+var 0).eval u = f := by
      by_cases h : base < 0 <;> simpa [h] using restored
    unfold squareMargin
    by_cases iZero : i=0 <;> by_cases iOne : i=1 <;>
      simp [iZero,iOne,lowerSquareRoot,discrim,slope,constant,exponent]
  have passes := List.all_eq_true.mp (ray_checked z base diff side) i (List.mem_finRange i)
  exact eval ▸ eval_pos_of_positive u nonneg _ passes

private theorem no_large_root (b f z : Int) (large : 1000 ≤ f ∨ f ≤ -1000)
    (diff : z=0 ∨ z=1) (root : fiveLongFirstFourthZeroSumQuadratic id z b f=0) : False := by
  let n := 36*b-slope id z f
  have square : n*n = discrim id z f := by
    change (36*b-slope id z f)*(36*b-slope id z f) = _
    unfold fiveLongFirstFourthZeroSumQuadratic at root
    simp only [id_eq] at root
    unfold discrim
    simp only [id_eq]
    grind only
  have lo : 0 < lowerSquareRoot id z f := by simpa [squareMargin] using margin_pos z f diff large 0
  have lower : 0 < discrim id z f-(lowerSquareRoot id z f)*(lowerSquareRoot id z f) := by
    simpa [squareMargin] using margin_pos z f diff large 1
  have upper : 0 < (lowerSquareRoot id z f+1)*(lowerSquareRoot id z f+1)-discrim id z f := by
    simpa [squareMargin] using margin_pos z f diff large 2
  exact no_between_squares (lowerSquareRoot id z f) n (by omega) (by omega) (by omega)

private def finiteCheck (z : Int) (flip : Bool) : Bool :=
  (List.range' 3 997).all fun n =>
    let f : Int := if flip then -(n : Int) else n
    ((integerQuadraticRoots (-72) (4*slope id z f) (-constant id z f)).filter fun b =>
      3 ≤ b.natAbs && 3 ≤ (-1-b).natAbs).isEmpty

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
private theorem finite_checked (z : Int) (flip : Bool) (diff : z=0 ∨ z=1) : finiteCheck z flip = true := by
  rcases diff with rfl | rfl <;> cases flip <;> decide +kernel

/-- The quadratic has no roots compatible with three longer runs in
the zero-sum row. -/
theorem fiveLongFirstFourthZeroSumQuadratic_ne (b f z : Int) (diff : z=0 ∨ z=1)
    (bLong : 3 ≤ b.natAbs) (cLong : 3 ≤ (-1-b).natAbs) (fLong : 3 ≤ f.natAbs) :
    fiveLongFirstFourthZeroSumQuadratic id z b f ≠ 0 := by
  intro root
  by_cases large : 1000 ≤ f ∨ f ≤ -1000
  · exact no_large_root b f z large diff root
  · let flip : Bool := decide (f<0)
    have fEq : (if flip then -(f.natAbs : Int) else (f.natAbs : Int)) = f := by
      by_cases neg : f<0 <;> simp [flip,neg] <;> omega
    have range : f.natAbs ∈ List.range' 3 997 := List.mem_range'_1.mpr ⟨fLong,by omega⟩
    have checked := List.all_eq_true.mp (finite_checked z flip diff) f.natAbs range
    dsimp only at checked
    rw [fEq] at checked
    let roots := (integerQuadraticRoots (-72) (4*slope id z f) (-constant id z f)).filter fun b =>
      3 ≤ b.natAbs && 3 ≤ (-1-b).natAbs
    have equation : -72*b*b+4*slope id z f*b+(-constant id z f)=0 := by
      simpa [fiveLongFirstFourthZeroSumQuadratic,Int.sub_eq_add_neg] using root
    have member : b ∈ roots := List.mem_filter.mpr ⟨mem_integerQuadraticRoots_of_root
      (-72) (4*slope id z f) (-constant id z f) b (by decide) equation,by simp [bLong,cLong]⟩
    change roots.isEmpty = true at checked
    cases roots <;> simp_all

end Jones.TL₄.FoldKernelTransfer
