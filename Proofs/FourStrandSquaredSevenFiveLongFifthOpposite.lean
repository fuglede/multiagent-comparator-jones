import Proofs.FourStrandSquaredSevenFiveLongFifthCore
import Proofs.IntegerSignPolynomial

/-! Control the area-reduced quadratic for opposite first-fifth single squares. -/

namespace Jones.TL₄.FoldKernelTransfer

open IntegerSignPolynomial Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private def linear [Add K] [Sub K] [Mul K] (k : Int → K) (p t z : K) : K :=
  k 2*(p-k 3)*t+k 2*p+k 1-k 2*z

private def margin [Add K] [Sub K] [Mul K] (k : Int → K) (p t z : K) : K :=
  let q := k 4*(p-k 2)*(p-k 3)*t*t+(p-k 2)*(k 4*p+k 3-k 6*z)*t
  let l := linear k p t z
  k 4*q-k 3*l*l

private theorem root_square (p d t z : Int) (root : fiveLongFifthOppositeQuadratic id p d t z=0) :
    let n := 4*d+linear id p t z
    3*(n*n)+margin id p t z=0 := by
  have complete : 3*((4*d+linear id p t z)*(4*d+linear id p t z))+margin id p t z =
      4*fiveLongFifthOppositeQuadratic id p d t z := by
    simp only [linear,margin,fiveLongFifthOppositeQuadratic,id_eq]
    grind only
  dsimp only
  rw [complete,root,Int.mul_zero]

private def ray (base : Int) (i : Nat) : IntegerSignPolynomial :=
  if base < 0 then const base-var i else const base+var i

private def offset (base x : Int) : Int := if base < 0 then base-x else x-base

private def onRay (base x : Int) : Prop := if base < 0 then x ≤ base else base ≤ x

private theorem offset_nonneg (base x : Int) (h : onRay base x) : 0 ≤ offset base x := by
  by_cases neg : base < 0 <;> simp only [onRay,offset,neg,ite_true,ite_false] at h ⊢ <;> omega

private theorem ray_eval (u : Nat → Int) (base x : Int) (i : Nat) (eq : u i=offset base x) :
    (ray base i).eval u=x := by
  by_cases neg : base < 0 <;> simp [ray,offset,neg,eq] <;> omega

private def regions : List (Int × Int × Bool) :=
  [(4,3,true),(4,-5,true),(-2,7,true),(-2,-2,true),
    (5,-4,false),(5,-3,false),(7,-2,false),(-2,-1,false),(-5,4,false),(-3,5,false),(-3,6,false)]

private def marginRegion (p t z : Int) (varyT : Bool) : IntegerSignPolynomial :=
  margin const (ray p 0) (if varyT then ray t 1 else const t) (const z)

set_option maxHeartbeats 600000 in
private theorem regions_checked (z : Int) (diff : z=0 ∨ z=1) :
    regions.all (fun (p,t,varyT) => (marginRegion p t z varyT).positive) = true := by
  rcases diff with rfl | rfl <;> decide +kernel

private theorem no_region_root (p₀ t₀ p d t z : Int) (varyT : Bool)
    (region : (p₀,t₀,varyT) ∈ regions) (hP : onRay p₀ p)
    (hT : if varyT then onRay t₀ t else t=t₀) (diff : z=0 ∨ z=1)
    (root : fiveLongFifthOppositeQuadratic id p d t z=0) : False := by
  let u := fun i : Nat => if i=0 then offset p₀ p else if varyT then offset t₀ t else 0
  have nonneg (i : Nat) : 0 ≤ u i := by
    by_cases zero : i=0
    · simpa [u,zero] using offset_nonneg p₀ p hP
    · cases varyT
      · simp [u,zero]
      · simpa [u,zero] using offset_nonneg t₀ t hT
  have pValue := ray_eval u p₀ p 0 rfl
  have tValue : (if varyT then ray t₀ 1 else const t₀).eval u=t := by
    cases varyT
    · simpa only [Bool.false_eq_true,ite_false,eval_const] using hT.symm
    · exact ray_eval u t₀ t 1 rfl
  have value : (marginRegion p₀ t₀ z varyT).eval u = margin id p t z := by
    simp only [marginRegion,margin,linear,eval_add,eval_sub,eval_const,eval_mul,pValue,tValue,id_eq]
  have checked := List.all_eq_true.mp (regions_checked z diff) _ region
  have pos := value ▸ eval_pos_of_positive u nonneg _ checked
  have square := root_square p d t z root
  let n := 4*d+linear id p t z
  change 3*(n*n)+margin id p t z=0 at square
  have nonnegative : 0 ≤ n*n := by simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using Int.sq_nonneg n
  omega

private def finitePairs : List (Int × Int) :=
  [(4,-4),(4,-3),(4,-2),(5,-2),(6,-2),(-2,4),(-3,4),(-4,4),(-2,5),(-2,6)]

private def smallTable (z : Int) : Bool := finitePairs.all fun (p,t) =>
  (-70 ≤ linear id p t z && linear id p t z ≤ 70) && (-270 ≤ margin id p t z) &&
    (List.range 41).all fun i =>
      let d := (i : Int)-20
      let b := -d-(p-1)*t
      fiveLongFifthOppositeQuadratic id p d t z != 0 || (-3 < d && d < 3) || (-3 < b && b < 3)

private theorem smallTable_checked (z : Int) (diff : z=0 ∨ z=1) : smallTable z = true := by
  rcases diff with rfl | rfl <;> decide +kernel

private theorem no_finite_root (p d t z : Int) (pair : (p,t) ∈ finitePairs) (diff : z=0 ∨ z=1)
    (dLong : d ≤ -3 ∨ 3 ≤ d) (bLong : -d-(p-1)*t ≤ -3 ∨ 3 ≤ -d-(p-1)*t)
    (root : fiveLongFifthOppositeQuadratic id p d t z=0) : False := by
  have checked := List.all_eq_true.mp (smallTable_checked z diff) _ pair
  have checked := Bool.and_eq_true_iff.mp checked
  obtain ⟨lcheck,mcheck⟩ := Bool.and_eq_true_iff.mp checked.1
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp lcheck
  have llo : -70 ≤ linear id p t z := of_decide_eq_true lo
  have lhi : linear id p t z ≤ 70 := of_decide_eq_true hi
  have mlo : -270 ≤ margin id p t z := of_decide_eq_true mcheck
  let n := 4*d+linear id p t z
  have square : 3*(n*n)+margin id p t z=0 := root_square p d t z root
  have upper : n < 10 := by
    apply Classical.byContradiction
    intro opposite
    have bound := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 10) (by omega : 10 ≤ n)
    omega
  have lower : -10 < n := by
    apply Classical.byContradiction
    intro opposite
    have bound := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 10) (by omega : 10 ≤ -n)
    rw [Int.neg_mul_neg] at bound
    omega
  let j := (d+20).toNat
  have dbound : -20 ≤ d ∧ d ≤ 20 := by dsimp only [n] at upper lower; omega
  have jbound : j < 41 := by dsimp only [j]; omega
  have jValue : (j : Int)-20=d := by dsimp only [j]; omega
  have examined := List.all_eq_true.mp checked.2 _ (List.mem_range.mpr jbound)
  change (fiveLongFifthOppositeQuadratic id p ((j : Int)-20) t z != 0 ||
    (-3 < (j : Int)-20 && (j : Int)-20 < 3) ||
    (-3 < -((j : Int)-20)-(p-1)*t && -((j : Int)-20)-(p-1)*t < 3)) = true at examined
  rw [jValue] at examined
  simp only [root,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at examined
  omega

private theorem two_excluded (p d z : Int) (pLong : p ≤ -2 ∨ 4 ≤ p) (diff : z=0 ∨ z=1)
    (bSign : (-d-(p-1)*2)*d < 0) (root : fiveLongFifthOppositeQuadratic id p d 2 z=0) : False := by
  let n := 4*d+linear id p 2 z
  let m := 2*p-3-2*z
  have square : 3*(n*n)+margin id p 2 z=0 := root_square p d 2 z root
  have factor : 3*((n-m)*(n+m)) = 3*(n*n)+margin id p 2 z := by
    rcases diff with rfl | rfl <;> simp only [margin,linear,m,id_eq] <;> grind only
  have zero := (Int.mul_eq_zero.mp (factor.trans square)).resolve_left (by decide)
  have nValue : n=6*p-11-2*z+4*d := by simp only [n,linear,id_eq]; omega
  have dValue : d=2-p := by
    rcases Int.mul_eq_zero.mp zero with eq | eq
    · dsimp only [m] at eq
      omega
    · dsimp only [m] at eq
      omega
  have bValue : -d-(p-1)*2 = -p := by omega
  rw [bValue,dValue] at bSign
  rcases pLong with low | high
  · have nonneg := Int.mul_nonneg (by omega : 0 ≤ -p) (by omega : 0 ≤ 2-p)
    omega
  · have nonneg := Int.mul_nonneg_of_nonpos_of_nonpos (by omega : -p ≤ 0) (by omega : 2-p ≤ 0)
    omega

/-- Opposite single squares restrict the sum of the fourth and sixth
exponents to three exceptional values. -/
theorem fiveLongFifthOpposite_sum_cases (p d t z : Int)
    (pLong : p ≤ -2 ∨ 4 ≤ p) (dLong : d ≤ -3 ∨ 3 ≤ d)
    (bLong : -d-(p-1)*t ≤ -3 ∨ 3 ≤ -d-(p-1)*t) (bSign : (-d-(p-1)*t)*d < 0)
    (diff : z=0 ∨ z=1) (unbalanced : t ≠ 0)
    (core : fiveLongFifthCore id true p d t (-1) z=0) : t= -1 ∨ t=1 ∨ t=3 := by
  by_cases one : t=1
  · exact .inr (.inl one)
  have pNe : p-1 ≠ 0 := by omega
  rw [fiveLongFifthCore_first_negative] at core
  have root := (Int.mul_eq_zero.mp core).resolve_left (Int.mul_ne_zero pNe (by omega : t-1 ≠ 0))
  by_cases two : t=2
  · subst t
    exact (two_excluded p d z pLong diff bSign root).elim
  by_cases inThree : t= -1 ∨ t=3
  · exact inThree.elim Or.inl (fun eq => .inr (.inr eq))
  exfalso
  have out (p₀ t₀ : Int) (varyT : Bool) (member : (p₀,t₀,varyT) ∈ regions)
      (hP : onRay p₀ p) (hT : if varyT then onRay t₀ t else t=t₀) : False :=
    no_region_root p₀ t₀ p d t z varyT member hP hT diff root
  rcases pLong with negP | posP
  · by_cases lo : t ≤ -2
    · exact out (-2) (-2) true (by decide) (by simpa [onRay] using negP) (by simpa [onRay] using lo)
    by_cases hi : 7 ≤ t
    · exact out (-2) 7 true (by decide) (by simpa [onRay] using negP) (by simpa [onRay] using hi)
    have remain : t=4 ∨ t=5 ∨ t=6 := by omega
    rcases remain with rfl | rfl | rfl
    · by_cases edge : p ≤ -5
      · exact out (-5) 4 false (by decide) (by simpa [onRay] using edge) rfl
      have near : p= -2 ∨ p= -3 ∨ p= -4 := by omega
      exact no_finite_root p d 4 z (by rcases near with rfl | rfl | rfl <;> decide) diff dLong bLong root
    · by_cases edge : p ≤ -3
      · exact out (-3) 5 false (by decide) (by simpa [onRay] using edge) rfl
      exact no_finite_root p d 5 z (by rw [show p= -2 by omega]; decide) diff dLong bLong root
    · by_cases edge : p ≤ -3
      · exact out (-3) 6 false (by decide) (by simpa [onRay] using edge) rfl
      exact no_finite_root p d 6 z (by rw [show p= -2 by omega]; decide) diff dLong bLong root
  · by_cases lo : t ≤ -5
    · exact out 4 (-5) true (by decide) (by simpa [onRay] using posP) (by simpa [onRay] using lo)
    by_cases hi : 3 ≤ t
    · exact out 4 3 true (by decide) (by simpa [onRay] using posP) (by simpa [onRay] using hi)
    have remain : t= -4 ∨ t= -3 ∨ t= -2 := by omega
    rcases remain with rfl | rfl | rfl
    · by_cases edge : 5 ≤ p
      · exact out 5 (-4) false (by decide) (by simpa [onRay] using edge) rfl
      exact no_finite_root p d (-4) z (by rw [show p=4 by omega]; decide) diff dLong bLong root
    · by_cases edge : 5 ≤ p
      · exact out 5 (-3) false (by decide) (by simpa [onRay] using edge) rfl
      exact no_finite_root p d (-3) z (by rw [show p=4 by omega]; decide) diff dLong bLong root
    · by_cases edge : 7 ≤ p
      · exact out 7 (-2) false (by decide) (by simpa [onRay] using edge) rfl
      have near : p=4 ∨ p=5 ∨ p=6 := by omega
      exact no_finite_root p d (-2) z (by rcases near with rfl | rfl | rfl <;> decide) diff dLong bLong root

private theorem square_three (p d z : Int) (diff : z=0 ∨ z=1)
    (root : fiveLongFifthOppositeQuadratic id p d 3 z=0) :
    let n := 4*d+8*p-17-2*z
    n*n = (25+24*z)-(12+8*z)*p := by
  have square := root_square p d 3 z root
  have l : linear id p 3 z = 8*p-17-2*z := by simp only [linear,id_eq]; omega
  have m : margin id p 3 z = -3*((25+24*z)-(12+8*z)*p) := by
    rcases diff with rfl | rfl <;> simp only [margin,linear,id_eq] <;> grind only
  rw [l,m] at square
  change (4*d+8*p-17-2*z)*(4*d+8*p-17-2*z) = _
  change 3*((4*d+(8*p-17-2*z))*(4*d+(8*p-17-2*z)))+ -3*((25+24*z)-(12+8*z)*p)=0 at square
  rw [show 4*d+8*p-17-2*z = 4*d+(8*p-17-2*z) by omega]
  omega

private theorem three_excluded (p d z shift : Int) (pLong : p ≤ -2 ∨ 4 ≤ p)
    (dLong : d ≤ -3 ∨ 3 ≤ d) (bSign : (-d-(p-1)*3)*d < 0)
    (terminalLong : 7-4*p-d+shift ≤ -3 ∨ 3 ≤ 7-4*p-d+shift)
    (terminalSign : 0 < (-d-(p-1)*3)*(7-4*p-d+shift)) (shiftLower : -1 ≤ shift)
    (diff : z=0 ∨ z=1) (root : fiveLongFifthOppositeQuadratic id p d 3 z=0) : False := by
  have pLow : p ≤ -2 := by
    rcases pLong with low | high
    · exact low
    · exact False.elim (no_region_root 4 3 p d 3 z true (by decide)
        (by simpa [onRay] using high) (by simp [onRay]) diff root)
  let n := 4*d+8*p-17-2*z
  have square : n*n = (25+24*z)-(12+8*z)*p := square_three p d z diff root
  rcases dLong with low | high
  · have half : 10 ≤ -n := by dsimp only [n]; omega
    have bound := Int.mul_le_mul_of_nonneg_right half (by omega : 0 ≤ -n)
    rw [Int.neg_mul_neg] at bound
    rcases diff with rfl | rfl <;> dsimp only [n] at bound square <;> omega
  · have bNegative : -d-(p-1)*3 < 0 := by
      apply Classical.byContradiction
      intro nonneg
      have product := Int.mul_nonneg (by omega : 0 ≤ -d-(p-1)*3) (by omega : 0 ≤ d)
      omega
    have terminalNegative : 7-4*p-d+shift < 0 := by
      apply Classical.byContradiction
      intro nonneg
      have product := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt bNegative)
        (by omega : 0 ≤ 7-4*p-d+shift)
      omega
    have terminalSmall : 7-4*p-d+shift ≤ -3 := by rcases terminalLong with h | h <;> omega
    have half : 10 ≤ n := by dsimp only [n]; omega
    have bound := Int.mul_le_mul_of_nonneg_right half (by omega : 0 ≤ n)
    rcases diff with rfl | rfl <;> dsimp only [n] at bound square <;> omega

private theorem minus_one_fourth_negative (p d z : Int) (pLong : p ≤ -2 ∨ 4 ≤ p)
    (dLong : d ≤ -3 ∨ 3 ≤ d) (bLong : -d-(p-1)*(-1) ≤ -3 ∨ 3 ≤ -d-(p-1)*(-1))
    (bSign : (-d-(p-1)*(-1))*d < 0) (diff : z=0 ∨ z=1)
    (root : fiveLongFifthOppositeQuadratic id p d (-1) z=0) : d ≤ -3 := by
  have highP : 4 ≤ p := by
    rcases pLong with low | high
    · exact False.elim (no_region_root (-2) (-1) p d (-1) z false (by decide)
        (by simpa [onRay] using low) rfl diff root)
    · exact high
  rcases dLong with low | high
  · exact low
  exfalso
  have bNegative : -d-(p-1)*(-1) < 0 := by
    apply Classical.byContradiction
    intro nonneg
    have product := Int.mul_nonneg (by omega : 0 ≤ -d-(p-1)*(-1)) (by omega : 0 ≤ d)
    omega
  have bSmall : -d-(p-1)*(-1) ≤ -3 := by rcases bLong with h | h <;> omega
  let n := 4*d+7-2*z
  have square : n*n = (20-8*z)*p+9-8*z := by
    have square := root_square p d (-1) z root
    have l : 4*d+linear id p (-1) z = n := by simp only [linear,n,id_eq]; omega
    have m : margin id p (-1) z = -3*((20-8*z)*p+9-8*z) := by
      rcases diff with rfl | rfl <;> simp only [margin,linear,id_eq] <;> grind only
    change 3*((4*d+linear id p (-1) z)*(4*d+linear id p (-1) z))+margin id p (-1) z=0 at square
    rw [l,m] at square
    omega
  have half : 10 ≤ n := by dsimp only [n]; omega
  have bound := Int.mul_le_mul_of_nonneg_right half (by omega : 0 ≤ n)
  rcases diff with rfl | rfl <;> dsimp only [n] at bound square <;> omega

/-- The terminal sign rules out sum three. Sum minus one forces the fourth
exponent to be negative in the normalization of the first single square. -/
theorem fiveLongFifthOpposite_sum_small (p d t z shift : Int)
    (pLong : p ≤ -2 ∨ 4 ≤ p) (dLong : d ≤ -3 ∨ 3 ≤ d)
    (bLong : -d-(p-1)*t ≤ -3 ∨ 3 ≤ -d-(p-1)*t) (bSign : (-d-(p-1)*t)*d < 0)
    (gLong : let g := -d-(p-1)*t+t-(p-1)+shift; g ≤ -3 ∨ 3 ≤ g)
    (gSign : 0 < (-d-(p-1)*t)*(-d-(p-1)*t+t-(p-1)+shift)) (shiftLower : -1 ≤ shift)
    (diff : z=0 ∨ z=1) (unbalanced : t ≠ 0)
    (core : fiveLongFifthCore id true p d t (-1) z=0) : t=1 ∨ (t= -1 ∧ d ≤ -3) := by
  rcases fiveLongFifthOpposite_sum_cases p d t z pLong dLong bLong bSign diff unbalanced core with
    rfl | rfl | rfl
  · rw [fiveLongFifthCore_first_negative] at core
    have root := (Int.mul_eq_zero.mp core).resolve_left (Int.mul_ne_zero (by omega) (by decide))
    exact .inr ⟨rfl,minus_one_fourth_negative p d z pLong dLong bLong bSign diff root⟩
  · exact .inl rfl
  · rw [fiveLongFifthCore_first_negative] at core
    have root := (Int.mul_eq_zero.mp core).resolve_left (Int.mul_ne_zero (by omega) (by decide))
    have eq : -d-(p-1)*3+3-(p-1)+shift = 7-4*p-d+shift := by omega
    change -d-(p-1)*3+3-(p-1)+shift ≤ -3 ∨ 3 ≤ -d-(p-1)*3+3-(p-1)+shift at gLong
    rw [eq] at gLong gSign
    exact (three_excluded p d z shift pLong dLong bSign gLong gSign shiftLower diff root).elim

end Jones.TL₄.FoldKernelTransfer
