import Init.Grind

/-! Integral parameter curves for the sum-two first-fourth case. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- The parameter origin is the largest third exponent at most minus
three in its residue class. -/
def FirstFourthSumTwoOrigin (z r : Int) : Prop :=
  (z=0 ∧ (r= -5 ∨ r= -4)) ∨ (z=1 ∧ (r= -3 ∨ r= -5))

/-- The normalized third exponent on an integral curve. -/
def firstFourthSumTwoThird [Sub K] [Mul K] (k : Int → K) (z r : Int) (u : K) : K :=
  k r-k (5-2*z)*u

/-- The normalized sixth exponent after solving the second derivative
on the same residue class. -/
def firstFourthSumTwoSixth [Add K] [Sub K] [Mul K] (k : Int → K) (z r : Int) (u : K) : K :=
  k (1-(4*r*r+(6-4*z)*r)/(5-2*z))+k (8*r+6-4*z)*u-k (4*(5-2*z))*u*u

private theorem third_negative (b c f z : Int) (diff : z=0 ∨ z=1)
    (bValue : b= -(1+c+2*f)) (opposite : b*c < 0) (cLong : c ≤ -3 ∨ 3 ≤ c)
    (quadratic : 4*c*c+(6-4*z)*c+(5-2*z)*(f-1)=0) : c ≤ -3 := by
  rcases cLong with hn | hp
  · exact hn
  · exfalso
    have bScaled : (5-2*z)*b=8*c*c+(7-6*z)*c-3*(5-2*z) := by grind only
    have sq : 9 ≤ c*c := Int.mul_self_le_mul_self (by decide : (0 : Int) ≤ 3) hp
    have bPos : 0 < (5-2*z)*b := by
      rw [bScaled]
      rcases diff with rfl | rfl <;> simp [Int.mul_assoc] <;> omega
    have pos : 0 < b := Int.pos_of_mul_pos_right bPos (by omega)
    exact (Int.not_lt_of_ge (Int.le_of_lt (Int.mul_pos pos (by omega)))) opposite

private theorem third_residue (c f z : Int) (diff : z=0 ∨ z=1)
    (quadratic : 4*c*c+(6-4*z)*c+(5-2*z)*(f-1)=0) :
    let h := c%(5-2*z)
    h=0 ∨ h=1 := by
  let d := 5-2*z
  let h := c%d
  let q := c/d
  have dPos : 0 < d := by dsimp [d]; omega
  have low : 0 ≤ h := Int.emod_nonneg c (by omega)
  have high : h < d := Int.emod_lt_of_pos c dPos
  have split : c=h+q*d := (Int.emod_add_ediv_mul c d).symm
  have rest : 4*h*h+(6-4*z)*h=d*(1-f-q*(8*h+4*d*q+6-4*z)) := by
    change 4*c*c+(6-4*z)*c+d*(f-1)=0 at quadratic
    rw [split] at quadratic
    grind only
  rcases diff with rfl | rfl
  · have dVal : d=5 := rfl
    rw [dVal] at rest high
    have cases : h=0 ∨ h=1 ∨ h=2 ∨ h=3 ∨ h=4 := by omega
    rcases cases with hh | hh | hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr hh
    all_goals
      rw [hh] at rest
      omega
  · have dVal : d=3 := rfl
    rw [dVal] at rest high
    have cases : h=0 ∨ h=1 ∨ h=2 := by omega
    rcases cases with hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr hh
    · rw [hh] at rest
      omega

private theorem third_curve (c f z : Int) (diff : z=0 ∨ z=1) (cNeg : c ≤ -3)
    (quadratic : 4*c*c+(6-4*z)*c+(5-2*z)*(f-1)=0) :
    ∃ r u : Int, FirstFourthSumTwoOrigin z r ∧ 0 ≤ u ∧
      c=firstFourthSumTwoThird id z r u := by
  let d := 5-2*z
  let h := c%d
  let q := c/d
  have split : c=h+q*d := (Int.emod_add_ediv_mul c d).symm
  have residue := third_residue c f z diff quadratic
  change h=0 ∨ h=1 at residue
  rcases diff with rfl | rfl
  · have dVal : d=5 := rfl
    rw [dVal] at split
    rcases residue with h0 | h1
    · refine ⟨-5,-1-q,Or.inl ⟨rfl,Or.inl rfl⟩,?_,?_⟩
      · omega
      · simp [firstFourthSumTwoThird]; omega
    · refine ⟨-4,-1-q,Or.inl ⟨rfl,Or.inr rfl⟩,?_,?_⟩
      · omega
      · simp [firstFourthSumTwoThird]; omega
  · have dVal : d=3 := rfl
    rw [dVal] at split
    rcases residue with h0 | h1
    · refine ⟨-3,-1-q,Or.inr ⟨rfl,Or.inl rfl⟩,?_,?_⟩
      · omega
      · simp [firstFourthSumTwoThird]; omega
    · refine ⟨-5,-2-q,Or.inr ⟨rfl,Or.inr rfl⟩,?_,?_⟩
      · omega
      · simp [firstFourthSumTwoThird]; omega

private theorem sixth_curve (c f z r u : Int) (origin : FirstFourthSumTwoOrigin z r)
    (quadratic : 4*c*c+(6-4*z)*c+(5-2*z)*(f-1)=0)
    (third : c=firstFourthSumTwoThird id z r u) : f=firstFourthSumTwoSixth id z r u := by
  let d := 5-2*z
  have dPos : 0 < d := by rcases origin with ⟨h,_⟩ | ⟨h,_⟩ <;> simp [d,h]
  have divides : d*((4*r*r+(6-4*z)*r)/d)=4*r*r+(6-4*z)*r := by
    rcases origin with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ <;> decide
  have sixth : d*(f-firstFourthSumTwoSixth id z r u)=0 := by
    change 4*c*c+(6-4*z)*c+d*(f-1)=0 at quadratic
    simp only [firstFourthSumTwoThird,id_eq] at third
    rw [third] at quadratic
    change d*(f-(1-(4*r*r+(6-4*z)*r)/d+(8*r+6-4*z)*u-4*d*u*u))=0
    change 4*(r-d*u)*(r-d*u)+(6-4*z)*(r-d*u)+d*(f-1)=0 at quadratic
    grind only
  exact Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp sixth).resolve_left (by omega))

/-- The area and second derivative put every surviving sum-two word on
one of four integral curves with a nonnegative parameter. -/
theorem firstFourthSumTwo_exists_curve (b c f z : Int) (diff : z=0 ∨ z=1)
    (bValue : b= -(1+c+2*f)) (opposite : b*c < 0) (cLong : c ≤ -3 ∨ 3 ≤ c)
    (quadratic : 4*c*c+(6-4*z)*c+(5-2*z)*(f-1)=0) :
    ∃ r u : Int, FirstFourthSumTwoOrigin z r ∧ 0 ≤ u ∧
      c=firstFourthSumTwoThird id z r u ∧ f=firstFourthSumTwoSixth id z r u := by
  have cNeg := third_negative b c f z diff bValue opposite cLong quadratic
  obtain ⟨r,u,origin,nonneg,third⟩ := third_curve c f z diff cNeg quadratic
  exact ⟨r,u,origin,nonneg,third,sixth_curve c f z r u origin quadratic third⟩

end Jones.TL₄.FoldKernelTransfer
