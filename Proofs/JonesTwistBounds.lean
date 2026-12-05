import Proofs.JonesCrossingSkein

/-!
# Unit Jones polynomials in a braid twist family

Fix a word context and one generator. Among twists of a fixed
parity, two unit Jones polynomials can occur only two crossings
apart. In particular there are at most two such twists.
-/

namespace Jones

open CoefficientSupport

/-- Insert positive twists on one pair of adjacent strands. -/
def twistWord (front back : BraidWord n) (i : Fin n) (k : Nat) : BraidWord n :=
  front ++ List.replicate k ⟨i,.positive⟩ ++ back

private theorem twist_recurrence (front back : BraidWord n) (i : Fin n) (k : Nat) (e : Int) :
    jonesCoefficient ⟨n,twistWord front back i (k+2)⟩ e =
      jonesCoefficient ⟨n,twistWord front back i k⟩ (e+8) +
        jonesCoefficient ⟨n,twistWord front back i (k+1)⟩ (e+6) -
        jonesCoefficient ⟨n,twistWord front back i (k+1)⟩ (e+2) := by
  let tail := List.replicate k (⟨i,.positive⟩ : Crossing n) ++ back
  have cancel : jonesCoefficient ⟨n,front ++ ⟨i,.negative⟩ :: ⟨i,.positive⟩ :: tail⟩ =
      jonesCoefficient ⟨n,front ++ tail⟩ := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,Sign.flip] using
      jonesCoefficient_artin (BraidStep.context front tail (BraidStep.cancel i .negative))
  have h := jonesCoefficient_skein front (⟨i,.positive⟩ :: tail) i (e+4)
  rw [cancel,show e+4-4 = e by omega,show e+4+4 = e+8 by omega,
    show e+4+2 = e+6 by omega,show e+4-2 = e+2 by omega] at h
  simp only [twistWord,tail,List.replicate_succ,List.cons_append,List.append_assoc] at h ⊢
  omega

private abbrev Sequence := Nat → Int → Int

private def HasTwistRecurrence (F : Sequence) : Prop :=
  ∀ k e, F (k+2) e = F k (e+8) + F (k+1) (e+6) - F (k+1) (e+2)

private theorem firstDifference_shift {F : Sequence} (rec : HasTwistRecurrence F) (k : Nat) (e : Int) :
    F (k+1) e + F k (e+2) = F 1 (e+6*(k : Int)) + F 0 (e+6*(k : Int)+2) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    change F (k+2) e + F (k+1) (e+2) =
      F 1 (e+6*((k : Int)+1)) + F 0 (e+6*((k : Int)+1)+2)
    rw [rec k e,Int.sub_add_cancel,Int.add_comm (F k (e+8))]
    simpa only [show e+6+2 = e+8 by omega,
      show e+6+6*(k : Int) = e+6*((k : Int)+1) by omega] using ih (e+6)

private def evenDifference (F : Sequence) (e : Int) : Int := F 2 e - F 0 (e+4)

private theorem evenDifference_shift {F : Sequence} (rec : HasTwistRecurrence F) (k : Nat) (e : Int) :
    F (2*(k+1)) e - F (2*k) (e+4) = evenDifference F (e+12*(k : Int)) := by
  have next := firstDifference_shift rec (2*k+1) e
  have prev := firstDifference_shift rec (2*k) (e+2)
  simp only [Int.natCast_add,Int.natCast_mul,
    show ((2 : Nat) : Int) = 2 from rfl,show ((1 : Nat) : Int) = 1 from rfl] at next prev
  rw [show 2*k+1+1 = 2*(k+1) by omega,
    show e+6*(2*(k : Int)+1) = e+12*(k : Int)+6 by omega,
    show e+12*(k : Int)+6+2 = e+12*(k : Int)+8 by omega] at next
  rw [show e+2+2 = e+4 by omega,show e+2+6*(2*(k : Int)) = e+12*(k : Int)+2 by omega,
    show e+12*(k : Int)+2+2 = e+12*(k : Int)+4 by omega] at prev
  have base := rec 0 (e+12*(k : Int))
  change F 2 (e+12*(k : Int)) = _ at base
  simp only [Nat.zero_add] at base
  unfold evenDifference
  omega

private theorem even_telescope {F : Sequence} (rec : HasTwistRecurrence F) (r : Nat) (e : Int) :
    F (2*(r+1)) e - F (2*(r+1)) (e+8) -
      F 0 (e+4*((r : Int)+1)) + F 0 (e+4*((r : Int)+1)+8) =
        evenDifference F (e+4*(r : Int)) - evenDifference F (e+12*(r : Int)+8) := by
  induction r generalizing e with
  | zero =>
    simp only [Nat.zero_add,Nat.mul_one,Int.natCast_zero,Int.zero_add,Int.mul_zero,Int.add_zero,
      Int.mul_one,evenDifference]
    rw [show e+4+8 = e+8+4 by omega]
    omega
  | succ r ih =>
    have atE := evenDifference_shift rec (r+1) e
    have atE8 := evenDifference_shift rec (r+1) (e+8)
    have earlier := ih (e+4)
    simp only [Int.natCast_succ] at atE atE8 ⊢
    rw [show e+8+4 = e+4+8 by omega,
      show e+8+12*((r : Int)+1) = e+12*((r : Int)+1)+8 by omega] at atE8
    rw [show e+4+4*((r : Int)+1) = e+4*((r : Int)+1+1) by omega,
      show e+4+4*(r : Int) = e+4*((r : Int)+1) by omega,
      show e+4+12*(r : Int)+8 = e+12*((r : Int)+1) by omega] at earlier
    omega

private theorem step_lt_eight {f : Int → Int} (d lo hi : Int) (positive : 0 < d)
    (finite : ∀ e, e < lo ∨ hi < e → f e = 0)
    (eq : ∀ e, f e + f (e+d) = oneCoefficient e - oneCoefficient (e+8)) : d < 8 := by
  have above := zero_above_of_step d hi 0 positive (fun e h => finite e (.inr h)) (by
    intro e high next
    have h := eq e
    simp [oneCoefficient,show e ≠ 0 by omega,show e+8 ≠ 0 by omega,next] at h
    exact h)
  have reflected := zero_above_of_step (f := fun e => f (-e)) d (-lo) (8-d) positive
    (fun e h => finite (-e) (.inl (by omega))) (by
      intro e high next
      have h := eq (-e-d)
      rw [show -e-d = -(e+d) by omega,show -(e+d)+d = -e by omega,next] at h
      simpa [oneCoefficient,show -(e+d) ≠ 0 by omega,show -(e+d)+8 ≠ 0 by omega] using h)
  have below (e : Int) (h : e < d-8) : f e = 0 := by
    simpa using reflected (-e) (by omega)
  have atZero : f 0 = 1 := by simpa [oneCoefficient,above d positive] using eq 0
  apply Classical.byContradiction
  intro notSmall
  have equal : d = 8 := by
    by_cases exactEight : d = 8
    · exact exactEight
    · have := below 0 (by omega)
      omega
  subst d
  have atLow := eq (-8)
  have low := below (-8) (by decide)
  change f (-8) + f 0 = oneCoefficient (-8) - oneCoefficient 0 at atLow
  simp [oneCoefficient,low,atZero] at atLow

private theorem unit_even_twist_distance (front back : BraidWord n) (i : Fin n) (r : Nat)
    (base : jonesCoefficient ⟨n,twistWord front back i 0⟩ = oneCoefficient)
    (other : jonesCoefficient ⟨n,twistWord front back i (2*(r+1))⟩ = oneCoefficient) : r = 0 := by
  let b (k : Nat) : Braid := ⟨n,twistWord front back i k⟩
  let F : Sequence := fun k => jonesCoefficient (b k)
  let f (e : Int) := evenDifference F (e+4*(r : Int))
  let d : Int := 4*((r : Int)+1)
  let lo := min (exponentInterval (b 2)).1 ((exponentInterval (b 0)).1-4) - 4*(r : Int)
  let hi := max (exponentInterval (b 2)).2 ((exponentInterval (b 0)).2-4) - 4*(r : Int)
  have positive : 0 < d := by dsimp [d]; omega
  have finite (e : Int) (outside : e < lo ∨ hi < e) : f e = 0 := by
    have left := Int.min_le_left (exponentInterval (b 2)).1 ((exponentInterval (b 0)).1-4)
    have right := Int.min_le_right (exponentInterval (b 2)).1 ((exponentInterval (b 0)).1-4)
    have left' := Int.le_max_left (exponentInterval (b 2)).2 ((exponentInterval (b 0)).2-4)
    have right' := Int.le_max_right (exponentInterval (b 2)).2 ((exponentInterval (b 0)).2-4)
    dsimp only [lo,hi] at outside
    dsimp only [f,evenDifference,F]
    rw [jonesCoefficient_outside (b 2) _ (by omega),jonesCoefficient_outside (b 0) _ (by omega)]
    rfl
  let g (e : Int) := oneCoefficient e - oneCoefficient (e+8)
  let sum (e : Int) := f e + f (e+d)
  have period (e : Int) : sum e - g e = sum (e+d) - g (e+d) := by
    have h := even_telescope (F := F) (twist_recurrence front back i) r e
    have zero : F 0 = oneCoefficient := base
    have unit : F (2*(r+1)) = oneCoefficient := other
    rw [zero,unit] at h
    dsimp only [sum,g,f,d]
    rw [show e+4*((r : Int)+1)+4*((r : Int)+1)+4*(r : Int) = e+12*(r : Int)+8 by omega]
    omega
  have same := eq_of_periodic_difference d (max hi 0) positive (f := sum) (g := g)
    (by
      intro e high
      have h₁ := Int.le_max_left hi 0
      have h₂ := Int.le_max_right hi 0
      simp [sum,g,finite e (.inr (by omega)),finite (e+d) (.inr (by omega)),
        oneCoefficient,show e ≠ 0 by omega,show e+8 ≠ 0 by omega]) period
  have small := step_lt_eight d lo hi positive finite (congrFun same)
  dsimp [d] at small
  omega

/-- If two twists of the same parity have unit Jones coefficients, their
positive crossing counts differ by exactly two. -/
theorem unitJones_twist_distance (front back : BraidWord n) (i : Fin n) {a b : Nat}
    (increasing : a < b) (parity : a % 2 = b % 2)
    (first : jonesCoefficient ⟨n,twistWord front back i a⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨n,twistWord front back i b⟩ = oneCoefficient) : b = a+2 := by
  let r := (b-a)/2 - 1
  have length : b = a+2*(r+1) := by dsimp [r]; omega
  let before := front ++ List.replicate a (⟨i,.positive⟩ : Crossing n)
  have split (k : Nat) : twistWord before back i k = twistWord front back i (a+k) := by
    simp [twistWord,before,List.append_assoc]
  have zero := unit_even_twist_distance before back i r
    (by simpa only [split,Nat.add_zero] using first) (by simpa only [split,← length] using second)
  omega

/-- At most two twists of a fixed parity can have unit Jones coefficients. -/
theorem no_three_unitJones_twists (front back : BraidWord n) (i : Fin n) {a b c : Nat}
    (ab : a < b) (bc : b < c) (sameAB : a % 2 = b % 2) (sameBC : b % 2 = c % 2)
    (first : jonesCoefficient ⟨n,twistWord front back i a⟩ = oneCoefficient)
    (second : jonesCoefficient ⟨n,twistWord front back i b⟩ = oneCoefficient)
    (third : jonesCoefficient ⟨n,twistWord front back i c⟩ = oneCoefficient) : False := by
  have near := unitJones_twist_distance front back i ab sameAB first second
  have far := unitJones_twist_distance front back i (Nat.lt_trans ab bc) (sameAB.trans sameBC) first third
  omega

end Jones
