import Proofs.SmoothingBlockBracket

/-!
# Exact Jones coefficients under the Artin moves

The local bracket comparisons use two, three, or four strands.
The checked identities hold in arbitrary braid words.
-/

namespace Jones

open SmoothingBlockReduction

private def cancelWord (s : Sign) : BraidWord 1 := [⟨0,s⟩,⟨0,s.flip⟩]

private theorem cancel_checked (s : Sign) : checkStates (cancelWord s) = true := by
  cases s <;> decide +kernel

private theorem cancel_monomials (s : Sign) :
    (positiveMonomials (monomials (cancelWord s))).Perm
      ((identityDiagram 1,0) :: negativeMonomials (monomials (cancelWord s))) := by
  cases s <;> decide +kernel

private def cancelPlacement (i : Fin n) : Placement 1 n where
  column c := i.val + c
  gap _ := i
  valid := by intro c hc; have := i.isLt; omega
  injective := by intro x _ y _ eq; omega

private theorem bracketCoefficient_cancel (i : Fin n) (s : Sign) (w : BraidWord n) (e : Int) :
    bracketCoefficient ([⟨i,s⟩,⟨i,s.flip⟩] ++ w) e = bracketCoefficient w e := by
  apply bracketCoefficient_of_identity (cancelPlacement i) (cancelWord s) ?_
    (cancel_checked s) (cancel_monomials s)
  intro j _
  simp [cancelPlacement]

private def commuteLeft : BraidWord 3 := [⟨0,.positive⟩,⟨2,.positive⟩]
private def commuteRight : BraidWord 3 := [⟨2,.positive⟩,⟨0,.positive⟩]

private theorem commute_left_checked : checkStates commuteLeft = true := by decide +kernel
private theorem commute_right_checked : checkStates commuteRight = true := by decide +kernel
private theorem commute_monomials :
    (positiveMonomials (monomials commuteLeft) ++ negativeMonomials (monomials commuteRight)).Perm
      (positiveMonomials (monomials commuteRight) ++ negativeMonomials (monomials commuteLeft)) := by
  decide +kernel

private def commutePlacement (i j : Fin n) (separated : i.val + 1 < j.val) : Placement 3 n where
  column c := if c < 2 then i.val + c else j.val + (c-2)
  gap f := if f.val = 0 then i else j
  valid := by
    intro c hc
    have := j.isLt
    split <;> omega
  injective := by
    intro x hx y hy eq
    split at eq <;> split at eq <;> omega

private theorem commute_respects (i j : Fin n) (h : i.val + 1 < j.val) (u : BraidWord 3)
    (indices : ∀ a ∈ u.map Crossing.index, a = 0 ∨ a = 2) :
    (commutePlacement i j h).respects u := by
  intro a ha
  rcases indices a ha with rfl | rfl <;> exact ⟨rfl,rfl⟩

private theorem bracketCoefficient_commute (i j : Fin n) (h : i.val + 1 < j.val)
    (w : BraidWord n) (e : Int) :
    bracketCoefficient ([⟨i,.positive⟩,⟨j,.positive⟩] ++ w) e =
      bracketCoefficient ([⟨j,.positive⟩,⟨i,.positive⟩] ++ w) e := by
  exact bracketCoefficient_of_monomials (commutePlacement i j h) commuteLeft commuteRight
    (commute_respects i j h _ (by simp [commuteLeft]))
    (commute_respects i j h _ (by simp [commuteRight,or_comm]))
    commute_left_checked commute_right_checked commute_monomials w e

private def braidLeft : BraidWord 2 := [⟨0,.positive⟩,⟨1,.positive⟩,⟨0,.positive⟩]
private def braidRight : BraidWord 2 := [⟨1,.positive⟩,⟨0,.positive⟩,⟨1,.positive⟩]

private theorem braid_left_checked : checkStates braidLeft = true := by decide +kernel
private theorem braid_right_checked : checkStates braidRight = true := by decide +kernel
private theorem braid_monomials :
    (positiveMonomials (monomials braidLeft) ++ negativeMonomials (monomials braidRight)).Perm
      (positiveMonomials (monomials braidRight) ++ negativeMonomials (monomials braidLeft)) := by
  decide +kernel

private def braidPlacement (i j : Fin n) (adjacent : i.val + 1 = j.val) : Placement 2 n where
  column c := i.val + c
  gap f := if f.val = 0 then i else j
  valid := by intro c hc; have := j.isLt; omega
  injective := by intro x _ y _ eq; omega

private theorem braid_respects (i j : Fin n) (h : i.val + 1 = j.val) (u : BraidWord 2) :
    (braidPlacement i j h).respects u := by
  intro a _
  have values : a.val = 0 ∨ a.val = 1 := by have := a.isLt; omega
  rcases values with zero | one
  · simp only [braidPlacement,zero,Nat.add_zero,ite_true,and_self]
  · simp only [braidPlacement,one,show (1 : Nat) ≠ 0 by decide,ite_false]
    omega

private theorem bracketCoefficient_braid (i j : Fin n) (h : i.val + 1 = j.val)
    (w : BraidWord n) (e : Int) :
    bracketCoefficient ([⟨i,.positive⟩,⟨j,.positive⟩,⟨i,.positive⟩] ++ w) e =
      bracketCoefficient ([⟨j,.positive⟩,⟨i,.positive⟩,⟨j,.positive⟩] ++ w) e :=
  bracketCoefficient_of_monomials (braidPlacement i j h) braidLeft braidRight
    (braid_respects i j h _) (braid_respects i j h _)
    braid_left_checked braid_right_checked braid_monomials w e

private theorem jones_eq_of_bracket_eq (u v : BraidWord n)
    (writhe : (u.map fun c => c.sign.exponent).sum = (v.map fun c => c.sign.exponent).sum)
    (bracket : ∀ e, bracketCoefficient u e = bracketCoefficient v e) :
    jonesCoefficient ⟨n,u⟩ = jonesCoefficient ⟨n,v⟩ := by
  let a := (u.map fun c => c.sign.exponent).sum
  let b := (v.map fun c => c.sign.exponent).sum
  funext e
  change ((if a % 2 = 0 then 1 else -1) * bracketCoefficient u (e + 3*a)) =
    ((if b % 2 = 0 then 1 else -1) * bracketCoefficient v (e + 3*b))
  have same : a = b := writhe
  rw [same,bracket]

private theorem jonesCoefficient_artin_append {u v : BraidWord n} (move : BraidStep u v)
    (tail : BraidWord n) : jonesCoefficient ⟨n,u ++ tail⟩ = jonesCoefficient ⟨n,v ++ tail⟩ := by
  induction move generalizing tail with
  | cancel i s =>
    exact jones_eq_of_bracket_eq _ _ (by cases s <;> simp [Sign.flip,Sign.exponent] <;> omega)
      (bracketCoefficient_cancel i s tail)
  | commute i j h =>
    exact jones_eq_of_bracket_eq _ _ rfl (bracketCoefficient_commute i j h tail)
  | braid i j h =>
    exact jones_eq_of_bracket_eq _ _ rfl (bracketCoefficient_braid i j h tail)
  | @context front back a b step ih =>
    simp only [List.append_assoc]
    rw [jonesCoefficient_cycle front (a ++ (back ++ tail)),
      jonesCoefficient_cycle front (b ++ (back ++ tail))]
    simpa only [List.append_assoc] using ih (back ++ tail ++ front)

/-- Every defining Artin move preserves the normalized Jones coefficients. -/
theorem jonesCoefficient_artin {u v : BraidWord n} (move : BraidStep u v) :
    jonesCoefficient ⟨n,u⟩ = jonesCoefficient ⟨n,v⟩ := by
  simpa only [List.append_nil] using jonesCoefficient_artin_append move []

end Jones
