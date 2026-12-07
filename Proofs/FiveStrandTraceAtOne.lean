import Proofs.FiveStrandBurau
import Proofs.ClosurePermutation
import Proofs.JonesValueAtOne

/-!
# Five-strand trace values at parameter one

At one, the reduced Burau action is the strand-permutation action on
the subspace spanned by adjacent coordinate differences.
-/

namespace Jones.TL₅

open SparseLaurent Lean.Grind

private def sum5 (f : Fin 5 → Rat) : Rat := f 0+f 1+f 2+f 3+f 4

private theorem sum5_eq (f : Fin 5 → Rat) : ((List.finRange 5).map f).sum = sum5 f := by
  rw [show List.finRange 5 = [0,1,2,3,4] by decide +kernel]
  simp [sum5, Rat.add_assoc, Rat.add_zero]

private theorem fin_five (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega

private def delta (i j : Fin 5) : Rat := if i = j then 1 else 0
private abbrev perm (w : BraidWord 4) := ClosurePermutation.strandPermutation w

private def incidence (u : Column4 Rat) (j : Fin 5) : Rat :=
  if j = 0 then u 0 else if j = 1 then u 1-u 0 else if j = 2 then u 2-u 1
  else if j = 3 then u 3-u 2 else -u 3

private def prefixSum (v : Fin 5 → Rat) (i : Fin 4) : Rat :=
  if i = 0 then v 0 else if i = 1 then v 0+v 1
  else if i = 2 then v 0+v 1+v 2 else v 0+v 1+v 2+v 3

private theorem prefix_incidence (u : Column4 Rat) (i : Fin 4) :
    prefixSum (incidence u) i = u i := by
  rcases fin_four i with rfl | rfl | rfl | rfl <;> simp [prefixSum, incidence] <;> grind

private theorem incidence_generator (c : Crossing 4) (u : Column4 Rat) (j : Fin 5) :
    incidence (burauGenerator4 1 1 c u) j = incidence u (perm [c] j) := by
  obtain ⟨index,sign⟩ := c
  rcases fin_four index with rfl | rfl | rfl | rfl <;>
    rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;> cases sign <;>
    simp [burauGenerator4, incidence, ClosurePermutation.strandPermutation,
      ClosurePermutation.follow, ClosurePermutation.swap] <;> grind

private theorem incidence_word (w : BraidWord 4) (u : Column4 Rat) (j : Fin 5) :
    incidence (burauWord4 1 1 w u) j = incidence u (perm w j) := by
  induction w generalizing j with
  | nil => rfl
  | cons c w ih =>
    rw [burauWord4, incidence_generator, ih]
    rfl

private theorem incidence_supported (i : Fin 4) (j : Fin 5) :
    incidence (supported i 1) j = delta j i.castSucc - delta j i.succ := by
  rcases fin_four i with rfl | rfl | rfl | rfl <;>
    rcases fin_five j with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem burau_diagonal (w : BraidWord 4) (i : Fin 4) :
    burauWord4 1 1 w (supported i 1) i =
      prefixSum (fun j => delta (perm w j) i.castSucc - delta (perm w j) i.succ) i := by
  rw [← prefix_incidence (burauWord4 1 1 w (supported i 1)) i]
  congr 1
  funext j
  rw [incidence_word, incidence_supported]

private theorem diagonal_telescope (p : Fin 5 → Fin 5) :
    sum4 (fun i => prefixSum (fun j => delta (p j) i.castSucc - delta (p j) i.succ) i) =
      sum5 (fun j => delta (p j) j) - sum5 (fun j => delta (p j) 4) := by
  simp only [sum4, sum5, prefixSum,
    show (0 : Fin 4).castSucc = (0 : Fin 5) by decide,
    show (1 : Fin 4).castSucc = (1 : Fin 5) by decide,
    show (2 : Fin 4).castSucc = (2 : Fin 5) by decide,
    show (3 : Fin 4).castSucc = (3 : Fin 5) by decide,
    show (0 : Fin 4).succ = (1 : Fin 5) by decide,
    show (1 : Fin 4).succ = (2 : Fin 5) by decide,
    show (2 : Fin 4).succ = (3 : Fin 5) by decide,
    show (3 : Fin 4).succ = (4 : Fin 5) by decide]
  simp only [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, ite_false]
  grind only

private theorem sum5_delta (i : Fin 5) : sum5 (fun j => delta j i) = 1 := by
  rcases fin_five i with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem sum5_perm_delta (w : BraidWord 4) : sum5 (fun j => delta (perm w j) 4) = 1 := by
  obtain ⟨pre, hpre⟩ := (ClosurePermutation.strandPermutation_bijective w).2 4
  have entry (j : Fin 5) : delta (perm w j) 4 = delta j pre := by
    rw [← hpre]
    unfold delta
    simp only [show perm w j = perm w pre ↔ j = pre from
      ⟨fun h => (ClosurePermutation.strandPermutation_bijective w).1 h, congrArg _⟩]
  simp only [sum5, entry]
  exact sum5_delta pre

/-- At parameter one, the reduced Burau trace is the number of fixed
strands of the permutation minus one. -/
theorem standardBurauTrace4_atOne (w : BraidWord 4) :
    standardBurauTrace4 (1 : Rat) 1 w =
      ((List.finRange 5).map fun i =>
        if ClosurePermutation.strandPermutation w i = i then (1 : Rat) else 0).sum - 1 := by
  change sum4 (fun i => burauWord4 1 1 w (supported i 1) i) =
    ((List.finRange 5).map fun i => delta (perm w i) i).sum - 1
  simp only [burau_diagonal]
  rw [diagonal_telescope, sum5_perm_delta, sum5_eq]

private theorem knot_has_no_fixed_strand (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) (i : Fin 5) :
    perm w i ≠ i := by
  intro fixed
  let j : Fin 5 := if i = 0 then 1 else 0
  have different : i ≠ j := by
    dsimp only [j]
    by_cases h : i = 0 <;> simp [h]
  let indices := w.map Crossing.index
  have hfix : ClosurePermutation.follow indices i.val = i.val := congrArg Fin.val fixed
  have step (k : Nat) : ClosurePermutation.follow indices k = i.val ↔ k = i.val := by
    constructor
    · intro eq
      have lift := congrArg (ClosurePermutation.follow indices.reverse) (eq.trans hfix.symm)
      simpa only [ClosurePermutation.follow_reverse] using lift
    · rintro rfl
      exact hfix
  have cycle := (ClosurePermutation.isKnot_iff_singleCycle ⟨4,w⟩).mp knot i j
  have same := ClosurePermutation.SameCycle.invariant (p := fun a => a = i.val) cycle step
  exact different (Fin.ext (same.mp rfl).symm)

/-- The reduced Burau trace of a five-strand knot is minus one at
parameter one. -/
theorem standardBurauTrace4_atOne_of_knot (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    standardBurauTrace4 (1 : Rat) 1 w = -1 := by
  rw [standardBurauTrace4_atOne]
  simp only [knot_has_no_fixed_strand w knot, ite_false]
  decide +kernel

private theorem rat_one_zpow (k : Int) : (1 : Rat)^k = 1 := by
  cases k with
  | ofNat n =>
    change (1 : Rat)^((n : Nat) : Int) = 1
    rw [Rat.zpow_natCast]
    exact Semiring.one_pow _
  | negSucc n =>
    rw [show (Int.negSucc n) = -((n+1 : Nat) : Int) by omega, Rat.zpow_neg,
      Rat.zpow_natCast, Semiring.one_pow]
    decide +kernel

theorem evaluate_one_eq_valueAtOne (p : Polynomial) : evaluate 1 p = (valueAtOne p : Rat) := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e,c⟩ := term
    change (c : Rat)*1^e+evaluate 1 p = (c*1+valueAtOne p : Int)
    rw [rat_one_zpow, Rat.mul_one, Int.mul_one, ih, Rat.intCast_add]

private theorem parity_one_of_knot (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    parity w = 1 := by
  have nmod := ClosurePermutation.word_length_parity_of_isKnot ⟨4,w⟩ knot
  have length := Khovanov.length_eq_writhe_add w
  change w.length % 2 = 4 % 2 at nmod
  change (w.length : Int) = writhe w+2*Khovanov.negativeCrossings w at length
  have even : writhe w % 2 = 0 := by omega
  simp [parity, even]

/-- At bracket parameter one, the five-dimensional Temperley–Lieb block
of a five-strand knot has trace zero. -/
theorem fiveBlockTrace_atOne_of_knot (w : BraidWord 4) (knot : IsKnot ⟨4,w⟩) :
    fiveBlockTrace 1 w = 0 := by
  have trace := evaluate_jones_burau 1 (by decide) w
  rw [evaluate_one_eq_valueAtOne, jones_value_at_one_of_knot _ knot, rat_one_zpow, rat_one_zpow, rat_one_zpow,
    parity_one_of_knot w knot, standardBurauTrace4_atOne_of_knot w knot] at trace
  have loop : loopValue 1 = -2 := by decide +kernel
  simp only [loop, show U₅ (-2 : Rat) = -6 by decide +kernel,
    show U₃ (-2 : Rat) = -4 by decide +kernel, U₁, Rat.intCast_one, Rat.mul_one, Rat.one_mul] at trace
  grind only

end Jones.TL₅
