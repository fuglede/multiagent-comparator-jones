import Proofs.BraidColoring
import Proofs.ClosurePermutation

/-!
# Permutation colors for braid closures

Conjugation supplies a quandle from any permutation group. A concrete
color certificate on a finite set needs only the forward and inverse
tables of its proposed strand colors.
-/

namespace Jones.BraidColoring

/-- A permutation with a specified inverse map. -/
structure Permutation (α : Type u) where
  apply : α → α
  inverse : α → α
  inverse_apply : ∀ x, inverse (apply x) = x
  apply_inverse : ∀ x, apply (inverse x) = x

namespace Permutation

theorem ext {p q : Permutation α} (forward : ∀ x, p.apply x = q.apply x) : p = q := by
  have inv (x : α) : p.inverse x = q.inverse x := by
    calc
      p.inverse x = q.inverse (q.apply (p.inverse x)) := (q.inverse_apply _).symm
      _ = q.inverse (p.apply (p.inverse x)) := congrArg q.inverse (forward _).symm
      _ = q.inverse x := congrArg q.inverse (p.apply_inverse _)
  have f := funext forward
  have g := funext inv
  cases p
  cases q
  congr

def reverse (p : Permutation α) : Permutation α :=
  ⟨p.inverse, p.apply, p.apply_inverse, p.inverse_apply⟩

def compose (p q : Permutation α) : Permutation α where
  apply x := p.apply (q.apply x)
  inverse x := q.inverse (p.inverse x)
  inverse_apply x := by simp only [p.inverse_apply, q.inverse_apply]
  apply_inverse x := by simp only [q.apply_inverse, p.apply_inverse]

private def conjugate (p q : Permutation α) : Permutation α :=
  q.reverse.compose (p.compose q)

/-- Right conjugation of permutations. -/
def quandle (α : Type u) : Quandle (Permutation α) where
  over := conjugate
  undo p q := conjugate p q.reverse
  undo_over p q := by
    apply ext
    intro x
    simp only [conjugate, reverse, compose, q.apply_inverse]
  over_undo p q := by
    apply ext
    intro x
    simp only [conjugate, reverse, compose, q.inverse_apply]
  diagonal p := by
    apply ext
    intro x
    simp only [conjugate, reverse, compose, p.inverse_apply]
  distribute p q r := by
    apply ext
    intro x
    simp only [conjugate, reverse, compose, r.apply_inverse]

instance {n : Nat} : DecidableEq (Permutation (Fin n)) := fun p q =>
  if h : ∀ i, p.apply i = q.apply i then isTrue (ext h)
  else isFalse fun eq => h fun i => congrArg (fun σ => σ.apply i) eq

end Permutation

namespace Example

private def involution (table : Vector (Fin 5) 5)
    (inv : ∀ i, table.get (table.get i) = i) : Permutation (Fin 5) :=
  ⟨table.get, table.get, inv, inv⟩

private def colorA : Permutation (Fin 5) := involution #v[0, 3, 4, 1, 2] (by decide)
private def colorB : Permutation (Fin 5) := involution #v[2, 4, 0, 3, 1] (by decide)
private def colorC : Permutation (Fin 5) := involution #v[3, 1, 4, 0, 2] (by decide)
private def colorD : Permutation (Fin 5) := involution #v[2, 3, 0, 1, 4] (by decide)
private def colorE : Permutation (Fin 5) := involution #v[3, 4, 2, 0, 1] (by decide)

private def pair : BraidWord 2 := [⟨0, .positive⟩, ⟨1, .positive⟩]

/-- The positive word `(σ₁σ₂)^5` on three strands. -/
def torusWord : BraidWord 2 := (List.replicate 5 pair).flatten

theorem torusWord_isKnot : IsKnot ⟨2, torusWord⟩ := by
  change componentCount (torusWord.map fun c => (c.index, .crossed)) = 1
  rw [ClosurePermutation.componentCount_eq_cycleCount]
  decide

private abbrev colors := Permutation.quandle (Fin 5)

private theorem round1 : propagate colors pair [colorA, colorB, colorC] = [colorB, colorC, colorD] :=
  by decide

private theorem round2 : propagate colors pair [colorB, colorC, colorD] = [colorC, colorD, colorE] :=
  by decide

private theorem round3 : propagate colors pair [colorC, colorD, colorE] = [colorD, colorE, colorA] :=
  by decide

private theorem round4 : propagate colors pair [colorD, colorE, colorA] = [colorE, colorA, colorB] :=
  by decide

private theorem round5 : propagate colors pair [colorE, colorA, colorB] = [colorA, colorB, colorC] :=
  by decide

private theorem torus_colors_fixed :
    propagate colors torusWord [colorA, colorB, colorC] = [colorA, colorB, colorC] := by
  change propagate colors (pair ++ (pair ++ (pair ++ (pair ++ pair)))) [colorA, colorB, colorC] =
    [colorA, colorB, colorC]
  rw [propagate_append, round1, propagate_append, round2, propagate_append, round3,
    propagate_append, round4, round5]

theorem torusWord_hasColoring : HasColoring colors ⟨2, torusWord⟩ := by
  apply checkColoring_sound colors ⟨2, torusWord⟩ [colorA, colorB, colorC]
  change decide (3 = 3 ∧ propagate colors torusWord [colorA, colorB, colorC] = [colorA, colorB, colorC] ∧
    [colorA, colorB, colorC] ≠ List.replicate 3 colorA) = true
  rw [torus_colors_fixed]
  decide

theorem torusWord_not_isUnknot : ¬ IsUnknot ⟨2, torusWord⟩ :=
  not_isUnknot_of_coloring _ torusWord_hasColoring

/-- Integer Fox colors. Residue colors use the same local affine rule. -/
def integerFox : Quandle Int where
  over x y := 2 * y - x
  undo x y := 2 * y - x
  undo_over x y := by omega
  over_undo x y := by omega
  diagonal x := by omega
  distribute x y z := by omega

/-- The Fox operation on residues can be computed using any integer lifts. -/
theorem integerFox_over_mod (m x y : Int) :
    integerFox.over (x % m) (y % m) % m = integerFox.over x y % m := by
  change (2 * (y % m) - x % m) % m = (2 * y - x) % m
  have product : (2 * (y % m)) % m = (2 * y) % m := by
    rw [Int.mul_emod 2 (y % m) m, Int.emod_emod, ← Int.mul_emod 2 y m]
  rw [Int.sub_emod (2 * (y % m)) (x % m) m, Int.emod_emod, product, ← Int.sub_emod]

private theorem propagate_pair (q : Quandle α) (x y z : α) :
    propagate q pair [x, y, z] = [y, z, q.over (q.over x y) z] := rfl

theorem torusWord_fox_propagation (x y z : Int) :
    propagate integerFox torusWord [x, y, z] = [2*x - 2*y + z, x, y] := by
  change propagate integerFox (pair ++ (pair ++ (pair ++ (pair ++ pair)))) [x, y, z] = _
  simp only [propagate_append, propagate_pair, integerFox, List.cons.injEq, and_true]
  omega

/-- For any modulus the endpoint residues can agree only when all
three top residues are equal. -/
theorem torusWord_fox_residues (m x y z : Int)
    (fixed : (propagate integerFox torusWord [x, y, z]).map (· % m) =
      [x % m, y % m, z % m]) : x % m = y % m ∧ y % m = z % m := by
  rw [torusWord_fox_propagation] at fixed
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fixed
  exact fixed.2

end Example

end Jones.BraidColoring
