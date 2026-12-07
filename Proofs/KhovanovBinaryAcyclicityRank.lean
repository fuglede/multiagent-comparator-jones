import Proofs.KhovanovRationalBoundaryRank

namespace Jones.Khovanov.IntegralRank

open Pivot (Vector basis zero)
open Reduction (FiniteComplex reduce)
open UnreducedCube (parity)

private theorem terminal_length_eq_zero (c : FiniteComplex)
    (acyclic : ∀ z, c.differential.d z = zero → ∃ w, c.differential.d w = z) :
    (reduce c).terminal.nodes.length = 0 := by
  let r := reduce c
  have allZero (x : c.differential.Homology) : x = c.differential.zeroClass := by
    refine Quotient.inductionOn x (fun z => ?_)
    obtain ⟨w,eq⟩ := acyclic z.val z.property
    exact Quotient.sound ⟨w, by simpa only [Pivot.add_zero] using eq⟩
  have empty (t : r.terminal.Index) : False := by
    have eq := (allZero (r.classOfCoordinates (basis t))).trans (allZero (r.classOfCoordinates zero)).symm
    have same := congrArg r.homologyCoordinates eq
    rw [r.homologyCoordinates_classOfCoordinates, r.homologyCoordinates_classOfCoordinates] at same
    simpa [basis, zero] using congrFun same t
  cases h : r.terminal.nodes with
  | nil => rfl
  | cons t _ => exact (empty t).elim

/-- Acyclicity of a finite binary reduction implies acyclicity over
the rationals for the same integral differential. -/
theorem rational_boundary_of_binary_acyclic (c : FiniteComplex)
    (dInt : (c.Index → Int) → c.Index → Int) (dRat : (c.Index → Rat) → c.Index → Rat)
    (square : ∀ v, dInt (dInt v) = fun _ => 0) (zeroInt : dInt (fun _ => 0) = fun _ => 0)
    (addInt : ∀ u v, dInt (fun t => u t + v t) = fun t => dInt u t + dInt v t)
    (scaleInt : ∀ (a : Int) v, dInt (fun t => a * v t) = fun t => a * dInt v t)
    (binary : ∀ v, (fun t => parity (dInt v t)) = c.differential.d (fun t => parity (v t)))
    (rational : ∀ v, (fun t => (dInt v t : Rat)) = dRat (fun t => (v t : Rat)))
    (scaleRat : ∀ (a : Rat) v, dRat (fun t => a * v t) = fun t => a * dRat v t)
    (acyclic : ∀ z, c.differential.d z = zero → ∃ w, c.differential.d w = z)
    (z : c.Index → Rat) (closed : dRat z = fun _ => 0) : ∃ w, dRat w = z := by
  apply Classical.byContradiction
  intro noBoundary
  let cycles : Fin 1 → c.Index → Rat := fun _ => z
  have independent : IndependentRationalCycles dRat cycles := by
    refine ⟨fun _ => closed, ?_⟩
    intro a v relation
    have scaleEq : dRat v = fun t => a 0 * z t := by
      funext t
      have atT := congrFun relation t
      simpa only [rationalCombination, cycles, show List.finRange 1 = [0] by decide,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero] using atT
    have aZero : a 0 = 0 := by
      apply Classical.byContradiction
      intro ne
      apply noBoundary
      refine ⟨fun t => (1 / a 0) * v t, ?_⟩
      rw [scaleRat, scaleEq]
      funext t
      rw [← Rat.mul_assoc, Rat.div_mul_cancel ne, Rat.one_mul]
    funext j
    have eq : j = 0 := Fin.ext (by have := j.isLt; change j.val = 0; omega)
    simpa only [eq] using aZero
  obtain ⟨preimages,binIndependent⟩ := independent_boundaries_of_reduce c
  let lifts (i : Fin (reduce c).pivots) (t : c.Index) : Int := if preimages i t then 1 else 0
  have family : (fun i t => parity (dInt (lifts i) t)) = fun i => c.differential.d (preimages i) := by
    funext i
    rw [binary]
    apply congrArg c.differential.d
    funext t
    dsimp only [lifts]
    cases preimages i t <;> decide
  have liftIndependent : IntegralIndependent (fun i => dInt (lifts i)) :=
    integralIndependent_of_binaryIndependent _ (by rwa [family])
  obtain ⟨integral,classes⟩ := independentCycles_of_rational c.nodes c.complete dInt dRat
    rational scaleRat cycles independent
  have bound := boundary_rank_bound c.nodes c.complete dInt square zeroInt addInt scaleInt lifts
    liftIndependent integral classes
  have size := (reduce c).basisSize
  rw [terminal_length_eq_zero c acyclic] at size
  omega

end Jones.Khovanov.IntegralRank
