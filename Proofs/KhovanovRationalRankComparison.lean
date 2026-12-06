import Proofs.KhovanovRationalHomologyDimension
import Proofs.KhovanovRationalBarNatanFreeRank
import Proofs.KhovanovTwoPrimarySaturation

/-! Compare the rational homology coordinates with the cycle families
and mod-two bounds used in the concrete braid computations. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalHomology (LinearCoordinates Complex)

variable {n : Nat} {word : BraidWord n}

theorem reduced_independent_cycles_of_rank {r : Nat} (rank : (reducedComplex word).HasRank r) :
    ∃ cycles : Fin r → ConcreteCube.State word → Rat,
      ReducedScalars.IndependentRationalCycles word cycles := by
  obtain ⟨coords⟩ := rank
  obtain ⟨z, independent⟩ := coords.exists_independent_cycles
  refine ⟨fun i => (z i).val, fun i => (z i).property, fun c w h => ?_⟩
  exact independent c w (fun t => congrFun h t)

theorem unreduced_independent_cycles_of_rank {r : Nat} (rank : (unreducedComplex word).HasRank r) :
    ∃ cycles : Fin r → UnreducedCube.State word → Rat,
      IntegralRank.IndependentRationalCycles (UnreducedCube.rationalLinear word).map cycles := by
  obtain ⟨coords⟩ := rank
  obtain ⟨z, independent⟩ := coords.exists_independent_cycles
  refine ⟨fun i => (z i).val, fun i => (z i).property, fun c w h => ?_⟩
  exact independent c w (fun t => congrFun h t)

theorem reduced_rank_ge_of_independent {r k : Nat} (rank : (reducedComplex word).HasRank r)
    (cycles : Fin k → ConcreteCube.State word → Rat) (independent : ReducedScalars.IndependentRationalCycles word cycles) :
    k ≤ r := by
  obtain ⟨coords⟩ := rank
  let z (i : Fin k) : (reducedComplex word).Cycle := ⟨cycles i, independent.1 i⟩
  apply coords.finSize_ge_of_independent z
  intro c w h
  apply independent.2 c w
  funext t
  exact (congrFun (congrArg (reducedComplex word).coeff h) t).trans
    ((reducedComplex word).coeff_weightedCycles z c (List.finRange k) t)

theorem reduced_rank_le_modTwo (b : Braid) {r : Nat} (rank : (reducedComplex b.word).HasRank r) :
    r ≤ (Reduction.homologyDegrees b).length := by
  obtain ⟨cycles, independent⟩ := reduced_independent_cycles_of_rank rank
  exact ReducedScalars.rational_rank_le_modTwo b cycles independent

/-- A rational lower-bound certificate that reaches the computed mod-two
rank determines the concrete rational rank. -/
theorem reduced_rank_of_modTwo_lower (b : Braid) (knot : IsKnot b) {r : Nat}
    (cycles : Fin r → ConcreteCube.State b.word → Rat)
    (independent : ReducedScalars.IndependentRationalCycles b.word cycles)
    (modTwo : (Reduction.homologyDegrees b).length = r) : (reducedComplex b.word).HasRank r := by
  obtain ⟨m, _, _, reduced, _⟩ := knotSpecializationCoordinates b knot
  have lower := reduced_rank_ge_of_independent reduced cycles independent
  have upper := reduced_rank_le_modTwo b reduced
  have agrees : 1 + 2 * m = r := by omega
  exact agrees ▸ reduced

/-- At reduced mod-two rank five, unreduced rational rank ten gives
saturation at two for the integral unreduced braid differential. -/
theorem unreduced_saturation_at_rank_five (b : Braid) (modTwo : (Reduction.homologyDegrees b).length = 5)
    (rationalRank : (unreducedComplex b.word).HasRank 10) :
    IntegralRank.SaturatedAtTwo (UnreducedCube.signedDifferential (word := b.word)) := by
  obtain ⟨cycles, independent⟩ := unreduced_independent_cycles_of_rank rationalRank
  exact Reduction.unreduced_saturated_at_two_of_rational_rank b cycles independent (by omega)

end Jones.Khovanov.RationalBarNatan
