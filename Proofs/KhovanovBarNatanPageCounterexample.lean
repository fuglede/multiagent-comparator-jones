import Proofs.KhovanovBarNatanPages
import Proofs.BarNatanPackedBoundaryTest

/-! Test the canonical-level obstruction with the cached page
calculation. -/

namespace Jones.Khovanov.Reduction

/-- Check the one-component and unit-Jones conditions and a nonzero
canonical level on the stabilized page. -/
def checkJonesCounterexampleByPage (b : Braid) : Bool :=
  (ClosurePermutation.cycleCount (b.word.map Crossing.index) == 1) &&
    CoefficientSupport.checkUnitJones b &&
    (canonicalLevelByPage b).any (fun s => s != 0)

/-- The page calculation and the packed boundary test accept precisely
the same braids. -/
theorem checkJonesCounterexampleByPage_eq_packed (b : Braid) :
    checkJonesCounterexampleByPage b = checkJonesCounterexampleByPackedBoundary b := by
  have closure : ClosurePermutation.cycleCount (b.word.map Crossing.index) = 1 ↔ IsKnot b := by
    rw [IsKnot,ClosurePermutation.componentCount_eq_cycleCount b.word]
  have nonzeroLevel (knot : IsKnot b) :
      (canonicalLevelByPage b).any (fun s => s != 0) = true ↔
        ¬(canonicalClassAbove b 0 ∧ ¬canonicalClassAbove b 1) := by
    obtain ⟨s, read, threshold⟩ := canonicalLevelByPage_spec b knot
    rw [read, threshold 0, threshold 1]
    by_cases zero : s = 0
    · simp [zero]
    · simp [zero]
      omega
  apply Bool.eq_iff_iff.mpr
  rw [checkJonesCounterexampleByPackedBoundary_eq_true_iff]
  simp only [checkJonesCounterexampleByPage, Bool.and_eq_true, beq_iff_eq,
    CoefficientSupport.checkUnitJones_eq_true_iff, and_assoc, closure]
  exact ⟨fun ⟨knot,unit,level⟩ => ⟨knot,unit,(nonzeroLevel knot).mp level⟩,
    fun ⟨knot,unit,level⟩ => ⟨knot,unit,(nonzeroLevel knot).mpr level⟩⟩

theorem exists_counterexample_of_checkJonesCounterexampleByPage {b : Braid}
    (hit : checkJonesCounterexampleByPage b = true) :
    ∃ c : Braid, IsKnot c ∧ jonesCoefficient c = oneCoefficient ∧ ¬ IsUnknot c :=
  exists_counterexample_of_checkJonesCounterexampleByPackedBoundary ((checkJonesCounterexampleByPage_eq_packed b).symm.trans hit)

end Jones.Khovanov.Reduction
