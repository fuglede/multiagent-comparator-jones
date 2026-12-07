import Proofs.EKTClaspClassReduction
import Proofs.GaussReidemeisterRelabel

/-! Reuse a planar certificate on the Gauss diagram read from an actual
clasp word, with the circuit and local reductions checked directly. -/

namespace Jones.EKT

open GaussReidemeister

private def reducedClassKeys : List Code :=
  claspClassCodes.flatMap fun code => cyclicLabelKeys (deleteGreedy code 32)

private def matchesClassCode (code : Code) : Bool :=
  let key := code.normalizeLabels
  reducedClassKeys.any fun other => decide (other = key)

private theorem matchesClassCode_sound {code : Code} (checked : matchesClassCode code = true) :
    DiagramEquivalent code [] := by
  obtain ⟨_,member,matched⟩ := List.any_eq_true.mp checked
  obtain ⟨reference,included,atReference⟩ := List.mem_flatMap.mp member
  have reduction := (deleteGreedy_sound reference 32).symm.trans (claspClassCode_reduces included)
  exact cyclicLabelKey_reduces (of_decide_eq_true matched ▸ atReference) reduction

private def searchClaspReduction (code : Code) : Nat → Bool
  | 0 => matchesClassCode (deleteGreedy code 32)
  | fuel+1 =>
    let reduced := deleteGreedy code 32
    matchesClassCode reduced || (triangleNeighbors reduced).any (searchClaspReduction · fuel)

private theorem searchClaspReduction_sound {code : Code} {fuel : Nat}
    (checked : searchClaspReduction code fuel = true) : DiagramEquivalent code [] := by
  induction fuel generalizing code with
  | zero => exact (deleteGreedy_sound code 32).trans (matchesClassCode_sound checked)
  | succ fuel ih =>
    unfold searchClaspReduction at checked
    apply (deleteGreedy_sound code 32).trans
    rcases Bool.or_eq_true_iff.mp checked with direct | neighbors
    · exact matchesClassCode_sound direct
    · obtain ⟨next,member,found⟩ := List.any_eq_true.mp neighbors
      exact (triangleNeighbors_sound member).trans (ih found)

/-- Check the whole circuit and search for a shared planar reduction,
allowing the indicated number of triangle moves between deletion passes. -/
def checkClaspDiagramReduction (word : BraidWord 3) (triangleFuel : Nat := 0) : Bool :=
  let circuit := claspCircuit word
  claspCircuitVisits word circuit && searchClaspReduction (claspGaussCode word circuit) triangleFuel

theorem checkClaspDiagramReduction_sound {word : BraidWord 3} {triangleFuel : Nat}
    (checked : checkClaspDiagramReduction word triangleFuel = true) :
    claspCircuitVisits word (claspCircuit word) = true ∧
      DiagramEquivalent (claspGaussCode word (claspCircuit word)) [] := by
  obtain ⟨visits,compared⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨visits,searchClaspReduction_sound compared⟩

end Jones.EKT
