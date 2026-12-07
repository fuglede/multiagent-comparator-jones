import Challenge
import Proofs.BarNatanHomologicalCutoff

/-! Small verification cases and the exact challenge statement. -/

namespace Jones.Khovanov.Reduction

open Pivot

theorem hasCounterexample_of_checkJonesCounterexampleByCutoff {b : Braid}
    (accepted : checkJonesCounterexampleByCutoff b = true) : Challenge.HasCounterexample :=
  exists_counterexample_of_checkJonesCounterexampleByCutoff accepted

#print axioms excludes_canonicalLevel_of_failsPairingCutoff
#print axioms not_isUnknot_of_failsPairingCutoff
#print axioms failsPairingCutoff_of_violation
#print axioms exists_pairing_iff_cutoff
#print axioms failsPairingCutoff_eq_false_iff
#print axioms canonicalClassAbove_of_possibleSurvivingDegrees_singleton
#print axioms survivingDegreesInCutoffInterval_eq
#print axioms mem_possibleSurvivingDegrees_of_between
#print axioms exists_counterexample_of_checkJonesCounterexampleByCutoff

private def exampleDegrees : BigradedBasis := [(0,0),(1,2),(2,2),(3,4),(0,4)]

example (q : Int) : rankEulerCoefficient exampleDegrees q = oneCoefficient q := by
  by_cases zero : q = 0
  · subst q
    decide +kernel
  · by_cases two : q = 2
    · subst q
      decide +kernel
    · by_cases four : q = 4
      · subst q
        decide +kernel
      · simp [exampleDegrees,rankEulerCoefficient,parityRank,oneCoefficient,
          Ne.symm zero,Ne.symm two,Ne.symm four,zero]

example : violatesPairingCutoff exampleDegrees 0 0 4 = true := by
  decide +kernel

example : failsPairingCutoff exampleDegrees 0 = true := by
  decide +kernel

example : failsPairingCutoff exampleDegrees 4 = false := by
  decide +kernel

private def ambiguousDegrees : BigradedBasis := [(0,0),(0,2),(1,2),(1,4),(2,4)]

example :
    (∃ pairs : List QuantumPair,
      ambiguousDegrees.Perm ((0,0) :: pairs.flatMap QuantumPair.degrees)) ∧
    (∃ pairs : List QuantumPair,
      ambiguousDegrees.Perm ((0,2) :: pairs.flatMap QuantumPair.degrees)) := by
  let finalPair : QuantumPair := ⟨(1,2),(2,4),by decide,by decide⟩
  let zeroPair : QuantumPair := ⟨(0,2),(1,4),by decide,by decide⟩
  let twoPair : QuantumPair := ⟨(0,0),(1,4),by decide,by decide⟩
  refine ⟨⟨[zeroPair,finalPair], ?_⟩, ⟨[twoPair,finalPair], ?_⟩⟩ <;> decide +kernel

example : possibleSurvivingDegrees ambiguousDegrees = [0,2] := by decide +kernel

example : survivingDegreesInCutoffInterval ambiguousDegrees = [0,2] := by decide +kernel

example : survivingDegreesInCutoffInterval exampleDegrees = [4] := by decide +kernel

example : possibleSurvivingDegrees (homologyDegrees unknot) = [0] := by decide +kernel

example : checkJonesCounterexampleByCutoff unknot = false := by decide +kernel

private def trefoil (sign : Sign) : Braid := ⟨1, List.replicate 3 ⟨0,sign⟩⟩

example : failsPairingCutoff (homologyDegrees (trefoil .positive)) 0 = true := by decide +kernel
example : failsPairingCutoff (homologyDegrees (trefoil .negative)) 0 = true := by decide +kernel
example : checkJonesCounterexampleByCutoff (trefoil .positive) = false := by decide +kernel
example : possibleSurvivingDegrees (homologyDegrees (trefoil .positive)) = [2] := by decide +kernel
example : possibleSurvivingDegrees (homologyDegrees (trefoil .negative)) = [-2] := by decide +kernel

private def figureEight : Braid :=
  ⟨2, [⟨0, .positive⟩, ⟨1, .negative⟩, ⟨0, .positive⟩, ⟨1, .negative⟩]⟩

#eval let basis := homologyDegrees figureEight
  (possibleSurvivingDegrees basis, survivingDegreesInCutoffInterval basis)

#print axioms hasCounterexample_of_checkJonesCounterexampleByCutoff

end Jones.Khovanov.Reduction
