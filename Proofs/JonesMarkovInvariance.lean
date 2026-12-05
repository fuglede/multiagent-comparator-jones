import Proofs.JonesArtinInvariance
import Proofs.JonesStabilization

/-! The exact Jones coefficients are constant on Markov equivalence classes. -/

namespace Jones

/-- Every defining Markov move preserves the normalized Jones coefficients. -/
theorem jonesCoefficient_markovStep {a b : Braid} (move : MarkovStep a b) :
    jonesCoefficient a = jonesCoefficient b := by
  cases move with
  | artin step => exact jonesCoefficient_artin step
  | cycle u v => exact jonesCoefficient_cycle u v
  | stabilize w s => exact (jonesCoefficient_stabilize w s).symm

/-- The normalized state sum is an invariant of the presented oriented closures. -/
theorem jonesCoefficient_markov {a b : Braid} (equiv : MarkovEquivalent a b) :
    jonesCoefficient a = jonesCoefficient b := by
  induction equiv with
  | step move => exact jonesCoefficient_markovStep move
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

/-- A braid in the unknot's Markov class has the unit Jones polynomial. -/
theorem jonesCoefficient_eq_one_of_isUnknot {b : Braid} (unknotted : IsUnknot b) :
    jonesCoefficient b = oneCoefficient := by
  rw [jonesCoefficient_markov unknotted]
  funext e
  simp [jonesCoefficient,unknot,bracketStates,componentCount,joinComponents,loopPowerCoefficient]

end Jones
