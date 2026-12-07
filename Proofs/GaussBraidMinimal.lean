import Proofs.GaussBraidCurl
import Proofs.GaussBraidBigonWidth
import Proofs.GaussBraidCyclicTriangle

/-! Simultaneous width and crossing minimization gives necessary local
conditions on a braid representative of any Jones counterexample. -/

namespace Jones.GaussReidemeister

/-- Conditions guaranteed by a shortest word among minimum-width Markov
representatives of a knot. -/
structure ReducedGaussBraid (braid : Braid) : Prop where
  generator_count : ∀ i : Fin braid.gaps, (braid.word.map Crossing.index).count i ≠ 1
  curl_free : ∀ {labels : List Nat} {code : Code}, braidCode braid labels = some code →
    ∀ label, (Move.curl label).apply code = none
  bigon_bound : ∀ {labels : List Nat} {code edited : Code} {c d : Nat},
    braidCode braid labels = some code → (Move.bigon c d).apply code = some edited →
      bigonSameDirection code c d = false ∧ 2*braid.gaps+2+braid.gaps%2 ≤ braid.word.length
  cyclic_triangle_bound : ∀ {labels : List Nat} {code : Code}, braidCode braid labels = some code →
    CheckedCyclicTriangle code → 2*braid.gaps+2-braid.gaps%2 ≤ braid.word.length
  cyclic_trim_free : ∀ labels top bottom middle, replayBraidCyclicTriangleTrim braid labels top bottom middle = none

private theorem braid_minimizer (allowed : Braid → Prop) (measure : Braid → Nat)
    (existsBraid : ∃ braid, allowed braid) :
    ∃ b, allowed b ∧ ∀ c, allowed c → measure b ≤ measure c := by
  obtain ⟨b,eligible⟩ := existsBraid
  suffices bound : ∀ length (c : Braid), allowed c → measure c = length →
      ∃ least, allowed least ∧ ∀ d, allowed d → measure least ≤ measure d from bound (measure b) b eligible rfl
  intro length
  refine Nat.strongRecOn length ?_
  intro n ih c allowedC size
  by_cases earlier : ∃ d, measure d < n ∧ allowed d
  · obtain ⟨d,less,allowedD⟩ := earlier
    exact ih (measure d) less d allowedD rfl
  · exact ⟨c,allowedC,fun d allowedD => Nat.le_of_not_gt (fun less => earlier ⟨d,size ▸ less,allowedD⟩)⟩

/-- Every knot braid is Markov equivalent to a representative satisfying
all the local Gauss constraints. -/
theorem exists_reduced_gauss (source : Braid) (knot : IsKnot source) :
    ∃ target : Braid, MarkovEquivalent source target ∧ IsKnot target ∧ ReducedGaussBraid target := by
  obtain ⟨thin,first,width⟩ := braid_minimizer (MarkovEquivalent source) Braid.gaps ⟨source,.refl _⟩
  obtain ⟨target,⟨move,sameWidth⟩,length⟩ := braid_minimizer
    (fun b => MarkovEquivalent source b ∧ b.gaps = thin.gaps) (fun b => b.word.length)
    ⟨thin,first,rfl⟩
  have minimalWidth : ∀ b, MarkovEquivalent target b → target.gaps ≤ b.gaps := by
    intro b reachable
    rw [sameWidth]
    exact width b (move.trans reachable)
  have minimalLength : ∀ b, MarkovEquivalent target b → b.gaps = target.gaps →
      target.word.length ≤ b.word.length := by
    intro b reachable equal
    exact length b ⟨move.trans reachable,equal.trans sameWidth⟩
  refine ⟨target,move,SingletonCut.isKnot_of_markov move knot,
    ⟨SingletonCut.no_singletons_of_minimal_width target minimalWidth,?_,?_,?_,?_⟩⟩
  · intro labels code read label
    cases checked : (Move.curl label).apply code with
    | none => rfl
    | some edited =>
      obtain ⟨shorter,widthDrop,_,relation⟩ := braidCode_curl_markov_reduce read checked
      have impossible := minimalWidth shorter relation
      omega
  · intro labels code edited c d read checked
    cases parallel : bigonSameDirection code c d with
    | false => exact ⟨rfl,braidCode_antiparallel_bigon_length_of_minimal read checked parallel minimalWidth⟩
    | true =>
      obtain ⟨shorter,same,short,relation⟩ := braidCode_parallel_bigon_markov_reduce read checked parallel
      have impossible := minimalLength shorter relation same
      omega

  · intro labels code read triangle
    exact braidCode_cyclic_triangle_length_of_minimal read triangle.sides triangle.distinct minimalWidth
  · intro labels top bottom middle
    cases attempt : replayBraidCyclicTriangleTrim target labels top bottom middle with
    | none => rfl
    | some trim =>
      have bound := minimalWidth trim.target trim.markov
      have drop := trim.width
      omega

/-- Jones detection on the locally reduced representatives implies
unrestricted Jones detection. -/
theorem detects_of_reduced_gauss
    (detects : ∀ b : Braid, IsKnot b → ReducedGaussBraid b → jonesCoefficient b = oneCoefficient → IsUnknot b)
    (source : Braid) (knot : IsKnot source) (unit : jonesCoefficient source = oneCoefficient) :
    IsUnknot source := by
  obtain ⟨target,markov,knotTarget,reduced⟩ := exists_reduced_gauss source knot
  have targetUnit := (jonesCoefficient_markov markov).symm.trans unit
  exact markov.trans (detects target knotTarget reduced targetUnit)

end Jones.GaussReidemeister
