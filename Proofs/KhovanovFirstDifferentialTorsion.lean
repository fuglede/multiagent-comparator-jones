import Proofs.KhovanovPackedRankCertificate
import Proofs.KhovanovRankFiveInstanton

/-! Apply the Bockstein–Turner relation to the packed first differential.
The unreduced complex, its Bockstein and Turner maps, and their comparison
with the concrete reduced cube are explicit inputs. -/

namespace Jones.Khovanov.Reduction

open Pivot BarNatanConjugation

/-- A nonzero reduced Turner witness forces the unreduced Bockstein
to be nonzero. The inclusion identifies the reduced Turner map with
the restriction of the unreduced one. -/
theorem bockstein_nonzero_of_checkFirstDifferential (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true)
    {α : Type} (unreduced : Complex α)
    (includeReduced : (ofBraid b).differential.Homology → unreduced.Homology)
    (injective : Function.Injective includeReduced)
    (includeZero : includeReduced (ofBraid b).differential.zeroClass = unreduced.zeroClass)
    (bockstein vertical turner : unreduced.Homology → unreduced.Homology)
    (verticalZero : vertical unreduced.zeroClass = unreduced.zeroClass)
    (relation : ∀ h, turner h = unreduced.addClasses (bockstein (vertical h)) (vertical (bockstein h)))
    (commutes : ∀ h, turner (includeReduced h) = includeReduced (firstDifferential h)) :
    ∃ h, bockstein h ≠ unreduced.zeroClass := by
  obtain ⟨h, _, nonzero⟩ := checkFirstDifferential_sound b degree source target dual accepted
  apply Classical.byContradiction
  intro vanishes
  have zero (u : unreduced.Homology) : bockstein u = unreduced.zeroClass :=
    Classical.byContradiction fun nonzeroAtU => vanishes ⟨u, nonzeroAtU⟩
  have turnerZero : turner (includeReduced h) = unreduced.zeroClass := by
    rw [relation, zero (vertical (includeReduced h)), zero (includeReduced h), verticalZero]
    rfl
  exact nonzero (injective ((commutes h).symm.trans (turnerZero.trans includeZero.symm)))

/-- Given the reduced/unreduced comparison and the characteristic-zero
rank-ten result at rank five, an accepted witness excludes ordinary
mod-two rank five. The mod-two splitting and universal coefficients
enter only through their total-rank formulas. -/
theorem rank_ne_five_of_checkFirstDifferential_of_bockstein (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true)
    {α : Type} (unreduced : Complex α)
    (includeReduced : (ofBraid b).differential.Homology → unreduced.Homology)
    (injective : Function.Injective includeReduced)
    (includeZero : includeReduced (ofBraid b).differential.zeroClass = unreduced.zeroClass)
    (bockstein vertical turner : unreduced.Homology → unreduced.Homology)
    (verticalZero : vertical unreduced.zeroClass = unreduced.zeroClass)
    (relation : ∀ h, turner h = unreduced.addClasses (bockstein (vertical h)) (vertical (bockstein h)))
    (commutes : ∀ h, turner (includeReduced h) = includeReduced (firstDifferential h))
    (unreducedRat unreducedModTwo twoTorsion : Nat)
    (rationalRank : (homologyDegrees b).length = 5 → unreducedRat = 10)
    (modTwoSplit : unreducedModTwo = 2 * (homologyDegrees b).length)
    (universalCoefficients : unreducedModTwo = unreducedRat + 2 * twoTorsion)
    (bocksteinZero : twoTorsion = 0 → ∀ h, bockstein h = unreduced.zeroClass) :
    (homologyDegrees b).length ≠ 5 := by
  intro five
  have noTwoTorsion := SmallRank.unreduced_two_torsion_zero_of_rank_five unreducedRat unreducedModTwo twoTorsion
    (rationalRank five) (five ▸ modTwoSplit) universalCoefficients
  obtain ⟨h, nonzero⟩ := bockstein_nonzero_of_checkFirstDifferential b degree source target dual accepted
    unreduced includeReduced injective includeZero bockstein vertical turner verticalZero relation commutes
  exact nonzero (bocksteinZero noTwoTorsion h)

end Jones.Khovanov.Reduction
