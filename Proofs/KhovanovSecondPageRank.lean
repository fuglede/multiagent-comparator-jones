import Proofs.KhovanovLeadingPivot
import Proofs.KhovanovSecondBarNatanDifferential

/-! Compute the rank after the second Bar–Natan differential by
counting quantum-rise-four pivots in the transferred braid complex. -/

namespace Jones.Khovanov.Reduction

open Pivot BarNatanConjugation

private abbrev quantum (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).2
private abbrev homological (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).1

/-- In the surviving ordinary basis, transport the second differential
on ordinary homology to an actual square-zero complex. -/
noncomputable def secondDifferentialComplex (b : Braid)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    Complex (braidNormalForm b).terminal.Index :=
  let r := braidNormalForm b
  { d := fun v => r.homologyCoordinates (secondDifferential vanishes (r.classOfCoordinates v))
    map_zero := by
      have ordinaryZero : r.classOfCoordinates zero = (ofBraid b).differential.zeroClass :=
        (congrArg r.classOfCoordinates r.zeroClass_coordinates).symm.trans (r.classOfCoordinates_homologyCoordinates _)
      exact (congrArg (fun h => r.homologyCoordinates (secondDifferential vanishes h)) ordinaryZero).trans
        ((congrArg r.homologyCoordinates (secondDifferential_zero vanishes)).trans r.zeroClass_coordinates)
    map_add := fun u v => by
      refine (congrArg (fun h => r.homologyCoordinates (secondDifferential vanishes h)) (r.classOfCoordinates_add u v)).trans ?_
      refine (congrArg r.homologyCoordinates (secondDifferential_add vanishes _ _)).trans ?_
      exact r.homologyCoordinates_add _ _
    square_zero := fun v => by
      have readBack := r.classOfCoordinates_homologyCoordinates (secondDifferential vanishes (r.classOfCoordinates v))
      exact (congrArg (fun h => r.homologyCoordinates (secondDifferential vanishes h)) readBack).trans
        ((congrArg r.homologyCoordinates (secondDifferential_square vanishes _)).trans r.zeroClass_coordinates) }

/-- The second differential is the quantum-rise-four part of the
transferred differential on every column. -/
theorem secondDifferentialComplex_isLeadingComponent (b : Braid) (knot : IsKnot b)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    IsLeadingComponent (quantum (braidNormalForm b).terminal) 4 (secondDifferentialComplex b vanishes)
      (braidFilteredModel b).transferred := by
  let r := braidNormalForm b
  let m := braidFilteredModel b
  intro s t
  change r.homologyCoordinates (secondDifferential vanishes (r.classOfCoordinates (basis s))) t =
    if quantum r.terminal t - quantum r.terminal s = 4 then m.transferred.d (basis s) t else false
  have graded := r.classOfBasis_hasDegree s
  by_cases gap : quantum r.terminal t - quantum r.terminal s = 4
  · rw [ite_eq_left gap]
    obtain ⟨z, represents, zGraded⟩ := graded
    have target : quantum r.terminal t = (r.terminal.degree s).2+4 := by
      change quantum r.terminal t = quantum r.terminal s + 4
      omega
    have agreement := secondDifferential_coordinate_eq_transfer b knot (r.terminal.degree s).1
      (r.terminal.degree s).2 vanishes z zGraded t target
    have sourceCoords := (congrArg r.homologyCoordinates represents).trans (r.homologyCoordinates_classOfCoordinates _)
    calc
      _ = r.homologyCoordinates (secondDifferential vanishes (Quotient.mk _ z)) t :=
        (congrArg (fun h : (ofBraid b).differential.Homology => r.homologyCoordinates (secondDifferential vanishes h) t) represents).symm
      _ = _ := agreement.trans (congrArg (fun v => m.transferred.d v t) sourceCoords)
  · rw [ite_eq_right gap]
    have image := r.homologyCoordinates_degree.mpr (secondDifferential_degree b _ _ vanishes graded)
    apply image t
    intro eq
    have second : quantum r.terminal t = quantum r.terminal s + 4 := congrArg Prod.snd eq
    omega

/-- Compute the homology rank after the second differential for a knot
on which the first differential vanishes. -/
def rankAfterSecondDifferential (b : Braid) : Nat :=
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  c.nodes.length - 2 * countLeadingPivots c.nodes.length c.nodes m.transferred (quantum c) 4

/-- The rank after the second differential is computed by the finite
minimum-pivot search on the transferred complex. -/
theorem secondDifferentialComplex_homologyRank (b : Braid) (knot : IsKnot b)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    HasHomologyRank (secondDifferentialComplex b vanishes) (rankAfterSecondDifferential b) := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  exact leadingHomologyRank c.nodes.length c.nodes c.nodup c.complete (Nat.le_refl _)
    (secondDifferentialComplex b vanishes) m.transferred (quantum c) (homological c) 4
    (secondDifferentialComplex_isLeadingComponent b knot vanishes)
    (transferred_raises_four_of_first_zero b knot vanishes) m.homologicalShift

theorem secondDifferentialComplex_homologyRank_iff (b : Braid) (knot : IsKnot b)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    (r : Nat) :
    HasHomologyRank (secondDifferentialComplex b vanishes) r ↔ r = rankAfterSecondDifferential b := by
  have computed := secondDifferentialComplex_homologyRank b knot vanishes
  exact ⟨fun given => given.unique computed, fun eq => eq ▸ computed⟩

end Jones.Khovanov.Reduction
