import Proofs.KhovanovInstantonFirstDifferential

/-! Search the finite chain bidegrees for a first-differential
certificate. The proof uses a homology basis, while the search only
constructs the packed boundary and cycle spans for each bidegree. -/

namespace Jones.Khovanov.Reduction

open Pivot ConcreteCube Linearization

structure FirstDifferentialCertificate where
  degree : Int × Int
  source : List Nat
  target : List Nat
  dual : Nat
  deriving Repr

private def firstSearchDegrees (b : Braid) : List (Int × Int) :=
  ((states b.word).map State.bidegree).eraseDups

private def findAtDegree (b : Braid) (degree : Int × Int) : Option FirstDifferentialCertificate :=
  (findFirstDifferential b degree).map fun ⟨source, target, dual⟩ => ⟨degree, source, target, dual⟩

def findAnyFirstDifferential (b : Braid) : Option FirstDifferentialCertificate :=
  (firstSearchDegrees b).findSome? (findAtDegree b)

/-- Every returned certificate passes the packed checker in its
reported bidegree. -/
theorem findAnyFirstDifferential_verified (b : Braid) {certificate : FirstDifferentialCertificate}
    (found : findAnyFirstDifferential b = some certificate) :
    checkFirstDifferential b certificate.degree certificate.source certificate.target certificate.dual = true := by
  obtain ⟨degree, _, hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨source, target, dual⟩, atDegree, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact findFirstDifferential_verified b degree atDegree

private theorem firstDifferential_add (b : Braid) (u v : (ofBraid b).differential.Homology) :
    BarNatanConjugation.firstDifferential ((ofBraid b).differential.addClasses u v) =
      (ofBraid b).differential.addClasses (BarNatanConjugation.firstDifferential u)
        (BarNatanConjugation.firstDifferential v) := by
  refine Quotient.inductionOn₂ u v ?_
  intro u v
  exact congrArg (Quotient.mk _) (Subtype.ext (BarNatanConjugation.correction_add u.val v.val))

private theorem classOfCoordinates_add {c : FiniteComplex} (r : NormalForm c)
    (u v : Pivot.Vector r.terminal.Index) :
    r.classOfCoordinates (add u v) = c.differential.addClasses (r.classOfCoordinates u) (r.classOfCoordinates v) := by
  have injective : Function.Injective r.homologyCoordinates := fun a b eq => by
    have same := congrArg r.classOfCoordinates eq
    simpa only [r.classOfCoordinates_homologyCoordinates] using same
  apply injective
  rw [r.homologyCoordinates_classOfCoordinates, r.homologyCoordinates_add,
    r.homologyCoordinates_classOfCoordinates, r.homologyCoordinates_classOfCoordinates]

private theorem first_zero_of_no_homogeneous_witness (b : Braid)
    (miss : ∀ degree ∈ firstSearchDegrees b, findFirstDifferential b degree = none) :
    ∀ h : (ofBraid b).differential.Homology,
      BarNatanConjugation.firstDifferential h = (ofBraid b).differential.zeroClass := by
  let c := ofBraid b
  let r := braidNormalForm b
  let f (v : Pivot.Vector r.terminal.Index) :=
    r.homologyCoordinates (BarNatanConjugation.firstDifferential (r.classOfCoordinates v))
  have onColumn (s : r.terminal.Index) : f (basis s) = zero := by
    let degree := r.terminal.degree s
    let h := r.classOfCoordinates (basis s)
    have supported : supportedIn r.terminal.degree degree (basis s) := by
      intro t ht
      have ne : s ≠ t := fun eq => ht (eq ▸ rfl)
      simp [basis, ne]
    have graded : c.hasDegree degree h := (r.homologyCoordinates_degree).mp (by
      change supportedIn r.terminal.degree degree (r.homologyCoordinates (r.classOfCoordinates (basis s)))
      rw [r.homologyCoordinates_classOfCoordinates]
      exact supported)
    have vanishes : BarNatanConjugation.firstDifferential h = c.differential.zeroClass := by
      by_cases present : degree ∈ firstSearchDegrees b
      · apply Classical.byContradiction
        intro nonzero
        have found := (findFirstDifferential_correct b degree).mpr ⟨h, graded, nonzero⟩
        simp [miss degree present] at found
      · obtain ⟨z, eq, support⟩ := graded
        have zZero : z.val = zero := by
          funext t
          apply support
          intro same
          apply present
          simp only [firstSearchDegrees, List.mem_eraseDups, List.mem_map]
          exact ⟨t, mem_states t, same⟩
        have hZero : h = c.differential.zeroClass := eq.symm.trans (congrArg (Quotient.mk _) (Subtype.ext zZero))
        rw [hZero]
        exact BarNatanConjugation.firstDifferential_zero
    change r.homologyCoordinates (BarNatanConjugation.firstDifferential h) = _
    rw [vanishes, r.zeroClass_coordinates]
  intro h
  have image : f (r.homologyCoordinates h) = zero := by
    funext t
    have additive (u v : Pivot.Vector r.terminal.Index) :
        f (add u v) t = (f u t ^^ f v t) := by
      unfold f
      rw [classOfCoordinates_add, firstDifferential_add]
      exact congrFun (r.homologyCoordinates_add (BarNatanConjugation.firstDifferential (r.classOfCoordinates u))
        (BarNatanConjugation.firstDifferential (r.classOfCoordinates v))) t
    rw [FiniteComplex.evaluate_columns r.terminal.nodes r.terminal.nodup r.terminal.complete (fun v => f v t) additive]
    simp [onColumn, zero]
  change r.homologyCoordinates (BarNatanConjugation.firstDifferential (r.classOfCoordinates (r.homologyCoordinates h))) = zero at image
  rw [r.classOfCoordinates_homologyCoordinates, ← r.zeroClass_coordinates] at image
  exact (r.classOfCoordinates_homologyCoordinates (BarNatanConjugation.firstDifferential h)).symm.trans
    ((congrArg r.classOfCoordinates image).trans (r.classOfCoordinates_homologyCoordinates c.differential.zeroClass))

/-- The complete search fails exactly when the first reduced
differential is zero on ordinary homology. -/
theorem findAnyFirstDifferential_eq_none_iff (b : Braid) :
    findAnyFirstDifferential b = none ↔ ∀ h : (ofBraid b).differential.Homology,
      BarNatanConjugation.firstDifferential h = (ofBraid b).differential.zeroClass := by
  constructor
  · intro missing
    apply first_zero_of_no_homogeneous_witness b
    intro degree present
    have fail := List.findSome?_eq_none_iff.mp missing degree present
    cases h : findFirstDifferential b degree <;> simp [findAtDegree, h] at fail ⊢
  · intro vanishes
    cases h : findAnyFirstDifferential b with
    | none => rfl
    | some certificate =>
      obtain ⟨z, _, nonzero⟩ := checkFirstDifferential_sound b certificate.degree certificate.source
        certificate.target certificate.dual (findAnyFirstDifferential_verified b h)
      exact (nonzero (vanishes z)).elim

end Jones.Khovanov.Reduction

namespace Jones.Khovanov.SmallRank

open Reduction

theorem findAnyFirstDifferential_eq_none_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis) : findAnyFirstDifferential b = none :=
  (findAnyFirstDifferential_eq_none_iff b).mpr
    (firstDifferential_eq_zero_of_instanton_comparisons b knot unit nontrivial small reduced unreduced)

end Jones.Khovanov.SmallRank
