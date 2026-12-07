import Proofs.KhovanovLowerRationalCertificate

/-! Explicit state-ordered witnesses for the rational Bar–Natan filtration. -/

namespace Jones.Khovanov.RationalBarNatan

/-- The three-strand figure-eight braid with signed word `[1, -2, 1, -2]`. -/
def figureEightBraid : Braid :=
  ⟨2,[⟨0,.positive⟩,⟨1,.negative⟩,⟨0,.positive⟩,⟨1,.negative⟩]⟩

theorem figureEightBraid_isKnot : IsKnot figureEightBraid := by
  unfold IsKnot
  decide

theorem rationalCanonicalLevel_figureEight : rationalCanonicalLevel figureEightBraid figureEightBraid_isKnot = 0 :=
  rationalCanonicalLevel_eq_of_lowerRationalCertificates figureEightBraid figureEightBraid_isKnot 0 (-1)
    [0,-1,0,0] [0,0,0,0,-1,1,0,0] rfl rfl

/-- The two-strand negative trefoil braid with signed word `[-1, -1, -1]`. -/
def negativeTrefoilBraid : Braid := ⟨1,[⟨0,.negative⟩,⟨0,.negative⟩,⟨0,.negative⟩]⟩

theorem negativeTrefoilBraid_isKnot : IsKnot negativeTrefoilBraid := by
  unfold IsKnot
  decide

theorem rationalCanonicalLevel_negativeTrefoil :
    rationalCanonicalLevel negativeTrefoilBraid negativeTrefoilBraid_isKnot = -2 :=
  rationalCanonicalLevel_eq_of_lowerRationalCertificates negativeTrefoilBraid negativeTrefoilBraid_isKnot (-2) 1
    [-1,0,0] [1,0] rfl rfl

theorem negativeTrefoilBraid_not_isUnknot : ¬ IsUnknot negativeTrefoilBraid :=
  not_isUnknot_of_lowerBinaryObstruction negativeTrefoilBraid negativeTrefoilBraid_isKnot (-1) (by decide) [1,0] rfl

/-- The two-strand positive trefoil braid with signed word `[1, 1, 1]`. -/
def positiveTrefoilBraid : Braid := ⟨1,[⟨0,.positive⟩,⟨0,.positive⟩,⟨0,.positive⟩]⟩

theorem positiveTrefoilBraid_isKnot : IsKnot positiveTrefoilBraid := by
  unfold IsKnot
  decide

theorem positiveTrefoilBraid_not_isUnknot : ¬ IsUnknot positiveTrefoilBraid :=
  not_isUnknot_of_lowerOddSolution positiveTrefoilBraid positiveTrefoilBraid_isKnot 2 1 (by decide) [] rfl rfl

theorem rationalCanonicalLevel_unknot : rationalCanonicalLevel unknot Reduction.unknot_isKnot = 0 :=
  rationalCanonicalLevel_eq_of_lowerRationalCertificates unknot Reduction.unknot_isKnot 0 1 [] [1] rfl rfl

end Jones.Khovanov.RationalBarNatan
