import Proofs.BarNatanReducedModel
import Proofs.KhovanovFirstBarNatanDifferential

/-! Compare the direct first Bar–Natan differential to the transferred filtered map. -/

namespace Jones.Khovanov.Reduction

open ConcreteCube Linearization Pivot BarNatanConjugation

private abbrev quantum (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).2

private theorem ordinary_zero_coordinates {c : FiniteComplex} (r : NormalForm c) :
    r.homologyCoordinates c.differential.zeroClass = zero := by
  have zeroAdd : c.differential.addClasses c.differential.zeroClass c.differential.zeroClass =
      c.differential.zeroClass := congrArg (Quotient.mk _) (Subtype.ext (add_self zero))
  have coordinates := r.homologyCoordinates_add c.differential.zeroClass c.differential.zeroClass
  rwa [zeroAdd, add_self] at coordinates

/-- In quantum degree `q+2`, direct application of the first differential
has the same coordinates as the transferred filtered map. -/
theorem firstDifferential_coordinate_eq_transfer (b : Braid) (p q : Int)
    (z : (ofBraid b).differential.Cycle) (graded : supportedIn (ofBraid b).degree (p, q) z.val)
    (target : (braidNormalForm b).terminal.Index) (targetDegree : quantum (braidNormalForm b).terminal target = q+2) :
    (braidNormalForm b).homologyCoordinates (firstDifferential (Quotient.mk _ z)) target =
      (braidFilteredModel b).transferred.d ((braidNormalForm b).homologyCoordinates (Quotient.mk _ z)) target := by
  let c := ofBraid b
  let r := braidNormalForm b
  let m := braidFilteredModel b
  let coords := r.homologyCoordinates (Quotient.mk _ z)
  have coordsGraded : supportedIn r.terminal.degree (p, q) coords :=
    r.homologyCoordinates_degree.mpr ⟨z, rfl, graded⟩
  have sourceAbove : Above (quantum c) q z.val :=
    fun s below => graded s (fun equal => (Int.ne_of_lt below) (congrArg Prod.snd equal))
  have higher : Above (quantum r.terminal) (q+1) (add (m.lowerVector z.val) coords) := by
    intro t below
    change (m.lowerVector z.val t ^^ coords t) = false
    by_cases exactDegree : quantum r.terminal t = q
    · have eq := braidFilteredModel_lower_leading b z sourceAbove t exactDegree
      change m.lowerVector z.val t = coords t at eq
      rw [eq, Bool.xor_self]
    · have low : quantum r.terminal t < q := by omega
      rw [m.lower_above sourceAbove t low, coordsGraded t (fun equal => exactDegree (congrArg Prod.snd equal)),
        Bool.false_xor]
  have transferredEqual : m.transferred.d (m.lowerVector z.val) target = m.transferred.d coords target := by
    have below : quantum r.terminal target < (q+1)+2 := by
      change quantum r.terminal target = q+2 at targetDegree
      omega
    have high := m.raises higher target below
    have addAt := congrFun (m.transferred.map_add (m.lowerVector z.val) coords) target
    have atTarget := addAt.symm.trans high
    change (m.transferred.d (m.lowerVector z.val) target ^^ m.transferred.d coords target) = false at atTarget
    cases a : m.transferred.d (m.lowerVector z.val) target <;>
      cases b : m.transferred.d coords target <;> simp_all
  let value : Vector (State b.word) := z.val
  have ordinaryClosed : (LinearizedCube.complex b.word).d value = zero := z.property
  let image : c.differential.Cycle :=
    ⟨correction value, (correction_commutes value).trans (by rw [ordinaryClosed, correction_zero]; rfl)⟩
  have imageAbove : Above (quantum c) (q+2) image.val := correction_raises_filtration sourceAbove
  have monomialImage : (monomialComplex b.word).d z.val = image.val :=
    (monomial_eq_ordinary_add_correction value).trans (by
      change add ((LinearizedCube.complex b.word).d value) (correction value) = correction value
      rw [ordinaryClosed, zero_add])
  calc
    _ = m.lowerVector image.val target := (braidFilteredModel_lower_leading b image imageAbove target targetDegree).symm
    _ = m.transferred.d (m.lowerVector z.val) target :=
      congrFun ((congrArg m.lowerVector monomialImage.symm).trans (m.lower_chain z.val)) target
    _ = _ := transferredEqual

/-- A nonzero direct first differential implies a quantum-rise-two entry
of the transferred complex. -/
theorem transferred_has_gap_two_of_firstDifferential (b : Braid) (degree : Int × Int)
    (h : (ofBraid b).differential.Homology) (graded : (ofBraid b).hasDegree degree h)
    (nonzero : firstDifferential h ≠ (ofBraid b).differential.zeroClass) :
    ∃ s t : (braidNormalForm b).terminal.Index, (braidFilteredModel b).transferred.d (basis s) t = true ∧
      quantum (braidNormalForm b).terminal t - quantum (braidNormalForm b).terminal s = 2 := by
  let r := braidNormalForm b
  let m := braidFilteredModel b
  have imageExists : ∃ t, r.homologyCoordinates (firstDifferential h) t = true := by
    apply Classical.byContradiction
    intro absent
    apply nonzero
    apply (Function.LeftInverse.injective r.classOfCoordinates_homologyCoordinates)
    rw [ordinary_zero_coordinates]
    funext t
    exact Bool.eq_false_iff.mpr (fun active => absent ⟨t, active⟩)
  obtain ⟨t, image⟩ := imageExists
  have targetGraded := r.homologyCoordinates_degree.mpr (firstDifferential_degree b degree.1 degree.2 graded)
  have targetDegree : quantum r.terminal t = degree.2+2 := by
    apply Classical.byContradiction
    intro absent
    exact Bool.false_ne_true ((targetGraded t (fun equal => absent (congrArg Prod.snd equal))).symm.trans image)
  let coords := r.homologyCoordinates h
  have sourceGraded := r.homologyCoordinates_degree.mpr graded
  have transferred : m.transferred.d coords t = true := by
    obtain ⟨z, rfl, supported⟩ := graded
    exact (firstDifferential_coordinate_eq_transfer b degree.1 degree.2 z supported t targetDegree).symm.trans image
  have sourceExists : ∃ s, (coords s && m.transferred.d (basis s) t) = true := by
    apply Classical.byContradiction
    intro absent
    rw [FiniteComplex.differential_columns r.terminal.nodes r.terminal.nodup r.terminal.complete] at transferred
    have allZero : sum r.terminal.nodes (fun s => coords s && m.transferred.d (basis s) t) = false := by
      rw [← sum_false r.terminal.nodes]
      apply sum_congr
      intro s _
      exact Bool.eq_false_iff.mpr (fun active => absent ⟨s, active⟩)
    exact Bool.false_ne_true (allZero.symm.trans transferred)
  obtain ⟨s, active⟩ := sourceExists
  obtain ⟨source, entry⟩ := Bool.and_eq_true_iff.mp active
  have sourceDegree : quantum r.terminal s = degree.2 := by
    apply Classical.byContradiction
    intro absent
    exact Bool.false_ne_true ((sourceGraded s (fun equal => absent (congrArg Prod.snd equal))).symm.trans source)
  refine ⟨s, t, entry, ?_⟩
  change quantum r.terminal t - quantum r.terminal s = 2
  omega

/-- A quantum-rise-two entry is already detected on ordinary homology. -/
theorem firstDifferential_nonzero_of_transferred_gap_two (b : Braid)
    {s t : (braidNormalForm b).terminal.Index}
    (entry : (braidFilteredModel b).transferred.d (basis s) t = true)
    (gap : quantum (braidNormalForm b).terminal t - quantum (braidNormalForm b).terminal s = 2) :
    firstDifferential ((braidNormalForm b).classOfCoordinates (basis s)) ≠
      (ofBraid b).differential.zeroClass := by
  let r := braidNormalForm b
  let h := r.classOfCoordinates (basis s)
  have coordinates : r.homologyCoordinates h = basis s :=
    r.homologyCoordinates_classOfCoordinates _
  have graded : (ofBraid b).hasDegree (r.terminal.degree s) h := by
    apply r.homologyCoordinates_degree.mp
    rw [coordinates]
    intro a outside
    have distinct : s ≠ a := fun eq => outside (congrArg r.terminal.degree eq.symm)
    simp [basis, distinct]
  obtain ⟨z, represented, supported⟩ := graded
  have targetDegree : quantum r.terminal t = (r.terminal.degree s).2+2 := by
    change quantum r.terminal t - quantum r.terminal s = 2 at gap
    change quantum r.terminal t = quantum r.terminal s + 2
    omega
  have comparison := firstDifferential_coordinate_eq_transfer b
    (r.terminal.degree s).1 (r.terminal.degree s).2 z supported t targetDegree
  change r.homologyCoordinates (firstDifferential (Quotient.mk _ z)) t =
    (braidFilteredModel b).transferred.d (r.homologyCoordinates (Quotient.mk _ z)) t at comparison
  change firstDifferential h ≠ _
  intro vanishes
  have zeroCoordinates : r.homologyCoordinates (firstDifferential h) t = false :=
    (congrArg (fun x => r.homologyCoordinates x t) vanishes).trans
      (congrFun (ordinary_zero_coordinates r) t)
  have left := (congrArg (fun x => r.homologyCoordinates (firstDifferential x) t) represented).trans
    zeroCoordinates
  have right := congrArg (fun v => (braidFilteredModel b).transferred.d v t)
    ((congrArg r.homologyCoordinates represented).trans coordinates)
  exact Bool.false_ne_true (left.symm.trans (comparison.trans (right.trans entry)))

end Jones.Khovanov.Reduction
