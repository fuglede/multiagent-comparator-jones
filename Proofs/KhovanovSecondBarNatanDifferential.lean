import Proofs.KhovanovBarNatanFirstPage
import Proofs.KhovanovHomologyQuantumParity
import Proofs.KhovanovPackedRankCertificate

/-! When the first Bar–Natan differential vanishes, a second differential
is obtained by lifting its first correction through the ordinary differential. -/

namespace Jones.Khovanov.BarNatanConjugation

open ConcreteCube Linearization Pivot Reduction

variable {n : Nat} {word : BraidWord n}

private abbrev ordinary (word : BraidWord n) := LinearizedCube.complex word

/-- Every first correction of a cocycle is a boundary when the first
differential on ordinary homology vanishes. -/
theorem exists_correction_preimage
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    (z : (ordinary word).Cycle) : ∃ w, (ordinary word).d w = correction z.val := by
  have zero := vanishes (Quotient.mk _ z)
  let corrected : (ordinary word).Cycle :=
    ⟨correction z.val, by rw [correction_commutes, z.property, correction_zero]⟩
  change (Quotient.mk _ corrected : (ordinary word).Homology) = (ordinary word).zeroClass at zero
  obtain ⟨w, boundary⟩ := Quotient.exact zero
  change (ordinary word).d w = add (correction z.val) Pivot.zero at boundary
  exact ⟨w, by simpa only [add_zero] using boundary⟩

theorem correction_preimage_closed {z w : Vector (State word)} (lift : (ordinary word).d w = correction z) :
    (ordinary word).d (correction w) = zero := by
  rw [correction_commutes, lift, correction_square]

private noncomputable def correctionPreimage
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    (z : (ordinary word).Cycle) : Vector (State word) :=
  Classical.choose (exists_correction_preimage vanishes z)

private theorem correctionPreimage_correct
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    (z : (ordinary word).Cycle) : (ordinary word).d (correctionPreimage vanishes z) = correction z.val :=
  Classical.choose_spec (exists_correction_preimage vanishes z)

private theorem second_representatives_homologous
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    {u v : (ordinary word).Cycle} {w x : Vector (State word)}
    (homologous : (ordinary word).homologous u v)
    (uLift : (ordinary word).d w = correction u.val) (vLift : (ordinary word).d x = correction v.val) :
    (ordinary word).homologous ⟨correction w, correction_preimage_closed uLift⟩
      ⟨correction x, correction_preimage_closed vLift⟩ := by
  obtain ⟨a, boundary⟩ := homologous
  have corrected : (ordinary word).d (correction a) = add (correction u.val) (correction v.val) := by
    rw [correction_commutes, boundary, correction_add]
  let difference : (ordinary word).Cycle := ⟨add (add w x) (correction a), by
    rw [Complex.map_add, Complex.map_add, uLift, vLift, corrected, add_self]⟩
  obtain ⟨preimage, exactBoundary⟩ := exists_correction_preimage vanishes difference
  change (ordinary word).d preimage = correction (add (add w x) (correction a)) at exactBoundary
  rw [correction_add, correction_add, correction_square, add_zero] at exactBoundary
  exact ⟨preimage, exactBoundary⟩

/-- The quantum-rise-four Bar–Natan differential, defined when the
quantum-rise-two differential on ordinary homology vanishes everywhere. -/
noncomputable def secondDifferential
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass) :
    (ordinary word).Homology → (ordinary word).Homology :=
  Quotient.lift (fun z => Quotient.mk _
    ⟨correction (correctionPreimage vanishes z), correction_preimage_closed (correctionPreimage_correct vanishes z)⟩)
    (fun u v boundary => Quotient.sound (second_representatives_homologous vanishes boundary
      (correctionPreimage_correct vanishes u) (correctionPreimage_correct vanishes v)))

/-- Any preimage of the first correction computes the second differential. -/
theorem secondDifferential_of_lift
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    (z : (ordinary word).Cycle) (w : Vector (State word)) (lift : (ordinary word).d w = correction z.val) :
    secondDifferential vanishes (Quotient.mk _ z) = Quotient.mk _ ⟨correction w, correction_preimage_closed lift⟩ := by
  apply Quotient.sound
  exact second_representatives_homologous vanishes ⟨zero, by simp only [Complex.map_zero, add_self]⟩
    (correctionPreimage_correct vanishes z) lift

theorem secondDifferential_zero
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass) :
    secondDifferential vanishes (ordinary word).zeroClass = (ordinary word).zeroClass := by
  let z : (ordinary word).Cycle := ⟨zero, (ordinary word).map_zero⟩
  refine (secondDifferential_of_lift vanishes z zero (by
    change (ordinary word).d zero = correction zero
    rw [Complex.map_zero, correction_zero])).trans ?_
  exact congrArg (Quotient.mk _) (Subtype.ext correction_zero)

theorem secondDifferential_add
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    (u v : (ordinary word).Homology) :
    secondDifferential vanishes ((ordinary word).addClasses u v) =
      (ordinary word).addClasses (secondDifferential vanishes u) (secondDifferential vanishes v) := by
  refine Quotient.inductionOn₂ u v (fun a b => ?_)
  obtain ⟨uLift, hu⟩ := exists_correction_preimage vanishes a
  obtain ⟨vLift, hv⟩ := exists_correction_preimage vanishes b
  let sumCycle := (ordinary word).addCycles a b
  have sumLift : (ordinary word).d (add uLift vLift) = correction sumCycle.val := by
    change (ordinary word).d (add uLift vLift) = correction (add a.val b.val)
    rw [Complex.map_add, hu, hv, correction_add]
  change secondDifferential vanishes (Quotient.mk _ sumCycle) =
    (ordinary word).addClasses (secondDifferential vanishes (Quotient.mk _ a)) (secondDifferential vanishes (Quotient.mk _ b))
  rw [secondDifferential_of_lift vanishes a uLift hu, secondDifferential_of_lift vanishes b vLift hv,
    secondDifferential_of_lift vanishes sumCycle (add uLift vLift) sumLift]
  exact congrArg (Quotient.mk _) (Subtype.ext (correction_add uLift vLift))

theorem secondDifferential_square
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    (h : (ordinary word).Homology) :
    secondDifferential vanishes (secondDifferential vanishes h) = (ordinary word).zeroClass := by
  refine Quotient.inductionOn h (fun z => ?_)
  rw [secondDifferential_of_lift vanishes z (correctionPreimage vanishes z) (correctionPreimage_correct vanishes z)]
  let next : (ordinary word).Cycle :=
    ⟨correction (correctionPreimage vanishes z), correction_preimage_closed (correctionPreimage_correct vanishes z)⟩
  have liftZero : (ordinary word).d zero = correction next.val := by
    change (ordinary word).d zero = correction (correction (correctionPreimage vanishes z))
    rw [Complex.map_zero, correction_square]
  rw [secondDifferential_of_lift vanishes next zero liftZero]
  exact congrArg (Quotient.mk _) (Subtype.ext correction_zero)

private def degreePart (degree : Int × Int) (v : Vector (State word)) : Vector (State word) :=
  fun t => if t.bidegree = degree then v t else false

private theorem degreePart_supported (degree : Int × Int) (v : Vector (State word)) :
    supportedIn State.bidegree degree (degreePart degree v) :=
  fun _ outside => ite_eq_right outside

private theorem degreePart_eq_of_supported {degree : Int × Int} {v : Vector (State word)}
    (support : supportedIn State.bidegree degree v) : degreePart degree v = v := by
  funext t
  by_cases same : t.bidegree = degree
  · exact ite_eq_left same
  · exact (ite_eq_right same).trans (support t same).symm

private theorem differential_degreePart (degree : Int × Int) (v : Vector (State word)) :
    (ordinary word).d (degreePart degree v) = degreePart (degree.1+1, degree.2) ((ordinary word).d v) := by
  funext t
  by_cases same : t.bidegree = (degree.1+1, degree.2)
  · change (ordinary word).d (degreePart degree v) t = if t.bidegree = (degree.1+1, degree.2) then (ordinary word).d v t else false
    rw [ite_eq_left same, FiniteComplex.differential_columns (states word) (states_nodup word) mem_states,
      FiniteComplex.differential_columns (states word) (states_nodup word) mem_states]
    apply sum_congr
    intro s _
    by_cases inDegree : s.bidegree = degree
    · simp [degreePart, inDegree]
    · have wrong : t.bidegree ≠ (s.bidegree.1+1,s.bidegree.2) := by
        intro atTarget
        apply inDegree
        have eq := atTarget.symm.trans same
        have first := congrArg (fun p : Int × Int => p.1) eq
        change s.bidegree.1 + 1 = degree.1 + 1 at first
        have second := congrArg (fun p : Int × Int => p.2) eq
        exact Prod.ext (by omega) second
      have basisSupported : supportedIn State.bidegree s.bidegree (basis s) := by
        intro x outside
        exact decide_eq_false (fun equal : s = x => outside (equal ▸ rfl))
      rw [LinearizedCube.complex_bidegree basisSupported t wrong, Bool.and_false, Bool.and_false]
  · exact (LinearizedCube.complex_bidegree (degreePart_supported degree v) t same).trans (ite_eq_right same).symm

/-- A homogeneous cycle admits a preimage of its first correction in
the same homological degree and two quantum degrees higher. -/
theorem exists_homogeneous_correction_preimage
    (vanishes : ∀ h : (ordinary word).Homology, firstDifferential h = (ordinary word).zeroClass)
    (degree : Int × Int) (z : (ordinary word).Cycle) (support : supportedIn State.bidegree degree z.val) :
    ∃ w, supportedIn State.bidegree (degree.1, degree.2+2) w ∧ (ordinary word).d w = correction z.val := by
  obtain ⟨w, lift⟩ := exists_correction_preimage vanishes z
  refine ⟨degreePart (degree.1, degree.2+2) w, degreePart_supported _ _, ?_⟩
  rw [differential_degreePart, lift]
  exact degreePart_eq_of_supported (BarNatanConcreteSaddles.correction_supported support)

/-- The second differential raises homological degree by one and quantum
degree by four. -/
theorem secondDifferential_degree (b : Braid) (p q : Int)
    (vanishes : ∀ h : (ordinary b.word).Homology, firstDifferential h = (ordinary b.word).zeroClass)
    {h : (ordinary b.word).Homology} (degree : (ofBraid b).hasDegree (p,q) h) :
    (ofBraid b).hasDegree (p+1,q+4) (secondDifferential vanishes h) := by
  obtain ⟨z, rfl, support⟩ := degree
  obtain ⟨w, graded, lift⟩ := exists_homogeneous_correction_preimage vanishes (p,q) z support
  refine ⟨⟨correction w, correction_preimage_closed lift⟩, (secondDifferential_of_lift vanishes z w lift).symm, ?_⟩
  have image := BarNatanConcreteSaddles.correction_supported graded
  have eq : (p+1,q+2+2) = (p+1,q+4) := Prod.ext rfl (by omega)
  exact eq ▸ image

end Jones.Khovanov.BarNatanConjugation

namespace Jones.Khovanov.Reduction

open ConcreteCube Linearization Pivot BarNatanConjugation

private abbrev quantum (c : FiniteComplex) (s : c.Index) : Int := (c.degree s).2

theorem NormalForm.classOfBasis_hasDegree {c : FiniteComplex} (r : NormalForm c) (s : r.terminal.Index) :
    c.hasDegree (r.terminal.degree s) (r.classOfCoordinates (basis s)) := by
  apply r.homologyCoordinates_degree.mp
  rw [r.homologyCoordinates_classOfCoordinates]
  intro a outside
  exact decide_eq_false (fun eq : s = a => outside (eq ▸ rfl))

/-- Once the first differential is zero, every transferred term raises
the filtration by at least four on a knot. -/
theorem transferred_raises_four_of_first_zero (b : Braid) (knot : IsKnot b)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass) :
    RaisesFiltration (quantum (braidNormalForm b).terminal) 4 (braidFilteredModel b).transferred := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  have even (t : c.Index) : quantum c t % 2 = 0 :=
    homology_degree_quantum_even b knot (g := c.degree t) (List.mem_map_of_mem (c.complete t))
  intro q v support t below
  change m.transferred.d v t = false
  rw [FiniteComplex.differential_columns c.nodes c.nodup c.complete, ← sum_false c.nodes]
  apply sum_congr
  intro s _
  cases bit : v s with
  | false => rfl
  | true =>
    change (true && m.transferred.d (basis s) t) = false
    rw [Bool.true_and]
    apply Bool.eq_false_iff.mpr
    intro entry
    have sourceBound : q ≤ quantum c s :=
      Int.le_of_not_gt (fun low => Bool.false_ne_true ((support s low).symm.trans bit))
    have minGap : 2 ≤ quantum c t - quantum c s := gap_nonzero m.raises entry
    have notTwo : quantum c t - quantum c s ≠ 2 := fun exactTwo =>
      (firstDifferential_nonzero_of_transferred_gap_two b entry exactTwo) (vanishes _)
    have sEven := even s
    have tEven := even t
    change quantum c t < q + 4 at below
    omega

/-- On a first-corrected homogeneous cycle, the second differential
agrees in quantum degree four with the transferred filtered map. -/
theorem secondDifferential_coordinate_eq_transfer (b : Braid) (knot : IsKnot b) (p q : Int)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    (z : (ofBraid b).differential.Cycle) (graded : supportedIn (ofBraid b).degree (p,q) z.val)
    (target : (braidNormalForm b).terminal.Index) (targetDegree : quantum (braidNormalForm b).terminal target = q+4) :
    (braidNormalForm b).homologyCoordinates (secondDifferential vanishes (Quotient.mk _ z)) target =
      (braidFilteredModel b).transferred.d ((braidNormalForm b).homologyCoordinates (Quotient.mk _ z)) target := by
  let c := ofBraid b
  let r := braidNormalForm b
  let m := braidFilteredModel b
  let coords := r.homologyCoordinates (Quotient.mk _ z)
  let value : Vector (State b.word) := z.val
  let d := LinearizedCube.complex b.word
  obtain ⟨w, wGraded, lifted⟩ := exists_homogeneous_correction_preimage vanishes (p,q) z graded
  let corrected : c.differential.Cycle := ⟨correction w, correction_preimage_closed lifted⟩
  have correctedAbove : Above (quantum c) (q+4) corrected.val := by
    have support := BarNatanConcreteSaddles.correction_supported wGraded
    intro s lower
    apply support s
    intro eq
    have degree := congrArg (fun x : Int × Int => x.2) eq
    change s.bidegree.2 < q+4 at lower
    change s.bidegree.2 = q+2+2 at degree
    omega
  have zAbove : Above (quantum c) q z.val :=
    fun s lower => graded s (fun eq => Int.ne_of_lt lower (congrArg Prod.snd eq))
  have wAbove : Above (quantum c) (q+2) w :=
    fun s lower => wGraded s (fun eq => Int.ne_of_lt lower (congrArg Prod.snd eq))
  have coordGraded : supportedIn r.terminal.degree (p,q) coords :=
    r.homologyCoordinates_degree.mpr ⟨z, rfl, graded⟩
  have higher : Above (quantum r.terminal) (q+1) (add (m.lowerVector (add z.val w)) coords) := by
    intro s below
    have wLow : quantum (braidNormalForm b).terminal s < q+2 := by
      change quantum (braidNormalForm b).terminal s < q+1 at below
      omega
    have wZero := m.lower_above wAbove s wLow
    have lowers := congrFun (m.lower_add z.val w) s
    change (m.lowerVector (add z.val w) s ^^ coords s) = false
    rw [lowers]
    change ((m.lowerVector z.val s ^^ m.lowerVector w s) ^^ coords s) = false
    rw [wZero, Bool.xor_false]
    by_cases exactDegree : quantum r.terminal s = q
    · rw [braidFilteredModel_lower_leading b z zAbove s exactDegree, Bool.xor_self]
    · have low : quantum r.terminal s < q := by omega
      rw [m.lower_above zAbove s low, coordGraded s (fun eq => exactDegree (congrArg Prod.snd eq))]
      rfl
  have transferredEqual : m.transferred.d (m.lowerVector (add z.val w)) target = m.transferred.d coords target := by
    have below : quantum r.terminal target < (q+1)+4 := by
      change quantum r.terminal target = q+4 at targetDegree
      omega
    have zero := transferred_raises_four_of_first_zero b knot vanishes higher target below
    rw [m.transferred.map_add] at zero
    change (m.transferred.d (m.lowerVector (add z.val w)) target ^^ m.transferred.d coords target) = false at zero
    cases a : m.transferred.d (m.lowerVector (add z.val w)) target <;>
      cases b : m.transferred.d coords target <;> simp_all
  have monomialImage : (monomialComplex b.word).d (add value w) = corrected.val := by
    rw [(monomialComplex b.word).map_add, monomial_eq_ordinary_add_correction value, monomial_eq_ordinary_add_correction w]
    change add (add (d.d value) (correction value)) (add (d.d w) (correction w)) = correction w
    rw [show d.d value = zero from z.property, lifted, zero_add, ← add_assoc, add_self, zero_add]
  have second := secondDifferential_of_lift vanishes z w lifted
  change secondDifferential vanishes (Quotient.mk _ z) = Quotient.mk _ corrected at second
  calc
    _ = r.homologyCoordinates (Quotient.mk _ corrected) target := congrArg (fun h => r.homologyCoordinates h target) second
    _ = m.lowerVector corrected.val target :=
      (braidFilteredModel_lower_leading b corrected correctedAbove target targetDegree).symm
    _ = m.transferred.d (m.lowerVector (add z.val w)) target :=
      congrFun ((congrArg m.lowerVector monomialImage.symm).trans (m.lower_chain _)) target
    _ = _ := transferredEqual

/-- An entry of quantum increase four detects a nonzero second
differential whenever the first one vanishes. -/
theorem secondDifferential_nonzero_of_transferred_gap_four (b : Braid) (knot : IsKnot b)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    {s t : (braidNormalForm b).terminal.Index}
    (entry : (braidFilteredModel b).transferred.d (basis s) t = true)
    (gap : quantum (braidNormalForm b).terminal t - quantum (braidNormalForm b).terminal s = 4) :
    secondDifferential vanishes ((braidNormalForm b).classOfCoordinates (basis s)) ≠
      (ofBraid b).differential.zeroClass := by
  let r := braidNormalForm b
  let h := r.classOfCoordinates (basis s)
  have coords : r.homologyCoordinates h = basis s := r.homologyCoordinates_classOfCoordinates _
  have graded := r.classOfBasis_hasDegree s
  obtain ⟨z, represents, support⟩ := graded
  have targetDegree : quantum r.terminal t = (r.terminal.degree s).2+4 := by
    change quantum r.terminal t - quantum r.terminal s = 4 at gap
    change quantum r.terminal t = quantum r.terminal s + 4
    omega
  have atTarget := secondDifferential_coordinate_eq_transfer b knot (r.terminal.degree s).1
    (r.terminal.degree s).2 vanishes z support t targetDegree
  change r.homologyCoordinates (secondDifferential vanishes (Quotient.mk _ z)) t =
    (braidFilteredModel b).transferred.d (r.homologyCoordinates (Quotient.mk _ z)) t at atTarget
  rw [represents, coords, entry] at atTarget
  change secondDifferential vanishes h ≠ _
  intro no
  have same := congrArg (fun x : (ofBraid b).differential.Homology =>
    r.homologyCoordinates (secondDifferential vanishes x) t) represents
  have zero := congrArg (fun x : (ofBraid b).differential.Homology => r.homologyCoordinates x t) no
  exact Bool.false_ne_true ((congrFun r.zeroClass_coordinates t).symm.trans (zero.symm.trans (same.symm.trans atTarget)))

/-- The packed checker detects a nonzero second differential if the
first differential vanishes. -/
theorem secondDifferential_nonzero_of_checked_correction (b : Braid) (degree : Int × Int)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    (source middle target : List Nat) (dual : Nat)
    (accepted : checkSecondCorrection b degree source middle target dual = true) :
    ∃ h, (ofBraid b).hasDegree degree h ∧ secondDifferential vanishes h ≠ (ofBraid b).differential.zeroClass := by
  obtain ⟨z, support, w, _, lift, outside⟩ := checkSecondCorrection_sound b degree source middle target dual accepted
  refine ⟨Quotient.mk _ z, ⟨z,rfl,support⟩, ?_⟩
  intro trivial
  have zeroImage := (secondDifferential_of_lift vanishes z w lift).symm.trans trivial
  obtain ⟨a, boundary⟩ := Quotient.exact zeroImage
  apply outside
  change (LinearizedCube.complex b.word).d a = add (correction w) zero at boundary
  exact ⟨a, by rwa [add_zero] at boundary⟩

/-- Every nonzero second differential on a homogeneous class has
a packed certificate. -/
theorem exists_checked_correction_of_secondDifferential (b : Braid) (degree : Int × Int)
    (vanishes : ∀ h : (ofBraid b).differential.Homology, firstDifferential h = (ofBraid b).differential.zeroClass)
    {h : (ofBraid b).differential.Homology} (graded : (ofBraid b).hasDegree degree h)
    (nonzero : secondDifferential vanishes h ≠ (ofBraid b).differential.zeroClass) :
    ∃ source middle target dual, checkSecondCorrection b degree source middle target dual = true := by
  obtain ⟨z,rfl,support⟩ := graded
  obtain ⟨w, wSupport, lift⟩ := exists_homogeneous_correction_preimage vanishes degree z support
  apply exists_checkSecondCorrection b degree z support w wSupport lift
  rintro ⟨a, boundary⟩
  apply nonzero
  refine (secondDifferential_of_lift vanishes z w lift).trans ?_
  apply Quotient.sound
  exact ⟨a, boundary.trans (add_zero _).symm⟩

end Jones.Khovanov.Reduction
