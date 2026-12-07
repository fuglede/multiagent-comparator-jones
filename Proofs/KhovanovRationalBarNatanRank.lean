import Proofs.KhovanovRationalBarNatanExact
import Proofs.KhovanovRationalHomologySplit
import Proofs.KhovanovTangleModuleCone

/-! A cyclic decomposition of polynomial Bar–Natan homology determines
the dimensions of the concrete reduced and unreduced rational homologies. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalHomology (Complex ShortExact LinearCoordinates)
open TangleModule (Element ConeSlot ConeCycle ConeRelated TorsionSlot coneCoordinates
  coneRepresentative coneRank mulHPow)

variable {n m : Nat} {word : BraidWord n} {powers : Fin m → Nat}

/-- A rational linear identification of polynomial homology with one free
summand and the given H-power cyclic summands, intertwining multiplication by H. -/
structure CyclicHomologyComparison (word : BraidWord n) (powers : Fin m → Nat) where
  read : PolynomialHomology word → Element powers
  injective : Function.Injective read
  surjective : Function.Surjective read
  read_combine : ∀ u a v, read ((polynomialComplex word).combineClasses u a v) =
    TangleModule.subScaled (read u) a (read v)
  read_mulH : ∀ u, read ((multiplicationH word).homology u) = TangleModule.mulH (read u)

namespace CyclicHomologyComparison

variable (comparison : CyclicHomologyComparison word powers)

theorem read_zero : comparison.read (polynomialComplex word).zeroClass = 0 := by
  have zero := comparison.read_combine (polynomialComplex word).zeroClass 1 (polynomialComplex word).zeroClass
  simpa only [Complex.combineClasses_zero, TangleModule.subScaled_self] using zero

private def lowCoordinates {d : Nat} (u : Element powers) : Fin d ⊕ TorsionSlot powers d → Rat
  | .inl k => u.coeff (.inl k)
  | .inr ⟨i,k⟩ => u.coeff (.inr (i,k))

private def kernelCoordinates {d : Nat} (u : Element powers) : TorsionSlot powers d → Rat
  | ⟨i,k⟩ => u.coeff (.inr (i, powers i - d + k))

private theorem lowCoordinates_eq_iff {d : Nat} (u v : Element powers) :
    lowCoordinates (d := d) u = lowCoordinates v ↔ ∃ w, mulHPow d w = TangleModule.subScaled u 1 v := by
  let zu : ConeCycle powers d := (⟨0, by ext t; cases t <;> simp [mulHPow]⟩, u)
  let zv : ConeCycle powers d := (zu.1, v)
  have coordinates : coneCoordinates zu = coneCoordinates zv ↔ lowCoordinates (d := d) u = lowCoordinates v := by
    constructor
    · intro same
      funext s
      rcases s with k | ⟨i,k⟩
      · exact congrFun same (.free k)
      · exact congrFun same (.torsion ⟨i,k⟩)
    · intro same
      funext s
      rcases s with k | j | ⟨i,k⟩
      · exact congrFun same (.inl k)
      · rfl
      · exact congrFun same (.inr ⟨i,k⟩)
  rw [← coordinates, ← TangleModule.coneRelated_iff_coordinates_eq]
  change zu.1 = zu.1 ∧ _ ↔ _
  exact ⟨And.right, fun image => ⟨rfl, image⟩⟩

private theorem kernelCoordinates_injective {d : Nat} (u v : {z : Element powers // mulHPow d z = 0})
    (same : kernelCoordinates (d := d) u.val = kernelCoordinates v.val) : u = v := by
  let zu : ConeCycle powers d := (u, 0)
  let zv : ConeCycle powers d := (v, 0)
  have coordinates : coneCoordinates zu = coneCoordinates zv := by
    funext s
    rcases s with k | ⟨i,k⟩ | j
    · rfl
    · exact congrFun same ⟨i,k⟩
    · rfl
  exact ((TangleModule.coneRelated_iff_coordinates_eq zu zv).mpr coordinates).1

variable {C : Complex} {d : Nat}
variable (s : ShortExact (polynomialComplex word) (polynomialComplex word) C)
variable (commutes : ∀ u, comparison.read (s.includeMap.homology u) = mulHPow d (comparison.read u))

include commutes

private theorem sameLowCoordinates (u v : PolynomialHomology word) :
    lowCoordinates (d := d) (comparison.read u) = lowCoordinates (comparison.read v) ↔
      s.cokernelClass u = s.cokernelClass v := by
  rw [lowCoordinates_eq_iff, s.cokernelClass_eq_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := comparison.surjective w
    refine ⟨z, comparison.injective ?_⟩
    rw [commutes, hw, comparison.read_combine]
  · rintro ⟨z, hz⟩
    exact ⟨comparison.read z, by rw [← commutes, hz, comparison.read_combine]⟩

private def cokernelCoordinates :
    LinearCoordinates s.Cokernel (Fin d ⊕ TorsionSlot powers d) s.combineCokernel where
  read := Quotient.lift (fun u => lowCoordinates (comparison.read u))
    (fun u v h => (comparison.sameLowCoordinates s commutes u v).mpr (Quotient.sound h))
  injective := by
    intro u v
    refine Quotient.inductionOn₂ u v fun x y h => ?_
    exact (comparison.sameLowCoordinates s commutes x y).mp h
  surjective f := by
    let representative := coneRepresentative (powers := powers) (d := d) fun
      | .free k => f (.inl k)
      | .torsion j => f (.inr j)
      | .kernel _ => 0
    obtain ⟨u, hu⟩ := comparison.surjective representative.2
    refine ⟨s.cokernelClass u, ?_⟩
    change lowCoordinates (comparison.read u) = f
    rw [hu]
    funext j
    have readRep : coneCoordinates representative = _ := TangleModule.coneCoordinates_representative _
    rcases j with k | ⟨i,k⟩
    · exact congrFun readRep (.free k)
    · exact congrFun readRep (.torsion ⟨i,k⟩)
  read_combine u a v j := by
    refine Quotient.inductionOn₂ u v fun x y => ?_
    change lowCoordinates (comparison.read ((polynomialComplex word).combineClasses x a y)) j = _
    rw [comparison.read_combine]
    rcases j with k | ⟨i,k⟩ <;> rfl

private theorem kernelRead_closed (u : s.Kernel) : mulHPow d (comparison.read u.val) = 0 := by
  rw [← commutes, u.property, comparison.read_zero]

private def includedKernelCoordinates :
    LinearCoordinates s.Kernel (TorsionSlot powers d) s.combineKernel where
  read u := kernelCoordinates (comparison.read u.val)
  injective := by
    intro u v h
    apply Subtype.ext
    apply comparison.injective
    exact congrArg Subtype.val
      (kernelCoordinates_injective ⟨comparison.read u.val, comparison.kernelRead_closed s commutes u⟩
        ⟨comparison.read v.val, comparison.kernelRead_closed s commutes v⟩ h)
  surjective f := by
    let representative := coneRepresentative (powers := powers) (d := d) fun
      | .kernel j => f j
      | .free _ | .torsion _ => 0
    obtain ⟨u, hu⟩ := comparison.surjective representative.1.val
    have closed : s.includeMap.homology u = (polynomialComplex word).zeroClass := by
      apply comparison.injective
      rw [comparison.read_zero, commutes, hu]
      exact representative.1.property
    refine ⟨⟨u, closed⟩, ?_⟩
    change kernelCoordinates (comparison.read u) = f
    rw [hu]
    funext j
    have readRep : coneCoordinates representative = _ := TangleModule.coneCoordinates_representative _
    obtain ⟨i,k⟩ := j
    exact congrFun readRep (.kernel ⟨i,k⟩)
  read_combine u a v j := by
    change kernelCoordinates (comparison.read ((polynomialComplex word).combineClasses u.val a v.val)) j = _
    rw [comparison.read_combine]
    obtain ⟨i,k⟩ := j
    rfl

omit commutes

private def splitIndex : ConeSlot powers d → (Fin d ⊕ TorsionSlot powers d) ⊕ TorsionSlot powers d
  | .free k => .inl (.inl k)
  | .torsion j => .inl (.inr j)
  | .kernel j => .inr j

private theorem splitIndex_bijective :
    Function.Injective (splitIndex (powers := powers) (d := d)) ∧ Function.Surjective (splitIndex (powers := powers) (d := d)) := by
  let inverse : (Fin d ⊕ TorsionSlot powers d) ⊕ TorsionSlot powers d → ConeSlot powers d
    | .inl (.inl k) => .free k
    | .inl (.inr j) => .torsion j
    | .inr j => .kernel j
  have left (i : ConeSlot powers d) : inverse (splitIndex i) = i := by cases i <;> rfl
  constructor
  · intro i j h
    exact (left i).symm.trans ((congrArg inverse h).trans (left j))
  · intro i
    refine ⟨inverse i, ?_⟩
    rcases i with (k | j) | j <;> rfl

include commutes

private theorem coordinatesOfExact :
    Nonempty (LinearCoordinates C.Homology (Fin (coneRank powers d)) C.combineClasses) := by
  obtain ⟨coordinates⟩ := ShortExact.finiteCoordinates s (comparison.cokernelCoordinates s commutes)
    (comparison.includedKernelCoordinates s commutes) (TangleModule.torsionSlots powers d)
    (TangleModule.torsionSlots_nodup d) (TangleModule.torsionSlots_mem d)
  let slots := coordinates.reindex splitIndex splitIndex_bijective
  exact ⟨slots.reindex (TangleModule.coneSlotAt powers d) (TangleModule.coneSlotAt_bijective powers d)⟩

omit commutes

include comparison

/-- Assuming the cyclic decomposition, reduced rational braid homology has
one coordinate for the free summand and two for each positive torsion exponent. -/
theorem reducedCoordinates :
    Nonempty (LinearCoordinates (ReducedHomology word) (Fin (coneRank powers 1))
      (reducedComplex word).combineClasses) :=
  comparison.coordinatesOfExact (exactModH word) (fun u =>
    (comparison.read_mulH u).trans (TangleModule.mulHPow_one _).symm)

/-- Reduction of the connecting class can detect only cyclic summands of exponent one. -/
theorem reducedCorrection_zero_iff (h : ReducedHomology word) :
    (modH word).homology ((exactModH word).connecting h) = (reducedComplex word).zeroClass ↔
      ∀ i : Fin m, powers i = 1 →
        (comparison.read ((exactModH word).connecting h)).coeff (.inr (i, 0)) = 0 := by
  let s := exactModH word
  let x := s.connecting h
  have closed : mulHPow 1 (comparison.read x) = 0 := by
    rw [TangleModule.mulHPow_one, ← comparison.read_mulH, ← comparison.read_zero]
    apply congrArg comparison.read
    exact (s.includeHomology_zero_iff x).mpr ⟨h, rfl⟩
  change s.quotientMap.homology x = (reducedComplex word).zeroClass ↔ _
  rw [s.quotientHomology_zero_iff]
  have atImage : (∃ g, s.includeMap.homology g = x) ↔ ∃ z, mulHPow 1 z = comparison.read x := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨comparison.read g, by
        rw [TangleModule.mulHPow_one, ← comparison.read_mulH]
        exact congrArg comparison.read hg⟩
    · rintro ⟨z, hz⟩
      obtain ⟨g, rfl⟩ := comparison.surjective z
      refine ⟨g, comparison.injective ?_⟩
      rw [show s.includeMap.homology g = (multiplicationH word).homology g from rfl, comparison.read_mulH]
      rwa [TangleModule.mulHPow_one] at hz
  rw [atImage, TangleModule.mem_image_mulHPow]
  constructor
  · intro ⟨_, torsion⟩ i exponent
    exact torsion i ⟨0, by omega⟩
  · intro atOne
    have free := congrArg (fun u : Element powers => u.coeff (.inl 1)) closed
    refine ⟨fun k => ?_, fun i k => ?_⟩
    · have value : k.val = 0 := by omega
      change (comparison.read x).coeff (.inl k.val) = 0
      simpa [mulHPow, value] using free
    · have value : k.val = 0 := by omega
      have positive : 0 < powers i := by have := k.isLt; omega
      change (comparison.read x).coeff (.inr (i, k.val)) = 0
      rw [value]
      by_cases exponent : powers i = 1
      · exact atOne i exponent
      · have next := congrArg (fun u : Element powers => u.coeff (.inr (i, 1))) closed
        simpa [mulHPow, show 1 < powers i by omega] using next

/-- Under the comparison, the signed rational first correction vanishes
on reduced homology exactly when no cyclic summand has exponent one. -/
theorem reducedCorrection_vanishes_iff :
    (∀ h : ReducedHomology word, (modH word).homology ((exactModH word).connecting h) =
      (reducedComplex word).zeroClass) ↔ ∀ i : Fin m, powers i ≠ 1 := by
  constructor
  · intro vanishes i exponent
    classical
    let j : TorsionSlot powers 1 := ⟨i, ⟨0, by omega⟩⟩
    let data : ConeSlot powers 1 → Rat
      | .kernel ⟨l, _⟩ => if l = i then 1 else 0
      | .free _ | .torsion _ => 0
    let z := coneRepresentative data
    obtain ⟨u, hu⟩ := comparison.surjective z.1.val
    have closed : (exactModH word).includeMap.homology u = (polynomialComplex word).zeroClass := by
      apply comparison.injective
      change comparison.read ((multiplicationH word).homology u) = _
      rw [comparison.read_mulH, comparison.read_zero, hu, ← TangleModule.mulHPow_one]
      exact z.1.property
    obtain ⟨h, hh⟩ := ((exactModH word).includeHomology_zero_iff u).mp closed
    have atZero := (comparison.reducedCorrection_zero_iff h).mp (vanishes h) i exponent
    rw [hh, hu] at atZero
    have atOne := congrFun (TangleModule.coneCoordinates_representative data) (.kernel j)
    change z.1.val.coeff (.inr (i, powers i - 1 + 0)) = (if i = i then 1 else 0) at atOne
    have one : (1 : Rat) = 0 := by simpa [exponent, atZero] using atOne.symm
    exact (by decide : (1 : Rat) ≠ 0) one
  · intro noExponent h
    exact (comparison.reducedCorrection_zero_iff h).mpr (fun i exponent => (noExponent i exponent).elim)

omit comparison in
private theorem multiplicationH2_homology (u : PolynomialHomology word) :
    (multiplicationH2 word).homology u = (multiplicationH word).homology ((multiplicationH word).homology u) :=
  Quotient.inductionOn u fun _ => rfl

/-- Assuming the cyclic decomposition, the unreduced rational braid homology
has two free coordinates and twice the sum of the exponents truncated at two. -/
theorem unreducedCoordinates :
    Nonempty (LinearCoordinates (UnreducedHomology word) (Fin (coneRank powers 2))
      (unreducedComplex word).combineClasses) := by
  refine comparison.coordinatesOfExact (d := 2) (exactModH2 word) ?_
  intro u
  change comparison.read ((multiplicationH2 word).homology u) = _
  rw [multiplicationH2_homology, comparison.read_mulH, comparison.read_mulH, TangleModule.mulHPow_two]

/-- Every cyclic summand is assumed nonzero when counting summands. -/
theorem reducedCoordinates_of_positive (positive : ∀ i, 0 < powers i) :
    Nonempty (LinearCoordinates (ReducedHomology word) (Fin (1 + 2 * m))
      (reducedComplex word).combineClasses) := by
  rw [← TangleModule.coneRank_one positive]
  exact comparison.reducedCoordinates

/-- The unreduced rank counts each torsion exponent up to two. -/
theorem unreducedCoordinates_count :
    Nonempty (LinearCoordinates (UnreducedHomology word)
      (Fin (2 + 2 * ((List.ofFn powers).map (min 2)).sum)) (unreducedComplex word).combineClasses) := by
  rw [← TangleModule.coneRank_eq powers 2]
  exact comparison.unreducedCoordinates

/-- The concrete ranks satisfy the length-one torsion balance whenever
the indicated cyclic decomposition of the polynomial homology exists. -/
theorem specializationRankBalance (positive : ∀ i, 0 < powers i) :
    ∃ r u : Nat,
      Nonempty (LinearCoordinates (ReducedHomology word) (Fin r) (reducedComplex word).combineClasses) ∧
      Nonempty (LinearCoordinates (UnreducedHomology word) (Fin u) (unreducedComplex word).combineClasses) ∧
      u + 2 * (List.ofFn powers).count 1 = 2 * r :=
  ⟨coneRank powers 1, coneRank powers 2, comparison.reducedCoordinates, comparison.unreducedCoordinates,
    TangleModule.coneRank_two_balance positive⟩

end CyclicHomologyComparison

end Jones.Khovanov.RationalBarNatan
