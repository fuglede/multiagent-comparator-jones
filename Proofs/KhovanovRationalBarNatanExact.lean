import Proofs.KhovanovRationalBarNatanPolynomial
import Proofs.KhovanovRationalHomologyExact

/-! Multiplication by H and H² gives the homology sequences for the
actual signed reduced and unreduced braid cubes. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalHomology (Complex ChainMap ShortExact)
open RationalFiltration (Linear add sub scale zero)
open UnreducedCube (TruncatedCochain toTruncated fromTruncated)
open PolynomialCochain (zeroPolynomial differential subScaled mulH truncateOne truncateTwo)

variable {n : Nat} {word : BraidWord n}

/-- Use the polynomial H coefficients as faithful rational coordinates. -/
def polynomialComplex (word : BraidWord n) : Complex where
  Cochain := PolynomialCochain word
  Index := Nat × ConcreteCube.State word
  coeff v t := v.coeff t.1 t.2
  coeff_injective := by
    intro u v eq
    apply PolynomialCochain.ext
    funext k t
    exact congrFun eq (k,t)
  zero := zeroPolynomial word
  combine := subScaled
  coeff_zero _ := rfl
  coeff_combine _ _ _ _ := rfl
  d := differential
  d_combine := PolynomialCochain.differential_subScaled
  d_square := PolynomialCochain.differential_square

/-- Regard a square-zero rational linear map as a complex with faithful coefficients. -/
def ofLinear {α : Type} (d : Linear α) (square : ∀ v, d (d v) = zero) : Complex where
  Cochain := α → Rat
  Index := α
  coeff := id
  coeff_injective := fun _ _ h => h
  zero := zero
  combine u a v := sub u (scale a v)
  coeff_zero _ := rfl
  coeff_combine _ _ _ _ := rfl
  d := d
  d_combine u a v := by rw [d.map_sub, d.map_scale]
  d_square := square

/-- The concrete signed reduced rational braid complex. -/
def reducedComplex (word : BraidWord n) : Complex :=
  ofLinear (ReducedScalars.rationalLinear word) ReducedScalars.rationalDifferential_square

/-- The concrete signed unreduced rational braid complex. -/
def unreducedComplex (word : BraidWord n) : Complex :=
  ofLinear (UnreducedCube.rationalLinear word) UnreducedCube.rationalDifferential_square

/-- Multiplication by H as a linear chain map of the polynomial complex. -/
def multiplicationH (word : BraidWord n) : ChainMap (polynomialComplex word) (polynomialComplex word) where
  map := mulH
  map_combine u a v := by
    change mulH (subScaled u a v) = subScaled (mulH u) a (mulH v)
    apply PolynomialCochain.ext
    funext k
    cases k with
    | zero =>
      funext t
      change 0 = (0 : Rat) - a * 0
      rw [Rat.mul_zero, Rat.sub_self]
    | succ k => rfl
  commute u := (PolynomialCochain.differential_mulH u).symm

/-- Multiplication by H² as a linear chain map. -/
def multiplicationH2 (word : BraidWord n) : ChainMap (polynomialComplex word) (polynomialComplex word) where
  map u := mulH (mulH u)
  map_combine u a v := by
    change multiplicationH word (multiplicationH word ((polynomialComplex word).combine u a v)) = _
    rw [(multiplicationH word).map_combine, (multiplicationH word).map_combine]
    rfl
  commute u := by
    change multiplicationH word (multiplicationH word ((polynomialComplex word).d u)) = _
    rw [(multiplicationH word).commute, (multiplicationH word).commute]
    rfl

/-- The quotient by H projects to the constant coefficient. -/
def modH (word : BraidWord n) : ChainMap (polynomialComplex word) (reducedComplex word) where
  map := truncateOne
  map_combine _ _ _ := rfl
  commute := PolynomialCochain.truncateOne_chain

private theorem sub_scale_as_add {α : Type} (u v : α → Rat) (a : Rat) :
    sub u (scale a v) = add u (scale (-a) v) := by
  funext t
  simp [sub, add, scale, Rat.sub_eq_add_neg, Rat.neg_mul]

private theorem fromTruncated_combine (u v : TruncatedCochain word) (a : Rat) :
    fromTruncated (sub u.1 (scale a v.1), sub u.2 (scale a v.2)) = sub (fromTruncated u) (scale a (fromTruncated v)) := by
  rw [sub_scale_as_add, sub_scale_as_add, sub_scale_as_add]
  exact (UnreducedCube.fromTruncated_add u (scale (-a) v.1, scale (-a) v.2)).trans (by
    rw [UnreducedCube.fromTruncated_scale])

private theorem fromTruncated_injective : Function.Injective (fromTruncated (word := word)) := by
  intro u v eq
  have h := congrArg (toTruncated (word := word)) eq
  rwa [UnreducedCube.toTruncated_fromTruncated, UnreducedCube.toTruncated_fromTruncated] at h

private theorem fromTruncated_zero : fromTruncated ((zero, zero) : TruncatedCochain word) = zero := by
  rw [← UnreducedCube.toTruncated_zero, UnreducedCube.fromTruncated_toTruncated]

/-- The quotient by H² uses the checked linear change of basis to the
unreduced rational braid cube. -/
def modH2 (word : BraidWord n) : ChainMap (polynomialComplex word) (unreducedComplex word) where
  map v := fromTruncated (truncateTwo v)
  map_combine u a v := fromTruncated_combine (truncateTwo u) (truncateTwo v) a
  commute := PolynomialCochain.truncateTwo_unreduced_chain

/-- The polynomial cube, multiplication by H, and the reduced cube
form a short exact sequence on cochains. -/
def exactModH (word : BraidWord n) : ShortExact (polynomialComplex word) (polynomialComplex word) (reducedComplex word) where
  includeMap := multiplicationH word
  quotientMap := modH word
  include_injective := PolynomialCochain.mulH_injective
  quotient_surjective := PolynomialCochain.truncateOne_surjective
  exact_middle := PolynomialCochain.truncateOne_zero_iff

/-- The analogous short exact sequence for H² uses the unreduced cube. -/
def exactModH2 (word : BraidWord n) : ShortExact (polynomialComplex word) (polynomialComplex word) (unreducedComplex word) where
  includeMap := multiplicationH2 word
  quotientMap := modH2 word
  include_injective := fun _ _ eq => PolynomialCochain.mulH_injective (PolynomialCochain.mulH_injective eq)
  quotient_surjective := by
    intro v
    change RationalFiltration.Cochain (UnreducedCube.State word) at v
    obtain ⟨p, hp⟩ := PolynomialCochain.truncateTwo_surjective (toTruncated v)
    refine ⟨p, ?_⟩
    change fromTruncated (truncateTwo p) = v
    rw [hp, UnreducedCube.fromTruncated_toTruncated]
  exact_middle p := by
    change PolynomialCochain word at p
    change fromTruncated (truncateTwo p) = zero ↔ ∃ w, mulH (mulH w) = p
    rw [← PolynomialCochain.truncateTwo_zero_iff]
    constructor
    · intro h
      apply fromTruncated_injective
      rw [h, fromTruncated_zero]
    · intro h
      rw [h, fromTruncated_zero]

abbrev PolynomialHomology (word : BraidWord n) := (polynomialComplex word).Homology
abbrev ReducedHomology (word : BraidWord n) := (reducedComplex word).Homology
abbrev UnreducedHomology (word : BraidWord n) := (unreducedComplex word).Homology

/-- The image of reduction modulo H consists of the reduced homology
classes whose connecting class vanishes. -/
theorem reduced_connecting_zero_iff (h : ReducedHomology word) :
    (exactModH word).connecting h = (polynomialComplex word).zeroClass ↔
      ∃ g, (modH word).homology g = h := (exactModH word).connecting_zero_iff h

/-- The corresponding statement for reduction modulo H². -/
theorem unreduced_connecting_zero_iff (h : UnreducedHomology word) :
    (exactModH2 word).connecting h = (polynomialComplex word).zeroClass ↔
      ∃ g, (modH2 word).homology g = h := (exactModH2 word).connecting_zero_iff h

/-- The first connecting class is represented by the constant lift of
the signed rational Bar–Natan correction. -/
theorem reduced_connecting_representative (z : (reducedComplex word).Cycle) :
    ∃ u : (polynomialComplex word).Cycle,
      (exactModH word).connecting ((reducedComplex word).classOf z) = (polynomialComplex word).classOf u ∧
      u.val = PolynomialCochain.liftOne (UnreducedCube.rationalReducedCorrection word z.val) := by
  let x := PolynomialCochain.liftOne z.val
  obtain ⟨u, image, connection⟩ := (exactModH word).connecting_of_lift z x rfl
  change mulH (u.val : PolynomialCochain word) = differential x at image
  have actual := PolynomialCochain.differential_liftOne_cycle z.val z.property
  exact ⟨u, connection, PolynomialCochain.mulH_injective (image.trans actual)⟩

/-- The connecting map for H followed by specialization at H = 0
recovers the signed first Bar–Natan correction on reduced homology. -/
theorem reduced_connecting_then_reduce (z : (reducedComplex word).Cycle) :
    ∃ r : (reducedComplex word).Cycle,
      r.val = UnreducedCube.rationalReducedCorrection word z.val ∧
      (modH word).homology ((exactModH word).connecting ((reducedComplex word).classOf z)) =
        (reducedComplex word).classOf r := by
  obtain ⟨u, cls, value⟩ := reduced_connecting_representative z
  refine ⟨(modH word).cycle u, ?_, ?_⟩
  · change truncateOne (u.val : PolynomialCochain word) = _
    rw [value]
    rfl
  · rw [cls, (modH word).homology_classOf]

/-- For H², the connecting class is the constant lift of the signed
correction of the H coefficient in the unreduced comparison. -/
theorem unreduced_connecting_representative (z : (unreducedComplex word).Cycle) :
    ∃ u : (polynomialComplex word).Cycle,
      (exactModH2 word).connecting ((unreducedComplex word).classOf z) = (polynomialComplex word).classOf u ∧
      u.val = PolynomialCochain.liftOne
        (UnreducedCube.rationalReducedCorrection word (toTruncated z.val).2) := by
  let truncated := toTruncated z.val
  let x := PolynomialCochain.liftTwo truncated
  have lifts : (modH2 word) x = z.val := UnreducedCube.fromTruncated_toTruncated z.val
  obtain ⟨u, image, connection⟩ := (exactModH2 word).connecting_of_lift z x lifts
  have truncatedClosed : UnreducedCube.truncatedDifferential word truncated = (zero, zero) := by
    change UnreducedCube.truncatedDifferential word (toTruncated z.val) = (zero, zero)
    have closed : UnreducedCube.rationalLinear word z.val = zero := z.property
    exact (UnreducedCube.toTruncated_chain (word := word) z.val).symm.trans
      ((congrArg toTruncated closed).trans UnreducedCube.toTruncated_zero)
  change mulH (mulH (u.val : PolynomialCochain word)) = differential x at image
  have actual := PolynomialCochain.differential_liftTwo_cycle truncated truncatedClosed
  exact ⟨u, connection, PolynomialCochain.mulH_injective (PolynomialCochain.mulH_injective (image.trans actual))⟩

/-- The connecting map for H has bidegree (1,2) on homogeneous
representatives. -/
theorem reduced_connecting_supported {degree : Int × Int} (z : (reducedComplex word).Cycle)
    (support : ∀ t : ConcreteCube.State word, t.bidegree ≠ degree → z.val t = 0) :
    ∃ u : (polynomialComplex word).Cycle, (exactModH word).connecting ((reducedComplex word).classOf z) =
      (polynomialComplex word).classOf u ∧
      PolynomialCochain.SupportedIn (degree.1 + 1, degree.2 + 2) u.val := by
  let x := PolynomialCochain.liftOne z.val
  obtain ⟨u, image, connection⟩ := (exactModH word).connecting_of_lift z x rfl
  have dSupport := PolynomialCochain.differential_supported (PolynomialCochain.liftOne_supported support)
  change mulH (u.val : PolynomialCochain word) = differential x at image
  have supportH : (mulH (u.val : PolynomialCochain word)).SupportedIn (degree.1 + 1, degree.2) := by
    rw [image]
    exact dSupport
  exact ⟨u, connection, PolynomialCochain.supported_of_mulH supportH⟩

/-- With the unreduced quantum normalization, the connecting map for
H² has bidegree (1,3) on homogeneous representatives. -/
theorem unreduced_connecting_supported {degree : Int × Int} (z : (unreducedComplex word).Cycle)
    (support : ∀ t : UnreducedCube.State word, UnreducedCube.bidegree t ≠ degree → z.val t = 0) :
    ∃ u : (polynomialComplex word).Cycle, (exactModH2 word).connecting ((unreducedComplex word).classOf z) =
      (polynomialComplex word).classOf u ∧
      PolynomialCochain.SupportedIn (degree.1 + 1, degree.2 + 3) u.val := by
  let x := PolynomialCochain.liftTwo (toTruncated z.val)
  have lifts : (modH2 word) x = z.val := UnreducedCube.fromTruncated_toTruncated z.val
  obtain ⟨u, image, connection⟩ := (exactModH2 word).connecting_of_lift z x lifts
  have dSupport := PolynomialCochain.differential_supported
    (PolynomialCochain.liftTwo_truncated_supported (UnreducedCube.toTruncated_supported support))
  change mulH (mulH (u.val : PolynomialCochain word)) = differential x at image
  have supportH2 : (mulH (mulH (u.val : PolynomialCochain word))).SupportedIn (degree.1 + 1, degree.2 - 1) := by
    rw [image]
    exact dSupport
  have supportU := PolynomialCochain.supported_of_mulH (PolynomialCochain.supported_of_mulH supportH2)
  have shift : (degree.1 + 1, degree.2 - 1 + 2 + 2) = (degree.1 + 1, degree.2 + 3) := Prod.ext rfl (by omega)
  rw [shift] at supportU
  exact ⟨u, connection, supportU⟩

end Jones.Khovanov.RationalBarNatan
