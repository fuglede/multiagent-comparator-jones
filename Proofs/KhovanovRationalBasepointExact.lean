import Proofs.KhovanovRationalBarNatanExact

/-! The exact sequence of the two marked-label summands in the
unreduced rational complex. The signed Bar–Natan correction computes
its connecting map up to the factor of two in the marked basis. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalHomology (ChainMap ShortExact Complex)
open RationalFiltration (add scale zero)
open UnreducedCube (fromTruncated toTruncated rationalReducedCorrection)

variable {n : Nat} {word : BraidWord n}

/-- Include the marked-X subcomplex without normalizing its basis. -/
def basepointInclusion (word : BraidWord n) : ChainMap (reducedComplex word) (unreducedComplex word) where
  map := ReducedScalars.includeVector
  map_combine u a v := by
    funext t
    obtain ⟨t,label⟩ := t
    cases label
    · change (0 : Rat) = 0 - a * 0
      rw [Rat.mul_zero, Rat.sub_self]
    · rfl
  commute u := (ReducedScalars.include_rationalDifferential u).symm

/-- Project to the marked-1 quotient, with its degree shift. -/
def basepointQuotient (word : BraidWord n) : ChainMap (unreducedComplex word) (reducedComplex word) where
  map z t := z (t,false)
  map_combine _ _ _ := rfl
  commute z := congrArg Prod.fst (UnreducedCube.toTruncated_chain z)

/-- The marked-X subcomplex and marked-1 quotient are the two
rational reduced complexes appearing in the basepoint sequence. -/
def basepointExact (word : BraidWord n) :
    ShortExact (reducedComplex word) (unreducedComplex word) (reducedComplex word) where
  includeMap := basepointInclusion word
  quotientMap := basepointQuotient word
  include_injective := by
    intro u v same
    funext t
    exact congrFun same (t,true)
  quotient_surjective u := ⟨fromTruncated (u, zero), rfl⟩
  exact_middle z := by
    constructor
    · intro h
      refine ⟨fun t => z (t,true), ?_⟩
      funext t
      obtain ⟨t,label⟩ := t
      cases label
      · exact (congrFun h t).symm
      · rfl
    · rintro ⟨u, rfl⟩
      rfl

/-- The connecting map in the unreduced basepoint sequence is twice
the signed first correction on ordinary reduced homology. -/
theorem basepoint_connecting_eq (h : ReducedHomology word) :
    (basepointExact word).connecting h =
      (reducedComplex word).combineClasses (reducedComplex word).zeroClass (-2)
        ((modH word).homology ((exactModH word).connecting h)) := by
  refine Quotient.inductionOn h fun z => ?_
  let R := reducedComplex word
  let s := basepointExact word
  let u := fromTruncated (z.val, zero)
  have liftEq : s.quotientMap u = z.val := rfl
  obtain ⟨r, value, correction⟩ := reduced_connecting_then_reduce z
  let scaled := R.combineCycles ⟨R.zero, R.d_zero⟩ (-2) r
  have scaledValue : scaled.val = scale 2 (rationalReducedCorrection word z.val) := by
    have readR : r.val = rationalReducedCorrection word z.val := value
    funext t
    change 0 - (-2 : Rat) * r.val t = 2 * rationalReducedCorrection word z.val t
    rw [readR, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add]
  have liftDifferential : (unreducedComplex word).d u = s.includeMap scaled.val := by
    change UnreducedCube.rationalLinear word (fromTruncated (z.val, zero)) = s.includeMap scaled.val
    rw [UnreducedCube.fromTruncated_chain]
    change fromTruncated (ReducedScalars.rationalLinear word z.val,
      add (ReducedScalars.rationalLinear word zero) (rationalReducedCorrection word z.val)) = _
    have closed : ReducedScalars.rationalLinear word z.val = zero := z.property
    rw [closed, (ReducedScalars.rationalLinear word).map_zero, scaledValue]
    funext t
    obtain ⟨t,label⟩ := t
    cases label
    · rfl
    · change 2 * (0 + rationalReducedCorrection word z.val t) + (UnreducedCube.rationalUnmarkedRaise word zero) t =
        2 * rationalReducedCorrection word z.val t
      rw [(UnreducedCube.rationalUnmarkedRaise word).map_zero, Rat.zero_add]
      exact Rat.add_zero _
  change s.connecting (R.classOf z) =
    R.combineClasses R.zeroClass (-2) ((modH word).homology ((exactModH word).connecting (R.classOf z)))
  rw [correction]
  exact s.connecting_classOf z u scaled liftEq liftDifferential.symm

/-- If the signed first correction vanishes, every reduced quotient
class lifts to an unreduced homology class. -/
theorem basepoint_quotient_surjective_of_firstCorrection_zero
    (vanishes : ∀ h : ReducedHomology word, (modH word).homology ((exactModH word).connecting h) =
      (reducedComplex word).zeroClass) : Function.Surjective (basepointQuotient word).homology := by
  intro h
  apply ((basepointExact word).connecting_zero_iff h).mp
  rw [basepoint_connecting_eq, vanishes, Complex.combineClasses_zero]

end Jones.Khovanov.RationalBarNatan
