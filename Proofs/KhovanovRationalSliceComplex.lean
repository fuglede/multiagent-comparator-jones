import Proofs.KhovanovRationalBarNatanSlices
import Proofs.KhovanovRationalBarNatanExact

/-! The filtration-slice presentation as a rational complex and its
chain equivalence with the concrete polynomial braid complex. -/

namespace Jones.Khovanov.RationalFiltration.FilteredSlices

open RationalHomology (Complex ChainMap)

variable {α β : Type} {weight : α → Int} {target : β → Int}

/-- A filtration-preserving square-zero map induces a differential on slices. -/
def complex (weight : α → Int) (d : Linear α) (filtered : RaisesBy weight weight 0 d)
    (square : ∀ v, d (d v) = zero) : Complex where
  Cochain := FilteredSlices weight
  Index := Int × α
  coeff v t := v.slice t.1 t.2
  coeff_injective := by
    intro u v same
    apply FilteredSlices.ext
    funext p t
    exact congrFun same (p,t)
  zero := zeroSlices weight
  combine := subScaled
  coeff_zero _ := rfl
  coeff_combine _ _ _ _ := rfl
  d := map d filtered
  d_combine u a v := by
    apply FilteredSlices.ext
    funext p
    change d (sub (u.slice p) (scale a (v.slice p))) = sub (d (u.slice p)) (scale a (d (v.slice p)))
    rw [d.map_sub, d.map_scale]
  d_square v := FilteredSlices.ext (funext fun p => square (v.slice p))

/-- A filtered rational chain map acts separately on the slices. -/
def chainMap {d : Linear α} {e : Linear β}
    {df : RaisesBy weight weight 0 d} {ef : RaisesBy target target 0 e}
    {ds : ∀ v, d (d v) = zero} {es : ∀ v, e (e v) = zero}
    (f : Linear α β) (filtered : RaisesBy weight target 0 f) (commutes : ∀ v, f (d v) = e (f v)) :
    ChainMap (complex weight d df ds) (complex target e ef es) where
  map := map f filtered
  map_combine u a v := by
    apply FilteredSlices.ext
    funext p
    change f (sub (u.slice p) (scale a (v.slice p))) = sub (f (u.slice p)) (scale a (f (v.slice p)))
    rw [f.map_sub, f.map_scale]
  commute v := FilteredSlices.ext (funext fun p => commutes (v.slice p))

/-- Multiplication by H is a chain map in the slice presentation. -/
def multiplicationH (d : Linear α) (filtered : RaisesBy weight weight 0 d)
    (square : ∀ v, d (d v) = zero) : ChainMap (complex weight d filtered square) (complex weight d filtered square) where
  map := mulH
  map_combine _ _ _ := rfl
  commute _ := rfl

end Jones.Khovanov.RationalFiltration.FilteredSlices

namespace Jones.Khovanov.RationalBarNatan

open RationalFiltration
open RationalHomology (ChainMap)

variable {n : Nat} {word : BraidWord n}

abbrev sliceComplex (word : BraidWord n) :=
  FilteredSlices.complex sliceWeight (specializedDifferential word)
    specializedDifferential_preserves specializedDifferential_square

def toSliceChainMap (word : BraidWord n) : ChainMap (polynomialComplex word) (sliceComplex word) where
  map := toSlices
  map_combine u a v := toSlices_subScaled u v a
  commute := toSlices_differential

def fromSliceChainMap (word : BraidWord n) : ChainMap (sliceComplex word) (polynomialComplex word) where
  map := fromSlices
  map_combine u a v := by
    change FilteredSlices (sliceWeight (word := word)) at u v
    change fromSlices (u.subScaled a v) = PolynomialCochain.subScaled (fromSlices u) a (fromSlices v)
    rw [← fromSlices_toSlices (PolynomialCochain.subScaled (fromSlices u) a (fromSlices v)),
      toSlices_subScaled, toSlices_fromSlices, toSlices_fromSlices]
  commute v := by
    change FilteredSlices (sliceWeight (word := word)) at v
    change fromSlices (FilteredSlices.map (specializedDifferential word) specializedDifferential_preserves v) =
      PolynomialCochain.differential (fromSlices v)
    rw [← fromSlices_toSlices (PolynomialCochain.differential (fromSlices v)), toSlices_differential, toSlices_fromSlices]

@[simp] theorem fromSliceChainMap_homology_toSliceChainMap (h : PolynomialHomology word) :
    (fromSliceChainMap word).homology ((toSliceChainMap word).homology h) = h := by
  refine Quotient.inductionOn h fun z => ?_
  change (polynomialComplex word).classOf ((fromSliceChainMap word).cycle ((toSliceChainMap word).cycle z)) =
    (polynomialComplex word).classOf z
  exact congrArg (polynomialComplex word).classOf (Subtype.ext (fromSlices_toSlices z.val))

@[simp] theorem toSliceChainMap_homology_fromSliceChainMap (h : (sliceComplex word).Homology) :
    (toSliceChainMap word).homology ((fromSliceChainMap word).homology h) = h := by
  refine Quotient.inductionOn h fun z => ?_
  change (sliceComplex word).classOf ((toSliceChainMap word).cycle ((fromSliceChainMap word).cycle z)) =
    (sliceComplex word).classOf z
  exact congrArg (sliceComplex word).classOf (Subtype.ext (toSlices_fromSlices z.val))

theorem toSliceChainMap_multiplicationH (h : PolynomialHomology word) :
    (toSliceChainMap word).homology ((multiplicationH word).homology h) =
      (FilteredSlices.multiplicationH (specializedDifferential word)
        specializedDifferential_preserves specializedDifferential_square).homology ((toSliceChainMap word).homology h) := by
  refine Quotient.inductionOn h fun z => ?_
  apply congrArg (sliceComplex word).classOf
  apply Subtype.ext
  exact toSlices_mulH z.val

end Jones.Khovanov.RationalBarNatan
