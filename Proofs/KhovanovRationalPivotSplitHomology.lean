import Proofs.KhovanovRationalPivotPairHomology

/-! A filtered pivot gives an H-equivariant direct sum on homology. -/

namespace Jones.Khovanov.RationalHomology

/-- Rational linear coordinates that identify the action of H on homology. -/
structure HModuleCoordinates (A : Complex) (mulH : ChainMap A A) (V : Type)
    (combine : V → Rat → V → V) (shift : V → V) where
  read : A.Homology → V
  injective : Function.Injective read
  surjective : Function.Surjective read
  read_combine : ∀ u a v, read (A.combineClasses u a v) = combine (read u) a (read v)
  read_shift : ∀ u, read (mulH.homology u) = shift (read u)

namespace HModuleCoordinates

variable {A B : Complex} {mulA : ChainMap A A} {mulB : ChainMap B B}
variable {V W : Type} {combine : V → Rat → V → V} {shift : V → V}

def postcompose {combine' : W → Rat → W → W} {shift' : W → W}
    (coords : HModuleCoordinates A mulA V combine shift) (f : V → W)
    (injective : Function.Injective f) (surjective : Function.Surjective f)
    (linear : ∀ u a v, f (combine u a v) = combine' (f u) a (f v))
    (commute : ∀ v, f (shift v) = shift' (f v)) :
    HModuleCoordinates A mulA W combine' shift' where
  read h := f (coords.read h)
  injective := injective.comp coords.injective
  surjective := surjective.comp coords.surjective
  read_combine u a v := (congrArg f (coords.read_combine u a v)).trans (linear _ _ _)
  read_shift v := (congrArg f (coords.read_shift v)).trans (commute _)

def precompose (coords : HModuleCoordinates B mulB V combine shift) (f : ChainMap A B)
    (injective : Function.Injective f.homology) (surjective : Function.Surjective f.homology)
    (commute : ∀ v, f.homology (mulA.homology v) = mulB.homology (f.homology v)) :
    HModuleCoordinates A mulA V combine shift where
  read h := coords.read (f.homology h)
  injective := coords.injective.comp injective
  surjective := coords.surjective.comp surjective
  read_combine u a v := by rw [f.homology_combine, coords.read_combine]
  read_shift v := by rw [commute, coords.read_shift]

end HModuleCoordinates

namespace ChainMap

variable {A B C : Complex}

theorem homology_comp_cancel (f : ChainMap B A) (g : ChainMap A B) (cancel : ∀ v, f (g v) = v)
    (v : A.Homology) : f.homology (g.homology v) = v := by
  refine Quotient.inductionOn v fun z => ?_
  exact congrArg A.classOf (Subtype.ext (cancel z.val))

theorem homology_comp_zero (f : ChainMap B C) (g : ChainMap A B) (zero : ∀ v, f (g v) = C.zero)
    (v : A.Homology) : f.homology (g.homology v) = C.zeroClass := by
  refine Quotient.inductionOn v fun z => ?_
  exact congrArg C.classOf (Subtype.ext (zero z.val))

/-- Retraction up to a specified chain homotopy gives equality on homology. -/
theorem homology_comp_of_homotopy (f : ChainMap B A) (g : ChainMap A B)
    (h : A → A) (hZero : h A.zero = A.zero)
    (identity : ∀ v, f (g v) = A.sub (A.sub v (A.d (h v))) (h (A.d v)))
    (v : A.Homology) : f.homology (g.homology v) = v := by
  refine Quotient.inductionOn v fun z => ?_
  change A.classOf (f.cycle (g.cycle z)) = A.classOf z
  symm
  apply (A.classOf_eq_iff _ _).mpr
  refine ⟨h z.val, ?_⟩
  change A.d (h z.val) = A.sub z.val (f (g z.val))
  rw [identity, z.property, hZero, A.sub_zero, A.sub_sub_cancel]


end ChainMap

namespace Complex

theorem combineClasses_add_zero (C : Complex) (u : C.Homology) : C.combineClasses u (-1) C.zeroClass = u := by
  refine Quotient.inductionOn u fun z => ?_
  change C.classOf (C.combineCycles z (-1) ⟨C.zero, C.d_zero⟩) = C.classOf z
  apply congrArg C.classOf
  apply Subtype.ext
  apply C.coeff_injective
  funext t
  change C.coeff (C.combine z.val (-1) C.zero) t = C.coeff z.val t
  simp [C.coeff_combine, C.coeff_zero, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem combineClasses_zero_add (C : Complex) (u : C.Homology) : C.combineClasses C.zeroClass (-1) u = u := by
  refine Quotient.inductionOn u fun z => ?_
  change C.classOf (C.combineCycles ⟨C.zero, C.d_zero⟩ (-1) z) = C.classOf z
  apply congrArg C.classOf
  apply Subtype.ext
  apply C.coeff_injective
  funext t
  change C.coeff (C.combine C.zero (-1) z.val) t = C.coeff z.val t
  simp [C.coeff_combine, C.coeff_zero, Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add]

end Complex

end Jones.Khovanov.RationalHomology

namespace Jones.Khovanov.RationalFiltration.FilteredSlices

open RationalHomology (ChainMap)

variable {α β : Type} {weight : α → Int} {target : β → Int}

theorem chainMap_homology_mulH {d : Linear α} {e : Linear β}
    {df : RaisesBy weight weight 0 d} {ef : RaisesBy target target 0 e}
    {ds : ∀ v, d (d v) = zero} {es : ∀ v, e (e v) = zero}
    (f : Linear α β) (filtered : RaisesBy weight target 0 f) (commutes : ∀ v, f (d v) = e (f v))
    (v : (complex weight d df ds).Homology) :
    (chainMap f filtered commutes).homology ((multiplicationH d df ds).homology v) =
      (multiplicationH e ef es).homology ((chainMap f filtered commutes).homology v) := by
  refine Quotient.inductionOn v fun _ => ?_
  rfl

end Jones.Khovanov.RationalFiltration.FilteredSlices

namespace Jones.Khovanov.RationalFiltration.Pivot

open RationalHomology (Complex ChainMap HModuleCoordinates)

variable {α : Type} [DecidableEq α] {d : Linear α} (e : Pivot d) {weight : α → Int}

theorem reduced_preserves (least : RaisesBy weight weight (weight e.target - weight e.source) d)
    (ordered : weight e.source ≤ weight e.target) :
    RaisesBy (weight ∘ Subtype.val) (weight ∘ Subtype.val) 0 e.reduced := by
  intro p v hv t ht
  apply e.reduced_raisesBy least p v hv t
  omega

variable (least : RaisesBy weight weight (weight e.target - weight e.source) d)
variable (ordered : weight e.source ≤ weight e.target)
variable (square : ∀ v, d (d v) = zero)
variable (filtered : RaisesBy weight weight 0 d)

abbrev remainderComplex :=
  FilteredSlices.complex (weight ∘ Subtype.val) e.reduced (e.reduced_preserves least ordered) (e.reduced_square square)

abbrev remainderMultiplicationH :=
  FilteredSlices.multiplicationH e.reduced (e.reduced_preserves least ordered) (e.reduced_square square)

private abbrev originalComplex := FilteredSlices.complex weight d filtered square

private def includeRemainder : ChainMap (e.remainderComplex least ordered square) (originalComplex square filtered) :=
  FilteredSlices.chainMap e.inclusion (e.inclusion_preserves least) (fun v => e.inclusion_chain square v)

private def projectRemainder : ChainMap (originalComplex square filtered) (e.remainderComplex least ordered square) :=
  FilteredSlices.chainMap e.retraction (e.retraction_preserves least) (fun v => e.retraction_chain square v)

private def includePair : ChainMap (e.pairComplex ordered) (originalComplex square filtered) :=
  FilteredSlices.chainMap e.writePair (e.writePair_preserves least) (fun v => e.writePair_chain square v)

private def projectPair : ChainMap (originalComplex square filtered) (e.pairComplex ordered) :=
  FilteredSlices.chainMap e.readPair (e.readPair_preserves least) (fun v => e.readPair_chain square v)

/-- Splitting off the pivot pair is compatible with the H action
on homology of both factors. -/
def splitHomologyCoordinates :
    HModuleCoordinates (originalComplex square filtered) (FilteredSlices.multiplicationH d filtered square)
      ((e.remainderComplex least ordered square).Homology × (e.pairComplex ordered).Homology)
      (fun u a v => ((e.remainderComplex least ordered square).combineClasses u.1 a v.1,
        (e.pairComplex ordered).combineClasses u.2 a v.2))
      (fun v => ((e.remainderMultiplicationH least ordered square).homology v.1,
        (e.pairMultiplicationH ordered).homology v.2)) := by
  let A := originalComplex square filtered
  let B := e.remainderComplex least ordered square
  let P := e.pairComplex ordered
  let i := e.includeRemainder least ordered square filtered
  let j := e.includePair least ordered square filtered
  let p := e.projectRemainder least ordered square filtered
  let q := e.projectPair least ordered square filtered
  let restore (b : B.Homology) (c : P.Homology) := A.combineClasses (i.homology b) (-1) (j.homology c)
  have restore_split (x : A.Homology) : restore (p.homology x) (q.homology x) = x := by
    refine Quotient.inductionOn x fun z => ?_
    change A.classOf (A.combineCycles (i.cycle (p.cycle z)) (-1) (j.cycle (q.cycle z))) = A.classOf z
    apply congrArg A.classOf
    apply Subtype.ext
    have coeffwise (u v : FilteredSlices weight) :
        u.subScaled (-1) v = FilteredSlices.addSlices u v := by
      apply FilteredSlices.ext
      funext a t
      change u.slice a t - (-1) * v.slice a t = u.slice a t + v.slice a t
      simp [Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg]
    change (FilteredSlices.map e.inclusion (e.inclusion_preserves least)
      (FilteredSlices.map e.retraction (e.retraction_preserves least) z.val)).subScaled (-1)
      (FilteredSlices.map e.writePair (e.writePair_preserves least)
        (FilteredSlices.map e.readPair (e.readPair_preserves least) z.val)) = z.val
    exact (coeffwise _ _).trans (e.slices_split least square z.val)
  refine {
    read := fun x => (p.homology x, q.homology x)
    injective := ?_
    surjective := ?_
    read_combine := ?_
    read_shift := ?_ }
  · intro x y same
    exact (restore_split x).symm.trans ((congrArg (fun z : B.Homology × P.Homology => restore z.1 z.2)
      same).trans (restore_split y))
  · rintro ⟨b,c⟩
    refine ⟨restore b c, Prod.ext ?_ ?_⟩
    · change p.homology (A.combineClasses (i.homology b) (-1) (j.homology c)) = b
      rw [p.homology_combine, ChainMap.homology_comp_cancel p i (fun v =>
        FilteredSlices.ext (funext fun s => e.retraction_inclusion square (v.slice s))),
        ChainMap.homology_comp_zero p j (fun v =>
          FilteredSlices.ext (funext fun s => e.retraction_writePair square (v.slice s)))]
      exact B.combineClasses_add_zero b
    · change q.homology (A.combineClasses (i.homology b) (-1) (j.homology c)) = c
      rw [q.homology_combine, ChainMap.homology_comp_zero q i (fun v =>
        FilteredSlices.ext (funext fun s => e.readPair_inclusion square (v.slice s))),
        ChainMap.homology_comp_cancel q j (fun v =>
          FilteredSlices.ext (funext fun s => e.readPair_writePair square (v.slice s)))]
      exact P.combineClasses_zero_add c
  · intro u a v
    exact Prod.ext (p.homology_combine u a v) (q.homology_combine u a v)
  · intro v
    exact Prod.ext (FilteredSlices.chainMap_homology_mulH _ _ _ v) (FilteredSlices.chainMap_homology_mulH _ _ _ v)

end Jones.Khovanov.RationalFiltration.Pivot
