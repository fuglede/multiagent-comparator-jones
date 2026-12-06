import Init.Data.Rat.Lemmas

/-! The homology exact sequence of rational complexes with faithful
coordinates. The connecting class is constructed from any lift. -/

namespace Jones.Khovanov.RationalHomology

/-- Rational cochains with an injective coefficient representation. -/
structure Complex where
  Cochain : Type
  Index : Type
  coeff : Cochain → Index → Rat
  coeff_injective : Function.Injective coeff
  zero : Cochain
  combine : Cochain → Rat → Cochain → Cochain
  coeff_zero : ∀ t, coeff zero t = 0
  coeff_combine : ∀ u a v t, coeff (combine u a v) t = coeff u t - a * coeff v t
  d : Cochain → Cochain
  d_combine : ∀ u a v, d (combine u a v) = combine (d u) a (d v)
  d_square : ∀ u, d (d u) = zero

instance : CoeSort Complex Type := ⟨Complex.Cochain⟩

variable {A B C : Complex}

namespace Complex

def sub (C : Complex) (u v : C) : C := C.combine u 1 v

def add (C : Complex) (u v : C) : C := C.combine u (-1) v

def neg (C : Complex) (u : C) : C := C.sub C.zero u

@[simp] theorem coeff_sub (C : Complex) (u v : C) (t : C.Index) :
    C.coeff (C.sub u v) t = C.coeff u t - C.coeff v t := by
  simp [sub, C.coeff_combine, Rat.one_mul]

@[simp] theorem coeff_add (C : Complex) (u v : C) (t : C.Index) :
    C.coeff (C.add u v) t = C.coeff u t + C.coeff v t := by
  simp [add, C.coeff_combine, Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg]

@[simp] theorem coeff_neg (C : Complex) (u : C) (t : C.Index) : C.coeff (C.neg u) t = -C.coeff u t := by
  simp [neg, C.coeff_zero, Rat.sub_eq_add_neg, Rat.zero_add]

@[simp] theorem sub_self (C : Complex) (u : C) : C.sub u u = C.zero := by
  apply C.coeff_injective
  funext t
  simp [C.coeff_zero, Rat.sub_self]

@[simp] theorem sub_zero (C : Complex) (u : C) : C.sub u C.zero = u := by
  apply C.coeff_injective
  funext t
  simp [C.coeff_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem sub_eq_zero_iff (C : Complex) (u v : C) : C.sub u v = C.zero ↔ u = v := by
  constructor
  · intro h
    apply C.coeff_injective
    funext t
    have atT := congrFun (congrArg C.coeff h) t
    rw [C.coeff_sub, C.coeff_zero] at atT
    exact Rat.sub_add_cancel.symm.trans (by rw [atT, Rat.zero_add])
  · rintro rfl
    exact C.sub_self _

@[simp] theorem d_sub (C : Complex) (u v : C) : C.d (C.sub u v) = C.sub (C.d u) (C.d v) :=
  C.d_combine u 1 v

@[simp] theorem d_add (C : Complex) (u v : C) : C.d (C.add u v) = C.add (C.d u) (C.d v) :=
  C.d_combine u (-1) v

@[simp] theorem d_zero (C : Complex) : C.d C.zero = C.zero := by
  rw [← C.sub_self C.zero, C.d_sub, C.sub_self, C.sub_self]

@[simp] theorem d_neg (C : Complex) (u : C) : C.d (C.neg u) = C.neg (C.d u) := by
  unfold neg
  rw [C.d_sub, C.d_zero]

theorem neg_sub (C : Complex) (u v : C) : C.neg (C.sub u v) = C.sub v u := by
  apply C.coeff_injective
  funext t
  simp [Rat.neg_sub]

theorem sub_trans (C : Complex) (u v w : C) : C.add (C.sub u v) (C.sub v w) = C.sub u w := by
  apply C.coeff_injective
  funext t
  simp only [C.coeff_add, C.coeff_sub]
  rw [Rat.sub_eq_add_neg (C.coeff v t) (C.coeff w t), ← Rat.add_assoc, Rat.sub_add_cancel, ← Rat.sub_eq_add_neg]

theorem sub_sub_cancel (C : Complex) (u v : C) : C.sub u (C.sub u v) = v := by
  apply C.coeff_injective
  funext t
  simp only [C.coeff_sub, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]

private theorem combine_zero (C : Complex) (a : Rat) : C.combine C.zero a C.zero = C.zero := by
  apply C.coeff_injective
  funext t
  simp [C.coeff_combine, C.coeff_zero, Rat.mul_zero, Rat.sub_self]

private theorem sub_combine (C : Complex) (x y x' y' : C) (a : Rat) :
    C.sub (C.combine x a y) (C.combine x' a y') = C.combine (C.sub x x') a (C.sub y y') := by
  apply C.coeff_injective
  funext t
  simp only [C.coeff_sub, C.coeff_combine, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.neg_add, Rat.neg_neg]
  ac_rfl

abbrev Cycle (C : Complex) := {v : C // C.d v = C.zero}

/-- Two cycles are related when their difference is a boundary. -/
def BoundaryRel (C : Complex) (u v : C.Cycle) : Prop := ∃ w, C.d w = C.sub u.val v.val

private def boundarySetoid (C : Complex) : Setoid C.Cycle where
  r := C.BoundaryRel
  iseqv := by
    constructor
    · intro u
      exact ⟨C.zero, C.d_zero.trans (C.sub_self u.val).symm⟩
    · rintro u v ⟨w, hw⟩
      exact ⟨C.neg w, by rw [C.d_neg, hw, C.neg_sub]⟩
    · rintro u v w ⟨s, hs⟩ ⟨t, ht⟩
      exact ⟨C.add s t, by rw [C.d_add, hs, ht, C.sub_trans]⟩

def Homology (C : Complex) := Quotient C.boundarySetoid

def classOf (C : Complex) (u : C.Cycle) : C.Homology := Quotient.mk _ u

def zeroClass (C : Complex) : C.Homology := C.classOf ⟨C.zero, C.d_zero⟩

theorem classOf_eq_iff (C : Complex) (u v : C.Cycle) :
    C.classOf u = C.classOf v ↔ C.BoundaryRel u v := by
  change Quotient.mk C.boundarySetoid u = Quotient.mk C.boundarySetoid v ↔ C.boundarySetoid.r u v
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem classOf_eq_zero_iff (C : Complex) (u : C.Cycle) :
    C.classOf u = C.zeroClass ↔ ∃ w, C.d w = u.val := by
  rw [zeroClass, C.classOf_eq_iff]
  simp [BoundaryRel]

def combineCycles (C : Complex) (u : C.Cycle) (a : Rat) (v : C.Cycle) : C.Cycle :=
  ⟨C.combine u.val a v.val, by rw [C.d_combine, u.property, v.property, C.combine_zero]⟩

/-- The rational combination `u - a • v` on homology. -/
def combineClasses (C : Complex) (u : C.Homology) (a : Rat) (v : C.Homology) : C.Homology :=
  Quotient.liftOn₂ u v (fun z w => C.classOf (C.combineCycles z a w)) (by
    rintro z w z' w' ⟨x, hx⟩ ⟨y, hy⟩
    apply (C.classOf_eq_iff _ _).mpr
    refine ⟨C.combine x a y, ?_⟩
    change C.d (C.combine x a y) = C.sub (C.combine z.val a w.val) (C.combine z'.val a w'.val)
    rw [C.d_combine, hx, hy, C.sub_combine])

@[simp] theorem combineClasses_classOf (C : Complex) (u : C.Cycle) (a : Rat) (v : C.Cycle) :
    C.combineClasses (C.classOf u) a (C.classOf v) = C.classOf (C.combineCycles u a v) := rfl

theorem class_sub_eq_zero_iff (C : Complex) (u v : C.Homology) :
    C.combineClasses u 1 v = C.zeroClass ↔ u = v := by
  refine Quotient.inductionOn₂ u v fun x y => ?_
  change C.classOf (C.combineCycles x 1 y) = C.zeroClass ↔ C.classOf x = C.classOf y
  rw [C.classOf_eq_zero_iff, C.classOf_eq_iff]
  rfl

@[simp] theorem combineClasses_zero (C : Complex) (a : Rat) :
    C.combineClasses C.zeroClass a C.zeroClass = C.zeroClass := by
  change C.classOf (C.combineCycles ⟨C.zero, C.d_zero⟩ a ⟨C.zero, C.d_zero⟩) = _
  unfold zeroClass
  exact congrArg C.classOf (Subtype.ext (C.combine_zero a))

end Complex

structure ChainMap (A B : Complex) where
  map : A → B
  map_combine : ∀ u a v, map (A.combine u a v) = B.combine (map u) a (map v)
  commute : ∀ u, map (A.d u) = B.d (map u)

namespace ChainMap

instance : CoeFun (ChainMap A B) (fun _ => A → B) := ⟨ChainMap.map⟩

@[simp] theorem map_sub (f : ChainMap A B) (u v : A) : f (A.sub u v) = B.sub (f u) (f v) :=
  f.map_combine u 1 v

@[simp] theorem map_zero (f : ChainMap A B) : f A.zero = B.zero := by
  have eq := f.map_sub A.zero A.zero
  rwa [A.sub_self, B.sub_self] at eq

def cycle (f : ChainMap A B) (u : A.Cycle) : B.Cycle :=
  ⟨f u.val, by rw [← f.commute, u.property, f.map_zero]⟩

def homology (f : ChainMap A B) : A.Homology → B.Homology :=
  Quotient.lift (fun u => B.classOf (f.cycle u)) (by
    rintro u v ⟨w, hw⟩
    apply (B.classOf_eq_iff _ _).mpr
    exact ⟨f w, by change B.d (f w) = B.sub (f u.val) (f v.val); rw [← f.commute, hw, f.map_sub]⟩)

@[simp] theorem homology_classOf (f : ChainMap A B) (u : A.Cycle) :
    f.homology (A.classOf u) = B.classOf (f.cycle u) := rfl

@[simp] theorem homology_zero (f : ChainMap A B) : f.homology A.zeroClass = B.zeroClass := by
  change B.classOf (f.cycle ⟨A.zero, A.d_zero⟩) = _
  unfold Complex.zeroClass
  exact congrArg B.classOf (Subtype.ext f.map_zero)

theorem homology_combine (f : ChainMap A B) (u : A.Homology) (a : Rat) (v : A.Homology) :
    f.homology (A.combineClasses u a v) = B.combineClasses (f.homology u) a (f.homology v) := by
  refine Quotient.inductionOn₂ u v fun x y => ?_
  change B.classOf (f.cycle (A.combineCycles x a y)) = B.classOf (B.combineCycles (f.cycle x) a (f.cycle y))
  exact congrArg B.classOf (Subtype.ext (f.map_combine x.val a y.val))

end ChainMap

/-- The first map is injective, the second is surjective, and the
middle kernel consists exactly of images of the first map. -/
structure ShortExact (A B C : Complex) where
  includeMap : ChainMap A B
  quotientMap : ChainMap B C
  include_injective : Function.Injective includeMap
  quotient_surjective : Function.Surjective quotientMap
  exact_middle : ∀ v, quotientMap v = C.zero ↔ ∃ u, includeMap u = v

namespace ShortExact

variable (s : ShortExact A B C)

theorem quotient_include (u : A) : s.quotientMap (s.includeMap u) = C.zero :=
  (s.exact_middle _).mpr ⟨u, rfl⟩

private theorem closed_of_boundary_lift {x : B} {u : A} (h : s.includeMap u = B.d x) : A.d u = A.zero := by
  apply s.include_injective
  rw [s.includeMap.commute, h, B.d_square, s.includeMap.map_zero]

private noncomputable def lift (z : C.Cycle) : B := (s.quotient_surjective z.val).choose

private theorem quotient_lift (z : C.Cycle) : s.quotientMap (s.lift z) = z.val :=
  (s.quotient_surjective z.val).choose_spec

private theorem boundary_in_image (z : C.Cycle) : ∃ u, s.includeMap u = B.d (s.lift z) := by
  apply (s.exact_middle _).mp
  rw [s.quotientMap.commute, s.quotient_lift, z.property]

private noncomputable def connectingCycle (z : C.Cycle) : A.Cycle :=
  ⟨(s.boundary_in_image z).choose, s.closed_of_boundary_lift (s.boundary_in_image z).choose_spec⟩

private theorem connectingCycle_image (z : C.Cycle) : s.includeMap (s.connectingCycle z).val = B.d (s.lift z) :=
  (s.boundary_in_image z).choose_spec

private theorem connection_class_eq {x y : B} {u v : A.Cycle}
    (first : s.includeMap u.val = B.d x) (second : s.includeMap v.val = B.d y)
    (relations : ∃ t, C.d t = C.sub (s.quotientMap x) (s.quotientMap y)) : A.classOf u = A.classOf v := by
  obtain ⟨t, relation⟩ := relations
  obtain ⟨w, hw⟩ := s.quotient_surjective t
  have qdiff : s.quotientMap (B.sub (B.sub x y) (B.d w)) = C.zero := by
    rw [s.quotientMap.map_sub, s.quotientMap.map_sub, s.quotientMap.commute, hw, relation, C.sub_self]
  obtain ⟨p, hp⟩ := (s.exact_middle _).mp qdiff
  apply (A.classOf_eq_iff _ _).mpr
  refine ⟨p, s.include_injective ?_⟩
  rw [s.includeMap.commute, hp, B.d_sub, B.d_sub, B.d_square, B.sub_zero,
    s.includeMap.map_sub, first, second]

/-- Lift a quotient cycle, differentiate the lift, and read the unique
preimage of that boundary under the inclusion. -/
noncomputable def connecting : C.Homology → A.Homology :=
  Quotient.lift (fun z => A.classOf (s.connectingCycle z)) (by
    intro z w relation
    apply s.connection_class_eq (s.connectingCycle_image z) (s.connectingCycle_image w)
    rwa [s.quotient_lift z, s.quotient_lift w])

/-- Any chosen lift of a quotient cycle computes the same connecting class. -/
theorem connecting_classOf (z : C.Cycle) (x : B) (u : A.Cycle)
    (liftEq : s.quotientMap x = z.val) (boundary : s.includeMap u.val = B.d x) :
    s.connecting (C.classOf z) = A.classOf u := by
  change A.classOf (s.connectingCycle z) = A.classOf u
  apply s.connection_class_eq (s.connectingCycle_image z) boundary
  rw [s.quotient_lift, liftEq, C.sub_self]
  exact ⟨C.zero, C.d_zero⟩

/-- A specified cochain lift determines a connecting-cycle representative. -/
theorem connecting_of_lift (z : C.Cycle) (x : B) (liftEq : s.quotientMap x = z.val) :
    ∃ u : A.Cycle, s.includeMap u.val = B.d x ∧ s.connecting (C.classOf z) = A.classOf u := by
  have zero := (s.quotientMap.commute x).trans ((congrArg C.d liftEq).trans z.property)
  obtain ⟨u, hu⟩ := (s.exact_middle _).mp zero
  let cycle : A.Cycle := ⟨u, s.closed_of_boundary_lift hu⟩
  exact ⟨cycle, hu, s.connecting_classOf z x cycle liftEq hu⟩

@[simp] theorem connecting_zero : s.connecting C.zeroClass = A.zeroClass :=
  s.connecting_classOf ⟨C.zero, C.d_zero⟩ B.zero ⟨A.zero, A.d_zero⟩ s.quotientMap.map_zero
    (s.includeMap.map_zero.trans B.d_zero.symm)

/-- The connecting map preserves rational combinations of classes. -/
theorem connecting_combine (h : C.Homology) (a : Rat) (g : C.Homology) :
    s.connecting (C.combineClasses h a g) = A.combineClasses (s.connecting h) a (s.connecting g) := by
  refine Quotient.inductionOn₂ h g fun x y => ?_
  change s.connecting (C.classOf (C.combineCycles x a y)) =
    A.classOf (A.combineCycles (s.connectingCycle x) a (s.connectingCycle y))
  apply s.connecting_classOf _ (B.combine (s.lift x) a (s.lift y))
  · change s.quotientMap (B.combine (s.lift x) a (s.lift y)) = C.combine x.val a y.val
    rw [s.quotientMap.map_combine, s.quotient_lift, s.quotient_lift]
  · change s.includeMap (A.combine (s.connectingCycle x).val a (s.connectingCycle y).val) =
      B.d (B.combine (s.lift x) a (s.lift y))
    rw [s.includeMap.map_combine, s.connectingCycle_image, s.connectingCycle_image, B.d_combine]

/-- Exactness at the middle complex's homology. -/
theorem quotientHomology_zero_iff (h : B.Homology) :
    s.quotientMap.homology h = C.zeroClass ↔ ∃ g, s.includeMap.homology g = h := by
  refine Quotient.inductionOn h fun z => ?_
  change s.quotientMap.homology (B.classOf z) = C.zeroClass ↔ ∃ g, s.includeMap.homology g = B.classOf z
  rw [s.quotientMap.homology_classOf, C.classOf_eq_zero_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨w, hw⟩ := s.quotient_surjective t
    change C.d t = s.quotientMap z.val at ht
    have qdiff : s.quotientMap (B.sub z.val (B.d w)) = C.zero := by
      rw [s.quotientMap.map_sub, s.quotientMap.commute, hw, ht, C.sub_self]
    obtain ⟨u, hu⟩ := (s.exact_middle _).mp qdiff
    have closed : A.d u = A.zero := by
      apply s.include_injective
      rw [s.includeMap.commute, hu, B.d_sub, z.property, B.d_square, B.sub_self, s.includeMap.map_zero]
    refine ⟨A.classOf ⟨u, closed⟩, ?_⟩
    rw [s.includeMap.homology_classOf, eq_comm, B.classOf_eq_iff]
    refine ⟨w, ?_⟩
    change B.d w = B.sub z.val (s.includeMap u)
    rw [hu, B.sub_sub_cancel]
  · rintro ⟨g, hg⟩
    revert hg
    refine Quotient.inductionOn g fun u => ?_
    intro same
    change s.includeMap.homology (A.classOf u) = B.classOf z at same
    have classes := congrArg s.quotientMap.homology same.symm
    rw [s.quotientMap.homology_classOf, s.includeMap.homology_classOf, s.quotientMap.homology_classOf] at classes
    have atZero : C.classOf (s.quotientMap.cycle (s.includeMap.cycle u)) = C.zeroClass :=
      congrArg C.classOf (Subtype.ext (s.quotient_include u.val))
    exact (C.classOf_eq_zero_iff _).mp (classes.trans atZero)

/-- Exactness at the quotient complex's homology. -/
theorem connecting_zero_iff (h : C.Homology) :
    s.connecting h = A.zeroClass ↔ ∃ g, s.quotientMap.homology g = h := by
  refine Quotient.inductionOn h fun z => ?_
  change s.connecting (C.classOf z) = A.zeroClass ↔ ∃ g, s.quotientMap.homology g = C.classOf z
  constructor
  · intro vanishes
    obtain ⟨a, ha⟩ := (A.classOf_eq_zero_iff (s.connectingCycle z)).mp vanishes
    let b := B.sub (s.lift z) (s.includeMap a)
    have hb : B.d b = B.zero := by
      change B.d (B.sub (s.lift z) (s.includeMap a)) = B.zero
      rw [B.d_sub, ← s.includeMap.commute, ha, s.connectingCycle_image, B.sub_self]
    refine ⟨B.classOf ⟨b,hb⟩, ?_⟩
    rw [s.quotientMap.homology_classOf]
    apply congrArg C.classOf
    apply Subtype.ext
    change s.quotientMap (B.sub (s.lift z) (s.includeMap a)) = z.val
    rw [s.quotientMap.map_sub, s.quotient_lift, s.quotient_include, C.sub_zero]
  · rintro ⟨g, hg⟩
    revert hg
    refine Quotient.inductionOn g fun u => ?_
    intro same
    change s.quotientMap.homology (B.classOf u) = C.classOf z at same
    rw [← same, s.quotientMap.homology_classOf]
    exact s.connecting_classOf _ u.val ⟨A.zero, A.d_zero⟩ rfl
      (s.includeMap.map_zero.trans u.property.symm)

/-- Exactness at the first complex's homology. -/
theorem includeHomology_zero_iff (h : A.Homology) :
    s.includeMap.homology h = B.zeroClass ↔ ∃ g, s.connecting g = h := by
  refine Quotient.inductionOn h fun u => ?_
  change s.includeMap.homology (A.classOf u) = B.zeroClass ↔ ∃ g, s.connecting g = A.classOf u
  constructor
  · intro vanishes
    rw [s.includeMap.homology_classOf, B.classOf_eq_zero_iff] at vanishes
    obtain ⟨x, hx⟩ := vanishes
    have closed : C.d (s.quotientMap x) = C.zero := by
      rw [← s.quotientMap.commute, hx]
      exact s.quotient_include u.val
    let z : C.Cycle := ⟨s.quotientMap x, closed⟩
    exact ⟨C.classOf z, s.connecting_classOf z x u rfl hx.symm⟩
  · rintro ⟨g, hg⟩
    revert hg
    refine Quotient.inductionOn g fun z => ?_
    intro same
    change s.connecting (C.classOf z) = A.classOf u at same
    rw [← same]
    change s.includeMap.homology (A.classOf (s.connectingCycle z)) = B.zeroClass
    rw [s.includeMap.homology_classOf, B.classOf_eq_zero_iff]
    exact ⟨s.lift z, (s.connectingCycle_image z).symm⟩

private def cokernelSetoid : Setoid B.Homology where
  r u v := s.quotientMap.homology u = s.quotientMap.homology v
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h g => h.trans g⟩

/-- The cokernel of the included homology map. -/
def Cokernel := Quotient s.cokernelSetoid

def cokernelClass (h : B.Homology) : s.Cokernel := Quotient.mk _ h

/-- Equality in the cokernel means the difference lies in the image
of the included map on homology. -/
theorem cokernelClass_eq_iff (u v : B.Homology) :
    s.cokernelClass u = s.cokernelClass v ↔
      ∃ g, s.includeMap.homology g = B.combineClasses u 1 v := by
  have classes : s.cokernelClass u = s.cokernelClass v ↔
      s.quotientMap.homology u = s.quotientMap.homology v := by
    change Quotient.mk s.cokernelSetoid u = Quotient.mk s.cokernelSetoid v ↔ s.cokernelSetoid.r u v
    exact ⟨Quotient.exact, Quotient.sound⟩
  rw [classes, ← C.class_sub_eq_zero_iff, ← s.quotientMap.homology_combine]
  exact s.quotientHomology_zero_iff _

/-- The rational combination `u - a • v` on the cokernel. -/
def combineCokernel (u : s.Cokernel) (a : Rat) (v : s.Cokernel) : s.Cokernel :=
  Quotient.liftOn₂ u v (fun z w => s.cokernelClass (B.combineClasses z a w)) (by
    intro z w z' w' first second
    apply Quotient.sound (s := s.cokernelSetoid)
    change s.quotientMap.homology (B.combineClasses z a w) = s.quotientMap.homology (B.combineClasses z' a w')
    have h₁ : s.quotientMap.homology z = s.quotientMap.homology z' := first
    have h₂ : s.quotientMap.homology w = s.quotientMap.homology w' := second
    rw [s.quotientMap.homology_combine, s.quotientMap.homology_combine, h₁, h₂])

/-- The kernel of the included homology map. -/
def Kernel := {h : A.Homology // s.includeMap.homology h = B.zeroClass}

/-- The rational combination `u - a • v` on the kernel. -/
def combineKernel (u : s.Kernel) (a : Rat) (v : s.Kernel) : s.Kernel :=
  ⟨A.combineClasses u.val a v.val, by
    rw [s.includeMap.homology_combine, u.property, v.property, B.combineClasses_zero]⟩

/-- Include the cokernel into the homology of the quotient complex. -/
def cokernelToHomology : s.Cokernel → C.Homology :=
  Quotient.lift s.quotientMap.homology (fun _ _ h => h)

theorem cokernelToHomology_injective : Function.Injective s.cokernelToHomology := by
  intro u v
  refine Quotient.inductionOn₂ u v fun x y eq => ?_
  exact Quotient.sound (s := s.cokernelSetoid) eq

theorem cokernelToHomology_combine (u : s.Cokernel) (a : Rat) (v : s.Cokernel) :
    s.cokernelToHomology (s.combineCokernel u a v) =
      C.combineClasses (s.cokernelToHomology u) a (s.cokernelToHomology v) := by
  refine Quotient.inductionOn₂ u v fun x y => ?_
  exact s.quotientMap.homology_combine x a y

/-- Regard the connecting image as an element of the kernel. -/
noncomputable def homologyToKernel (h : C.Homology) : s.Kernel :=
  ⟨s.connecting h, (s.includeHomology_zero_iff _).mpr ⟨h, rfl⟩⟩

theorem homologyToKernel_surjective : Function.Surjective s.homologyToKernel := by
  intro u
  obtain ⟨h, hu⟩ := (s.includeHomology_zero_iff u.val).mp u.property
  exact ⟨h, Subtype.ext hu⟩

theorem homologyToKernel_combine (u : C.Homology) (a : Rat) (v : C.Homology) :
    s.homologyToKernel (C.combineClasses u a v) =
      s.combineKernel (s.homologyToKernel u) a (s.homologyToKernel v) :=
  Subtype.ext (s.connecting_combine u a v)

/-- The homology of the quotient complex lies in the short exact
sequence from the cokernel to the kernel of the included map. -/
theorem homologyToKernel_zero_iff (h : C.Homology) :
    (s.homologyToKernel h).val = A.zeroClass ↔ ∃ g, s.cokernelToHomology g = h := by
  rw [show (s.homologyToKernel h).val = s.connecting h from rfl, s.connecting_zero_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨s.cokernelClass g, hg⟩
  · rintro ⟨g, hg⟩
    revert hg
    refine Quotient.inductionOn g fun z hz => ?_
    exact ⟨z, hz⟩

end ShortExact

end Jones.Khovanov.RationalHomology
