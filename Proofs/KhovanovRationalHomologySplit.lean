import Proofs.KhovanovRationalHomologyExact

/-! Finite rational coordinates for the middle term of the homology
short exact sequence. A choice of lifted kernel basis gives the splitting. -/

namespace Jones.Khovanov.RationalHomology

/-- Linear coordinates for an operation written as `u - a • v`. -/
structure LinearCoordinates (V I : Type) (combine : V → Rat → V → V) where
  read : V → I → Rat
  injective : Function.Injective read
  surjective : Function.Surjective read
  read_combine : ∀ u a v i, read (combine u a v) i = read u i - a * read v i

namespace LinearCoordinates

variable {V I J : Type} {combine : V → Rat → V → V}

noncomputable def write (coordinates : LinearCoordinates V I combine) (f : I → Rat) : V :=
  Classical.choose (coordinates.surjective f)

@[simp] theorem read_write (coordinates : LinearCoordinates V I combine) (f : I → Rat) :
    coordinates.read (coordinates.write f) = f :=
  Classical.choose_spec (coordinates.surjective f)

@[simp] theorem write_read (coordinates : LinearCoordinates V I combine) (u : V) :
    coordinates.write (coordinates.read u) = u :=
  coordinates.injective (coordinates.read_write _)

theorem write_combine (coordinates : LinearCoordinates V I combine) (f g : I → Rat) (a : Rat) :
    coordinates.write (fun i => f i - a * g i) =
      combine (coordinates.write f) a (coordinates.write g) := by
  apply coordinates.injective
  funext i
  rw [coordinates.read_write, coordinates.read_combine, coordinates.read_write, coordinates.read_write]

noncomputable def ofWriter (write : (I → Rat) → V)
    (injective : Function.Injective write) (surjective : Function.Surjective write)
    (linear : ∀ f a g, write (fun i => f i - a * g i) = combine (write f) a (write g)) :
    LinearCoordinates V I combine where
  read u := Classical.choose (surjective u)
  injective := by
    intro u v same
    have hu := Classical.choose_spec (surjective u)
    have hv := Classical.choose_spec (surjective v)
    exact hu.symm.trans ((congrArg write same).trans hv)
  surjective f := by
    refine ⟨write f, injective ?_⟩
    exact Classical.choose_spec (surjective (write f))
  read_combine u a v i := by
    have hu := Classical.choose_spec (surjective u)
    have hv := Classical.choose_spec (surjective v)
    have hc := Classical.choose_spec (surjective (combine u a v))
    apply congrFun (injective _)
    rw [hc, linear, hu, hv]

/-- Pull the coordinates back along a bijection of index types. -/
noncomputable def reindex (coordinates : LinearCoordinates V I combine)
    (index : J → I) (bijective : Function.Injective index ∧ Function.Surjective index) : LinearCoordinates V J combine where
  read u j := coordinates.read u (index j)
  injective := by
    intro u v same
    apply coordinates.injective
    funext i
    obtain ⟨j, rfl⟩ := bijective.2 i
    exact congrFun same j
  surjective f := by
    let inverse : I → J := fun i => Classical.choose (bijective.2 i)
    obtain ⟨u, hu⟩ := coordinates.surjective (fun i => f (inverse i))
    refine ⟨u, ?_⟩
    funext j
    have same : inverse (index j) = j :=
      bijective.1 (Classical.choose_spec (bijective.2 (index j)))
    exact (congrFun hu (index j)).trans (congrArg f same)
  read_combine u a v j := coordinates.read_combine u a v (index j)

end LinearCoordinates

namespace Complex

private theorem combineClasses_cancel (C : Complex) (u v : C.Homology) (a : Rat) :
    C.combineClasses (C.combineClasses u a v) (-a) v = u := by
  refine Quotient.inductionOn₂ u v fun x y => ?_
  change C.combineClasses (C.combineClasses (C.classOf x) a (C.classOf y)) (-a) (C.classOf y) = C.classOf x
  simp only [C.combineClasses_classOf]
  apply congrArg C.classOf
  apply Subtype.ext
  apply C.coeff_injective
  funext t
  change C.coeff (C.combine (C.combine x.val a y.val) (-a) y.val) t = _
  rw [C.coeff_combine, C.coeff_combine, Rat.neg_mul, Rat.sub_eq_add_neg _ (-_), Rat.neg_neg,
    Rat.sub_add_cancel]

private theorem combineClasses_interchange (C : Complex) (u v x y : C.Homology) (a b : Rat) :
    C.combineClasses (C.combineClasses u a v) b (C.combineClasses x a y) =
      C.combineClasses (C.combineClasses u b x) a (C.combineClasses v b y) := by
  refine Quotient.inductionOn₂ u v fun u' v' => ?_
  refine Quotient.inductionOn₂ x y fun x' y' => ?_
  change C.combineClasses (C.combineClasses (C.classOf u') a (C.classOf v')) b
      (C.combineClasses (C.classOf x') a (C.classOf y')) =
    C.combineClasses (C.combineClasses (C.classOf u') b (C.classOf x')) a
      (C.combineClasses (C.classOf v') b (C.classOf y'))
  simp only [C.combineClasses_classOf]
  apply congrArg C.classOf
  apply Subtype.ext
  apply C.coeff_injective
  funext t
  change C.coeff (C.combine (C.combine u'.val a v'.val) b (C.combine x'.val a y'.val)) t =
    C.coeff (C.combine (C.combine u'.val b x'.val) a (C.combine v'.val b y'.val)) t
  simp only [C.coeff_combine, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, Rat.neg_add, Rat.neg_neg]
  rw [← Rat.mul_assoc, Rat.mul_comm b a, Rat.mul_assoc]
  ac_rfl

/-- A finite rational combination of cycle representatives. -/
def weightedCycles (C : Complex) {J : Type} (lift : J → C.Cycle) (f : J → Rat) :
    List J → C.Cycle
  | [] => ⟨C.zero, C.d_zero⟩
  | j :: rest => C.combineCycles (C.weightedCycles lift f rest) (-f j) (lift j)

theorem weightedCycles_combine (C : Complex) {J : Type} (lift : J → C.Cycle)
    (f g : J → Rat) (a : Rat) (basis : List J) :
    C.weightedCycles lift (fun j => f j - a * g j) basis =
      C.combineCycles (C.weightedCycles lift f basis) a (C.weightedCycles lift g basis) := by
  induction basis with
  | nil =>
    apply Subtype.ext
    apply C.coeff_injective
    funext t
    change C.coeff C.zero t = C.coeff (C.combine C.zero a C.zero) t
    simp [C.coeff_combine, C.coeff_zero, Rat.mul_zero, Rat.sub_self]
  | cons j rest ih =>
    simp only [weightedCycles, ih]
    apply Subtype.ext
    apply C.coeff_injective
    funext t
    simp only [combineCycles, C.coeff_combine, Rat.neg_mul, Rat.sub_eq_add_neg,
      Rat.neg_neg, Rat.mul_add, Rat.add_mul, Rat.neg_add]
    rw [Rat.mul_assoc]
    ac_rfl

theorem coeff_weightedCycles (C : Complex) {J : Type} (lift : J → C.Cycle)
    (f : J → Rat) (basis : List J) (t : C.Index) :
    C.coeff (C.weightedCycles lift f basis).val t = (basis.map (fun j => f j * C.coeff (lift j).val t)).sum := by
  induction basis with
  | nil => exact C.coeff_zero t
  | cons j rest ih =>
    change C.coeff (C.combine (C.weightedCycles lift f rest).val (-f j) (lift j).val) t = _
    rw [C.coeff_combine, ih, List.map_cons, List.sum_cons, Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]

private theorem sum_basis_coordinate {J : Type} [DecidableEq J] (basis : List J)
    (nodup : basis.Nodup) (j : J) (member : j ∈ basis) (f : J → Rat) :
    (basis.map (fun k => f k * (if k = j then 1 else 0))).sum = f j := by
  induction basis with
  | nil => simp at member
  | cons k rest ih =>
    obtain ⟨outside, tail⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases same : k = j
    · subst k
      have none : rest.map (fun k => f k * (if k = j then 1 else 0)) = rest.map (fun _ => 0) := by
        apply List.map_congr_left
        intro k hk
        have different : k ≠ j := fun eq => outside (eq ▸ hk)
        simp [different, Rat.mul_zero]
      have zeroSum (xs : List J) : (xs.map (fun _ => (0 : Rat))).sum = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs h => simp [h, Rat.zero_add]
      rw [ite_eq_left rfl, Rat.mul_one, none, zeroSum, Rat.add_zero]
    · rw [ite_eq_right same, Rat.mul_zero,
        ih tail ((List.mem_cons.mp member).resolve_left (Ne.symm same)), Rat.zero_add]

theorem weightedCycles_read (C : Complex) {J : Type} (lift : J → C.Cycle)
    (read : C.Homology → J → Rat)
    (linear : ∀ u a v j, read (C.combineClasses u a v) j = read u j - a * read v j)
    (f : J → Rat) (basis : List J) (j : J) :
    read (C.classOf (C.weightedCycles lift f basis)) j =
      (basis.map (fun k => f k * read (C.classOf (lift k)) j)).sum := by
  induction basis with
  | nil =>
    have zero := linear C.zeroClass 1 C.zeroClass j
    change read C.zeroClass j = 0
    simpa [Rat.one_mul, Rat.sub_self] using zero
  | cons k rest ih =>
    rw [weightedCycles, ← C.combineClasses_classOf, linear, ih, List.map_cons, List.sum_cons,
      Rat.neg_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.add_comm]

/-- A surjective linear map to finitely many rational coordinates has a linear section. -/
private theorem sectionOfCoordinates (C : Complex) {J : Type} (read : C.Homology → J → Rat)
    (onto : Function.Surjective read)
    (linear : ∀ u a v j, read (C.combineClasses u a v) j = read u j - a * read v j)
    (basis : List J) (nodup : basis.Nodup) (complete : ∀ j, j ∈ basis) :
    ∃ sectionMap : (J → Rat) → C.Homology,
      (∀ f, read (sectionMap f) = f) ∧
      (∀ f a g, sectionMap (fun j => f j - a * g j) = C.combineClasses (sectionMap f) a (sectionMap g)) := by
  classical
  have liftBasis (k : J) : ∃ z : C.Cycle, read (C.classOf z) = fun j => if k = j then 1 else 0 := by
    obtain ⟨u, hu⟩ := onto (fun j => if k = j then 1 else 0)
    revert hu
    exact Quotient.inductionOn u (fun z hz => ⟨z, hz⟩)
  let lift (k : J) := Classical.choose (liftBasis k)
  refine ⟨fun f => C.classOf (C.weightedCycles lift f basis), ?_, ?_⟩
  · intro f
    funext j
    rw [C.weightedCycles_read lift read linear]
    simp only [lift, Classical.choose_spec (liftBasis _)]
    exact sum_basis_coordinate basis nodup j (complete j) f
  · intro f a g
    simp only [C.combineClasses_classOf, C.weightedCycles_combine]

end Complex

namespace ShortExact

variable {A B C : Complex} (s : ShortExact A B C) {I J : Type}

/-- Split the homology short exact sequence by lifting a finite kernel basis. -/
theorem finiteCoordinates (cokernel : LinearCoordinates s.Cokernel I s.combineCokernel)
    (kernel : LinearCoordinates s.Kernel J s.combineKernel)
    (basis : List J) (nodup : basis.Nodup) (complete : ∀ j, j ∈ basis) :
    Nonempty (LinearCoordinates C.Homology (I ⊕ J) C.combineClasses) := by
  let read (u : C.Homology) := kernel.read (s.homologyToKernel u)
  have readLinear (u : C.Homology) (a : Rat) (v : C.Homology) (j : J) :
      read (C.combineClasses u a v) j = read u j - a * read v j := by
    simp only [read, s.homologyToKernel_combine, kernel.read_combine]
  have readOnto : Function.Surjective read := kernel.surjective.comp s.homologyToKernel_surjective
  obtain ⟨sectionMap, sectionRead, sectionLinear⟩ :=
    C.sectionOfCoordinates read readOnto readLinear basis nodup complete
  have readZero (u : C.Homology) : read u = (fun _ => 0) ↔ ∃ z, s.cokernelToHomology z = u := by
    have zero : read C.zeroClass = fun _ => 0 := by
      funext j
      have atZero := readLinear C.zeroClass 1 C.zeroClass j
      simpa [Rat.one_mul, Rat.sub_self] using atZero
    rw [← zero, show read u = read C.zeroClass ↔
      (s.homologyToKernel u).val = (s.homologyToKernel C.zeroClass).val from
      ⟨fun h => congrArg Subtype.val (kernel.injective h),
        fun h => congrArg kernel.read (Subtype.ext h)⟩]
    change (s.homologyToKernel u).val = s.connecting C.zeroClass ↔ _
    rw [s.connecting_zero, s.homologyToKernel_zero_iff]
  let assemble (f : I ⊕ J → Rat) :=
    C.combineClasses (s.cokernelToHomology (cokernel.write (fun i => f (.inl i)))) (-1)
      (sectionMap (fun j => f (.inr j)))
  have readAssemble (f : I ⊕ J → Rat) : read (assemble f) = fun j => f (.inr j) := by
    funext j
    have first := (readZero (s.cokernelToHomology _)).mpr ⟨cokernel.write (fun i => f (.inl i)), rfl⟩
    change read (C.combineClasses (s.cokernelToHomology (cokernel.write (fun i => f (.inl i)))) (-1)
      (sectionMap (fun j => f (.inr j)))) j = f (.inr j)
    rw [readLinear, congrFun first j, congrFun (sectionRead _) j,
      Rat.neg_mul, Rat.one_mul, Rat.sub_eq_add_neg, Rat.neg_neg, Rat.zero_add]
  refine ⟨LinearCoordinates.ofWriter assemble ?_ ?_ ?_⟩
  · intro f g same
    have right : (fun j => f (.inr j)) = fun j => g (.inr j) :=
      (readAssemble f).symm.trans ((congrArg read same).trans (readAssemble g))
    have left := congrArg (fun u => C.combineClasses u 1 (sectionMap (fun j => g (.inr j)))) same
    simp only [assemble, right] at left
    have atMinusOne (u v : C.Homology) :
        C.combineClasses (C.combineClasses u (-1) v) 1 v = u :=
      C.combineClasses_cancel u v (-1)
    rw [atMinusOne, atMinusOne] at left
    have first := congrArg cokernel.read (s.cokernelToHomology_injective left)
    rw [cokernel.read_write, cokernel.read_write] at first
    funext x
    cases x with
    | inl i => exact congrFun first i
    | inr j => exact congrFun right j
  · intro u
    let remainder := C.combineClasses u 1 (sectionMap (read u))
    have readRemainder : read remainder = fun _ => 0 := by
      funext j
      change read (C.combineClasses u 1 (sectionMap (read u))) j = 0
      rw [readLinear, congrFun (sectionRead (read u)) j, Rat.one_mul, Rat.sub_self]
    obtain ⟨z, hz⟩ := (readZero remainder).mp readRemainder
    refine ⟨Sum.elim (cokernel.read z) (read u), ?_⟩
    change C.combineClasses (s.cokernelToHomology (cokernel.write (cokernel.read z))) (-1)
      (sectionMap (read u)) = u
    rw [cokernel.write_read, hz]
    exact C.combineClasses_cancel u _ 1
  · intro f a g
    simp only [assemble, cokernel.write_combine, s.cokernelToHomology_combine, sectionLinear]
    exact (C.combineClasses_interchange _ _ _ _ (-1) a).symm

end ShortExact

end Jones.Khovanov.RationalHomology
