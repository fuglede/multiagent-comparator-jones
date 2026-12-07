import Proofs.KhovanovUnreducedSaddle

/-! The two marked labels give the ordinary reduced-to-unreduced
short exact sequence on braid cochains over F₂. -/

namespace Jones.Khovanov.UnreducedCube

open Pivot Linearization

variable {n : Nat} {word : BraidWord n}

private theorem mark_one_differential (s : ConcreteCube.State word) :
    ((differential word (s, false)).filter fun t => !t.2).Perm
      ((LinearizedCube.differential word s).map fun t => (t, false)) := by
  change (((List.finRange word.length).flatMap fun i => edge i (s, false)).filter fun t => !t.2).Perm
    (((List.finRange word.length).flatMap fun i => ConcreteCube.edge i s).map fun t => (t, false))
  rw [List.filter_flatMap, List.map_flatMap]
  induction List.finRange word.length with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.flatMap_cons]
    exact (mark_one_edge s i).append ih

private theorem coefficient_mark_one (s t : ConcreteCube.State word) :
    coefficient (differential word (s, false)) (t, false) =
      coefficient (LinearizedCube.differential word s) t := by
  have filtered : coefficient (differential word (s, false)) (t, false) =
      coefficient ((differential word (s, false)).filter fun a => !a.2) (t, false) := by
    rw [coefficient_count, coefficient_count, List.count_filter (p := fun a : State word => !a.2) (by rfl)]
  rw [filtered]
  unfold coefficient
  rw [sum_perm (mark_one_differential s), sum_map_eq]
  apply sum_congr
  intro r _
  exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])

private theorem coefficient_mark_cross (s t : ConcreteCube.State word) :
    coefficient (differential word (s, true)) (t, false) = false := by
  unfold coefficient
  rw [sum_perm (marked_differential s), sum_map_eq]
  calc
    _ = sum (LinearizedCube.differential word s) (fun _ => false) := by
      apply sum_congr
      intro r _
      exact Bool.eq_false_iff.mpr (fun equality => Bool.false_ne_true
        (congrArg Prod.snd (beq_iff_eq.mp equality).symm))
    _ = false := sum_false _

/-- Take the marked-1 component of an unreduced vector. -/
def quotientVector (v : Vector (State word)) : Vector (ConcreteCube.State word) :=
  fun s => v (s, false)

/-- Lift a reduced vector to the marked-1 component. This is a linear
section of the quotient. -/
def liftVector (v : Vector (ConcreteCube.State word)) : Vector (State word) :=
  fun s => !s.2 && v s.1

theorem quotient_chain (v : Vector (State word)) :
    quotientVector ((complex word).d v) = (LinearizedCube.complex word).d (quotientVector v) := by
  funext t
  change sum ((ConcreteCube.states word).flatMap fun s => [(s, false), (s, true)])
    (fun s => v s && coefficient (differential word s) (t, false)) =
      sum (ConcreteCube.states word) (fun s => v (s, false) && coefficient (LinearizedCube.differential word s) t)
  rw [sum_flatMap]
  apply sum_congr
  intro s _
  simp [sum_cons, coefficient_mark_one, coefficient_mark_cross]

theorem quotient_include (v : Vector (ConcreteCube.State word)) :
    quotientVector (includeVector v) = zero := rfl

theorem quotient_lift (v : Vector (ConcreteCube.State word)) :
    quotientVector (liftVector v) = v := rfl

private theorem lift_zero : liftVector (zero : Vector (ConcreteCube.State word)) = zero := by
  funext t
  exact Bool.and_false (!t.2)

theorem includeVector_injective :
    Function.Injective (includeVector : Vector (ConcreteCube.State word) → Vector (State word)) := by
  intro u v equality
  funext s
  exact congrFun equality (s, true)

/-- The kernel of the quotient is exactly the image of the inclusion. -/
theorem quotient_zero_iff (v : Vector (State word)) :
    quotientVector v = zero ↔ ∃ w, includeVector w = v := by
  constructor
  · intro inKernel
    refine ⟨fun s => v (s, true), ?_⟩
    funext t
    obtain ⟨s, label⟩ := t
    cases label
    · exact (congrFun inKernel s).symm
    · rfl
  · rintro ⟨w, rfl⟩
    exact quotient_include w

/-- The off-diagonal differential from the marked-1 lift to the
marked-X summand is the connecting map on cochains. -/
def connecting (v : Vector (ConcreteCube.State word)) : Vector (ConcreteCube.State word) :=
  fun t => (complex word).d (liftVector v) (t, true)

theorem differential_lift (v : Vector (ConcreteCube.State word)) :
    (complex word).d (liftVector v) =
      add (liftVector ((LinearizedCube.complex word).d v)) (includeVector (connecting v)) := by
  funext t
  obtain ⟨s, label⟩ := t
  cases label
  · simpa only [add, liftVector, includeVector, quotientVector, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.xor_false]
      using congrFun ((quotient_chain (liftVector v)).trans (congrArg (LinearizedCube.complex word).d (quotient_lift v))) s
  · simp [add, liftVector, includeVector, connecting]

theorem connecting_commutes (v : Vector (ConcreteCube.State word)) :
    connecting ((LinearizedCube.complex word).d v) = (LinearizedCube.complex word).d (connecting v) := by
  have square := (complex word).square_zero (liftVector v)
  rw [differential_lift, (complex word).map_add, differential_lift (v := ((LinearizedCube.complex word).d v)),
    (LinearizedCube.complex word).square_zero, include_chain] at square
  funext s
  have atMarked := congrFun square (s, true)
  simp only [add, liftVector, includeVector, Bool.not_true, Bool.false_and, Bool.true_and,
    Bool.false_xor, zero] at atMarked
  cases a : connecting ((LinearizedCube.complex word).d v) s <;>
    cases b : (LinearizedCube.complex word).d (connecting v) s <;> simp_all

theorem connecting_zero : connecting (zero : Vector (ConcreteCube.State word)) = zero := by
  funext s
  unfold connecting
  rw [lift_zero, (complex word).map_zero]
  rfl

/-- The connecting map on reduced homology, obtained by lifting to
marked 1, taking the unreduced differential, and reading the marked-X part. -/
def connectingHomology (word : BraidWord n) :
    (LinearizedCube.complex word).Homology → (LinearizedCube.complex word).Homology :=
  Quotient.lift (fun z => Quotient.mk _ ⟨connecting z.val, by
    rw [← connecting_commutes, z.property, connecting_zero]⟩) (by
    rintro u v ⟨w, boundary⟩
    apply Quotient.sound
    refine ⟨connecting w, ?_⟩
    change (LinearizedCube.complex word).d (connecting w) = add (connecting u.val) (connecting v.val)
    rw [← connecting_commutes, boundary]
    have liftAdd : liftVector (add u.val v.val) = add (liftVector u.val) (liftVector v.val) := by
      funext t
      exact Bool.and_xor_distrib_left (!t.2) (u.val t.1) (v.val t.1)
    funext s
    simp only [connecting, liftAdd, (complex word).map_add, add])

private theorem vector_by_mark (v : Vector (State word)) :
    v = add (liftVector (quotientVector v)) (includeVector (fun s => v (s, true))) := by
  funext t
  obtain ⟨s, label⟩ := t
  cases label <;> simp [add, liftVector, quotientVector, includeVector]

private theorem differential_by_mark (u v : Vector (ConcreteCube.State word)) :
    (complex word).d (add (liftVector u) (includeVector v)) =
      add (liftVector ((LinearizedCube.complex word).d u))
        (includeVector (add (connecting u) ((LinearizedCube.complex word).d v))) := by
  rw [(complex word).map_add, differential_lift, include_chain, add_assoc]
  funext t
  simp only [add, includeVector, Bool.and_xor_distrib_left]

/-- Exactness on homology at the reduced source of the marked-X
inclusion. A class dies under inclusion precisely when it is a
connecting-image class. -/
theorem includeHomology_eq_zero_iff (h : (LinearizedCube.complex word).Homology) :
    includeHomology word h = (complex word).zeroClass ↔
      ∃ z, connectingHomology word z = h := by
  refine Quotient.inductionOn h ?_
  intro u
  constructor
  · intro dies
    obtain ⟨w, hw⟩ := Quotient.exact dies
    change (complex word).d w = add (includeVector u.val) zero at hw
    rw [add_zero] at hw
    let z := quotientVector w
    let y : Vector (ConcreteCube.State word) := fun s => w (s, true)
    have closed : (LinearizedCube.complex word).d z = zero := by
      change (LinearizedCube.complex word).d (quotientVector w) = zero
      rw [← quotient_chain, hw, quotient_include]
    refine ⟨Quotient.mk _ ⟨z, closed⟩, ?_⟩
    apply Quotient.sound
    refine ⟨y, ?_⟩
    change (LinearizedCube.complex word).d y = add (connecting z) u.val
    have blocks : add (liftVector ((LinearizedCube.complex word).d z))
        (includeVector (add (connecting z) ((LinearizedCube.complex word).d y))) = includeVector u.val :=
      ((congrArg (complex word).d (vector_by_mark w)).trans (differential_by_mark z y)).symm.trans hw
    funext t
    have atMarked := congrFun blocks (t, true)
    simp only [add, liftVector, includeVector, Bool.not_true, Bool.false_and,
      Bool.true_and, Bool.false_xor] at atMarked
    change (LinearizedCube.complex word).d y t = (connecting z t ^^ u.val t)
    cases a : connecting z t <;> cases b : (LinearizedCube.complex word).d y t <;> simp_all
  · rintro ⟨z, connects⟩
    revert connects
    refine Quotient.inductionOn z ?_
    intro z connects
    obtain ⟨y, boundary⟩ := Quotient.exact connects
    change (LinearizedCube.complex word).d y = add (connecting z.val) u.val at boundary
    apply Quotient.sound
    refine ⟨add (liftVector z.val) (includeVector y), ?_⟩
    change (complex word).d (add (liftVector z.val) (includeVector y)) = add (includeVector u.val) zero
    rw [differential_by_mark, z.property, lift_zero, zero_add, boundary, ← add_assoc, add_self, zero_add, add_zero]

/-- The marked-X inclusion is injective on homology exactly when the
connecting map vanishes. -/
theorem includeHomology_injective_iff :
    Function.Injective (includeHomology word) ↔
      ∀ z, connectingHomology word z = (LinearizedCube.complex word).zeroClass := by
  constructor
  · intro injective z
    apply injective
    rw [includeHomology_zero]
    exact (includeHomology_eq_zero_iff _).mpr ⟨z, rfl⟩
  · intro vanishes u v
    refine Quotient.inductionOn₂ u v ?_
    intro a b equal
    obtain ⟨w, boundary⟩ := Quotient.exact equal
    change (complex word).d w = add (includeVector a.val) (includeVector b.val) at boundary
    let c : (LinearizedCube.complex word).Cycle :=
      ⟨add a.val b.val, by rw [(LinearizedCube.complex word).map_add, a.property, b.property, add_zero]⟩
    let h : (LinearizedCube.complex word).Homology := Quotient.mk _ c
    have killed : includeHomology word h = (complex word).zeroClass := by
      apply Quotient.sound
      refine ⟨w, ?_⟩
      change (complex word).d w = add (includeVector (add a.val b.val)) zero
      rw [boundary, add_zero]
      funext t
      exact (Bool.and_xor_distrib_left t.2 (a.val t.1) (b.val t.1)).symm
    obtain ⟨z, represented⟩ := (includeHomology_eq_zero_iff h).mp killed
    obtain ⟨y, boundary'⟩ := Quotient.exact (represented.symm.trans (vanishes z))
    apply Quotient.sound
    refine ⟨y, ?_⟩
    change (LinearizedCube.complex word).d y = add (add a.val b.val) zero at boundary'
    exact boundary'.trans (add_zero _)

/-- A chain homotopy from the connecting map to zero provides a
certificate that the marked-X inclusion is injective on homology. -/
theorem includeHomology_injective_of_nullhomotopy
    (homotopy : Vector (ConcreteCube.State word) → Vector (ConcreteCube.State word))
    (zeroHomotopy : homotopy zero = zero)
    (identity : ∀ v, connecting v =
      add ((LinearizedCube.complex word).d (homotopy v)) (homotopy ((LinearizedCube.complex word).d v))) :
    Function.Injective (includeHomology word) := by
  apply includeHomology_injective_iff.mpr
  intro h
  refine Quotient.inductionOn h ?_
  intro z
  apply Quotient.sound
  refine ⟨homotopy z.val, ?_⟩
  change (LinearizedCube.complex word).d (homotopy z.val) = add (connecting z.val) zero
  rw [identity, z.property, zeroHomotopy, add_zero, add_zero]

end Jones.Khovanov.UnreducedCube
