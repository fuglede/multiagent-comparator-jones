import Proofs.KhovanovInverseCancellationLower
import Proofs.BarNatanReducedModel
import Proofs.KhovanovAssociatedGraded

/-! Cancel the two homogeneous pivots for a leading inverse crossing pair. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ConcreteCube Pivot Linearization
open BarNatanBasisChange (changeCube changeCube_add changeCube_involutive)
open BarNatanConjugation (fiber mem_fiber monomialComplex quantumFiltered monomial_filtered
  changeCube_eq_transform transform intertwines_differential)
open BarNatanConcreteSaddles (edgeCoefficient_iff extendWith)
open Classical

noncomputable section

variable {n : Nat} (i : Fin n) (sign : Sign) (w : BraidWord n)

private abbrev Node := PairState i sign w
private abbrev Cochain := Pivot.Vector (Node i sign w)
private abbrev differential := (monomialComplex (pairWord i sign w)).d
private abbrev oldDifferential := (monomialComplex w).d

private theorem monomial_d_changeCube {a : BraidWord n} (u : Pivot.Vector (State a)) :
    (monomialComplex a).d (changeCube u) = changeCube (BarNatan.differential u) := by
  have pair := congrArg changeCube (intertwines_differential (changeCube u))
  change extendWith BarNatanConcreteSaddles.deformedRule (changeCube u) = _
  simpa only [changeCube_involutive] using pair

private theorem changeCube_monomial_d {a : BraidWord n} (u : Pivot.Vector (State a)) :
    changeCube ((monomialComplex a).d u) = BarNatan.differential (changeCube u) :=
  intertwines_differential u

private theorem keepLower_change (v : Cochain i sign w) :
    changeCube (keepLower i sign w v) = keepLower i sign w (changeCube v) := by
  funext t
  rw [changeCube_eq_transform]
  by_cases lower : Lower i sign w t
  · rw [keepLower, ite_eq_left lower, changeCube_eq_transform, transform, transform]
    apply sum_congr
    intro s member
    have same := mem_fiber.mp member
    have other : Lower i sign w s := by unfold Lower at lower ⊢; simpa only [same] using lower
    simp [keepLower, other]
  · rw [keepLower, ite_eq_right lower, transform, ← sum_false (fiber (pairWord i sign w) t.bits)]
    apply sum_congr
    intro s member
    have same := mem_fiber.mp member
    have other : ¬ Lower i sign w s := by unfold Lower at lower ⊢; simpa only [same] using lower
    simp [keepLower, other]

private theorem lower_pivot (v : Cochain i sign w) :
    readLowerCircleX i sign w (differential i sign w v) =
      add (keepLower i sign w v) (keepLower i sign w (differential i sign w (readLowerCircleX i sign w v))) := by
  have fact := congrArg changeCube (foldLowerCircle_differential i sign w (changeCube v))
  rw [← changeCube_monomial_d v] at fact
  simpa only [changeCube_add, keepLower_change, foldLowerCircle_change, changeCube_involutive,
    ← monomial_d_changeCube] using fact

private theorem upper_pivot (v : Cochain i sign w) (support : keepUpper i sign w v = v) :
    differential i sign w (includeCircleOne i sign w v) =
      add v (includeCircleOne i sign w (differential i sign w v)) := by
  have diagonalSupport : keepUpper i sign w (changeCube v) = changeCube v := by
    rw [← keepUpper_change, support]
  have fact := congrArg changeCube (duplicateCircle_differential i sign w (changeCube v) diagonalSupport)
  rw [← monomial_d_changeCube, duplicateCircle_change, changeCube_involutive, changeCube_add,
    changeCube_involutive, duplicateCircle_change, ← monomial_d_changeCube, changeCube_involutive] at fact
  exact fact

private theorem through_pivot (v : Pivot.Vector (State w)) :
    differential i sign w (includeThrough i sign w v) =
      add (includeThrough i sign w (oldDifferential w v))
        (keepUpper i sign w (differential i sign w (includeThrough i sign w v))) := by
  have fact := congrArg changeCube (includeThrough_differential i sign w (changeCube v))
  rw [← monomial_d_changeCube, includeThrough_change, changeCube_involutive, changeCube_add,
    includeThrough_change, ← monomial_d_changeCube, changeCube_involutive, keepUpper_change,
    ← monomial_d_changeCube, includeThrough_change, changeCube_involutive] at fact
  exact fact

private def localHeight (s : Node i sign w) : Nat :=
  (s.bits (positiveIndex sign)).toNat + (s.bits (negativeIndex sign)).toNat

private theorem local_height_zero (s : Node i sign w) : localHeight i sign w s = 0 ↔ Lower i sign w s := by
  rw [lower_iff_bits]
  cases a : s.bits (positiveIndex sign) <;> cases b : s.bits (negativeIndex sign) <;> simp [localHeight, a, b]

private theorem local_height_two (s : Node i sign w) : localHeight i sign w s = 2 ↔ Upper i sign w s := by
  rw [Upper, upper_iff_bits sign]
  cases a : s.bits (positiveIndex sign) <;> cases b : s.bits (negativeIndex sign) <;> simp [localHeight, a, b]

private theorem localHeight_step {s t : Node i sign w} {j : Fin (pairWord i sign w).length}
    (enabled : s.bits j = false) (raised : t.bits = ConcreteCube.raise s.bits j) :
    localHeight i sign w t = localHeight i sign w s ∨ localHeight i sign w t = localHeight i sign w s + 1 := by
  unfold localHeight
  rw [raised]
  by_cases atPositive : j = positiveIndex sign
  · subst j
    right
    rw [ConcreteCube.raise_same, ConcreteCube.raise_other _ (Ne.symm (positive_ne_negative sign)), enabled]
    cases s.bits (negativeIndex sign) <;> rfl
  · by_cases atNegative : j = negativeIndex sign
    · subst j
      right
      rw [ConcreteCube.raise_same, ConcreteCube.raise_other _ (positive_ne_negative sign), enabled]
      cases s.bits (positiveIndex sign) <;> rfl
    · left
      rw [ConcreteCube.raise_other _ (Ne.symm atPositive), ConcreteCube.raise_other _ (Ne.symm atNegative)]

private theorem differential_localSupport (v : Cochain i sign w) (t : Node i sign w)
    (vanish : ∀ s, localHeight i sign w t = localHeight i sign w s ∨
      localHeight i sign w t = localHeight i sign w s + 1 → v s = false) :
    differential i sign w v t = false := by
  change extendWith BarNatanConcreteSaddles.deformedRule v t = false
  rw [extendWith, ← sum_false (states (pairWord i sign w))]
  apply sum_congr
  intro s _
  rw [← sum_false (List.finRange (pairWord i sign w).length)]
  apply sum_congr
  intro j _
  by_cases entry : BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule j s t = true
  · obtain ⟨enabled, raised, _⟩ := (edgeCoefficient_iff _ _ _ _).mp entry
    rw [vanish s (localHeight_step i sign w enabled raised), Bool.false_and]
  · rw [Bool.eq_false_iff.mpr entry, Bool.and_false]

private theorem d_lower_upper_zero (v : Cochain i sign w) :
    keepUpper i sign w (differential i sign w (keepLower i sign w v)) = zero := by
  funext t
  by_cases upper : Upper i sign w t
  · rw [keepUpper, ite_eq_left upper]
    apply differential_localSupport
    intro s possible
    have two := (local_height_two i sign w t).mpr upper
    have no : ¬ Lower i sign w s := fun lower => by
      have empty := (local_height_zero i sign w s).mpr lower
      omega
    simp [keepLower, no]
  · simp [keepUpper, upper, zero]

private theorem keepUpper_d (v : Cochain i sign w) (support : keepUpper i sign w v = v) :
    keepUpper i sign w (differential i sign w v) = differential i sign w v := by
  funext t
  by_cases upper : Upper i sign w t
  · simp [keepUpper, upper]
  · rw [keepUpper, ite_eq_right upper]
    symm
    apply differential_localSupport
    intro s possible
    have bound : localHeight i sign w t ≤ 2 := by
      unfold localHeight
      cases t.bits (positiveIndex sign) <;> cases t.bits (negativeIndex sign) <;> decide
    have no : ¬ Upper i sign w s := fun hs => by
      have two := (local_height_two i sign w s).mpr hs
      exact upper ((local_height_two i sign w t).mp (by omega))
    have atS := congrFun support s
    simpa [keepUpper, no] using atS.symm

private theorem lower_not_upper {s : Node i sign w} (lower : Lower i sign w s) : ¬ Upper i sign w s := by
  intro upper
  exact Bool.false_ne_true (((lower_iff_bits i sign w s).mp lower).1.symm.trans ((upper_iff_bits sign _).mp upper).1)

private theorem caps_not_lower {s : Node i sign w} (caps : DoubleCap i sign w s) : ¬ Lower i sign w s := by
  intro lower
  exact Bool.false_ne_true (((lower_iff_bits i sign w s).mp lower).1.symm.trans ((cap_iff_bits sign _).mp caps).1)

private theorem caps_not_upper {s : Node i sign w} (caps : DoubleCap i sign w s) : ¬ Upper i sign w s := by
  intro upper
  exact Bool.false_ne_true (((cap_iff_bits sign _).mp caps).2.symm.trans ((upper_iff_bits sign _).mp upper).2)

private theorem through_not_lower {s : Node i sign w} (through : Through i sign w s) : ¬ Lower i sign w s := by
  intro lower
  exact Bool.false_ne_true (((lower_iff_bits i sign w s).mp lower).2.symm.trans ((vertical_iff_bits sign _).mp through).2)

private theorem through_not_upper {s : Node i sign w} (through : Through i sign w s) : ¬ Upper i sign w s := by
  intro upper
  exact Bool.false_ne_true (((vertical_iff_bits sign _).mp through).1.symm.trans ((upper_iff_bits sign _).mp upper).1)

private theorem caps_not_through {s : Node i sign w} (caps : DoubleCap i sign w s) : ¬ Through i sign w s := by
  intro through
  exact Bool.false_ne_true (((vertical_iff_bits sign _).mp through).1.symm.trans ((cap_iff_bits sign _).mp caps).1)

private theorem no_lower_d (v : Cochain i sign w) (support : keepLower i sign w v = zero) :
    keepLower i sign w (differential i sign w v) = zero := by
  funext t
  by_cases lower : Lower i sign w t
  · rw [keepLower, ite_eq_left lower]
    apply differential_localSupport
    intro s possible
    have h := (local_height_zero i sign w t).mpr lower
    have source := (local_height_zero i sign w s).mp (by omega)
    simpa [keepLower, source, zero] using congrFun support s
  · simp [keepLower, lower, zero]

private theorem upper_idempotent (v : Cochain i sign w) :
    keepUpper i sign w (keepUpper i sign w v) = keepUpper i sign w v := by
  funext s
  by_cases upper : Upper i sign w s <;> simp [keepUpper, upper]

private theorem lower_read_fixed (v : Cochain i sign w) :
    keepLower i sign w (readLowerCircleX i sign w v) = readLowerCircleX i sign w v := by
  funext s
  by_cases lower : Lower i sign w s <;> simp [keepLower, readLowerCircleX, lower]

private theorem readLower_upper_zero (v : Cochain i sign w) :
    readLowerCircleX i sign w (keepUpper i sign w v) = zero := by
  funext s
  by_cases lower : Lower i sign w s
  · rw [readLowerCircleX, dite_eq_left lower, keepUpper,
      ite_eq_right (caps_not_upper i sign w (addLowerCircle_caps i sign w s lower true))]
    rfl
  · simp [readLowerCircleX, lower, zero]

private theorem no_lower_insertCircle (v : Cochain i sign w) :
    keepLower i sign w (includeCircleOne i sign w v) = zero := by
  funext s
  by_cases cap : DoubleCap i sign w s
  · simp [keepLower, caps_not_lower i sign w cap, zero]
  · simp [keepLower, includeCircleOne, cap, zero]

private theorem no_upper_insertCircle (v : Cochain i sign w) :
    keepUpper i sign w (includeCircleOne i sign w v) = zero := by
  funext s
  by_cases cap : DoubleCap i sign w s
  · simp [keepUpper, caps_not_upper i sign w cap, zero]
  · simp [keepUpper, includeCircleOne, cap, zero]

private theorem no_x_insertCircle (v : Cochain i sign w) :
    readLowerCircleX i sign w (includeCircleOne i sign w v) = zero := by
  funext s
  by_cases lower : Lower i sign w s
  · simp [readLowerCircleX, lower, includeCircleOne, zero]
  · simp [readLowerCircleX, lower, zero]

private theorem no_upper_keepLower (v : Cochain i sign w) :
    keepUpper i sign w (keepLower i sign w v) = zero := by
  funext s
  by_cases lower : Lower i sign w s <;> simp [keepUpper, keepLower, lower, lower_not_upper i sign w, zero]

private theorem no_lower_keepUpper (v : Cochain i sign w) :
    keepLower i sign w (keepUpper i sign w v) = zero := by
  funext s
  by_cases lower : Lower i sign w s <;> simp [keepUpper, keepLower, lower, lower_not_upper i sign w, zero]

private theorem readLower_keepLower_zero (v : Cochain i sign w) :
    readLowerCircleX i sign w (keepLower i sign w v) = zero := by
  funext s
  by_cases lower : Lower i sign w s
  · simp [readLowerCircleX, lower, keepLower, caps_not_lower i sign w (addLowerCircle_caps i sign w s lower true), zero]
  · simp [readLowerCircleX, lower, zero]

private theorem keepLower_add (u v : Cochain i sign w) :
    keepLower i sign w (add u v) = add (keepLower i sign w u) (keepLower i sign w v) := by
  funext s
  by_cases lower : Lower i sign w s <;> simp [keepLower, add, lower]

private theorem keepUpper_add (u v : Cochain i sign w) :
    keepUpper i sign w (add u v) = add (keepUpper i sign w u) (keepUpper i sign w v) := by
  funext s
  by_cases upper : Upper i sign w s <;> simp [keepUpper, add, upper]

private theorem readLower_add (u v : Cochain i sign w) :
    readLowerCircleX i sign w (add u v) = add (readLowerCircleX i sign w u) (readLowerCircleX i sign w v) := by
  funext s
  by_cases lower : Lower i sign w s <;> simp [readLowerCircleX, add, lower]

private theorem insertCircle_add (u v : Cochain i sign w) :
    includeCircleOne i sign w (add u v) = add (includeCircleOne i sign w u) (includeCircleOne i sign w v) := by
  funext s
  by_cases caps : DoubleCap i sign w s <;> simp [includeCircleOne, add, caps, Bool.and_xor_distrib_left]

private theorem insertCircle_zero : includeCircleOne i sign w zero = zero := by
  funext s
  by_cases caps : DoubleCap i sign w s <;> simp [includeCircleOne, zero, caps]

private theorem keepLower_zero : keepLower i sign w zero = zero := by
  funext s
  by_cases lower : Lower i sign w s <;> simp [keepLower, zero, lower]

private theorem keepUpper_zero : keepUpper i sign w zero = zero := by
  funext s
  by_cases upper : Upper i sign w s <;> simp [keepUpper, zero, upper]

private theorem readLower_zero : readLowerCircleX i sign w zero = zero := by
  funext s
  by_cases lower : Lower i sign w s <;> simp [readLowerCircleX, zero, lower]

private abbrev circleInclusion (v : Cochain i sign w) : Cochain i sign w :=
  includeCircleOne i sign w (keepUpper i sign w v)

private instance {α : Type} : Std.Associative (add (α := α)) := ⟨add_assoc⟩
private instance {α : Type} : Std.Commutative (add (α := α)) := ⟨add_comm⟩

private def contraction (v : Cochain i sign w) : Cochain i sign w :=
  add (readLowerCircleX i sign w v) (circleInclusion i sign w v)

private def normalize (v : Cochain i sign w) : Cochain i sign w :=
  add v (add (differential i sign w (contraction i sign w v)) (contraction i sign w (differential i sign w v)))

private theorem differential_add (v z : Cochain i sign w) :
    differential i sign w (add v z) = add (differential i sign w v) (differential i sign w z) :=
  (monomialComplex (pairWord i sign w)).map_add v z

private theorem differential_zero : differential i sign w zero = zero :=
  (monomialComplex (pairWord i sign w)).map_zero

private theorem normalize_chain (v : Cochain i sign w) :
    differential i sign w (normalize i sign w v) = normalize i sign w (differential i sign w v) := by
  unfold normalize
  rw [differential_add, differential_add]
  unfold contraction
  simp only [circleInclusion, show ∀ x, differential i sign w (differential i sign w x) = zero from
    (monomialComplex (pairWord i sign w)).square_zero,
    readLower_zero, keepUpper_zero, insertCircle_zero, add_self, zero_add, add_zero]

private theorem contraction_zero : contraction i sign w zero = zero := by
  simp only [contraction, circleInclusion, readLower_zero, keepUpper_zero, insertCircle_zero, add_self]

private theorem contraction_add (v z : Cochain i sign w) :
    contraction i sign w (add v z) = add (contraction i sign w v) (contraction i sign w z) := by
  simp only [contraction, circleInclusion, readLower_add, keepUpper_add, insertCircle_add]
  ac_rfl

private theorem normalize_add (v z : Cochain i sign w) :
    normalize i sign w (add v z) = add (normalize i sign w v) (normalize i sign w z) := by
  simp only [normalize, contraction_add, differential_add]
  ac_rfl

private theorem lower_contraction (v : Cochain i sign w) :
    keepLower i sign w (contraction i sign w v) = readLowerCircleX i sign w v := by
  rw [contraction, keepLower_add, lower_read_fixed, no_lower_insertCircle, add_zero]

private theorem upper_contraction (v : Cochain i sign w) :
    keepUpper i sign w (contraction i sign w v) = zero := by
  rw [contraction, keepUpper_add, no_upper_insertCircle, add_zero,
    ← lower_read_fixed i sign w v, no_upper_keepLower]

private theorem readLower_contraction (v : Cochain i sign w) :
    readLowerCircleX i sign w (contraction i sign w v) = zero := by
  rw [contraction, readLower_add, no_x_insertCircle, add_zero,
    ← lower_read_fixed i sign w v, readLower_keepLower_zero]

private theorem normalize_lower (v : Cochain i sign w) :
    keepLower i sign w (normalize i sign w v) = zero := by
  rw [normalize, keepLower_add, keepLower_add, lower_contraction, lower_pivot,
    contraction, differential_add, keepLower_add, no_lower_d _ _ _ _ (no_lower_insertCircle i sign w _), add_zero]
  funext t
  simp [add, zero, Bool.xor_left_comm, Bool.xor_comm]

private theorem normalize_upper (v : Cochain i sign w) :
    keepUpper i sign w (normalize i sign w v) = zero := by
  rw [normalize, keepUpper_add, keepUpper_add, upper_contraction, add_zero, contraction, differential_add,
    keepUpper_add, ← lower_read_fixed i sign w v, d_lower_upper_zero, zero_add,
    upper_pivot _ _ _ _ (upper_idempotent i sign w v), keepUpper_add,
    upper_idempotent, no_upper_insertCircle, add_zero, add_self]

private theorem normalize_lowerCircle (v : Cochain i sign w) :
    readLowerCircleX i sign w (normalize i sign w v) = zero := by
  rw [normalize, readLower_add, readLower_add, readLower_contraction, add_zero, lower_pivot, lower_contraction,
    readLower_contraction, differential_zero, keepLower_zero, add_zero, add_self]

private theorem contraction_normalize (v : Cochain i sign w) :
    contraction i sign w (normalize i sign w v) = zero := by
  rw [contraction, circleInclusion, normalize_lowerCircle, normalize_upper, insertCircle_zero, add_self]

private theorem normalize_idempotent (v : Cochain i sign w) :
    normalize i sign w (normalize i sign w v) = normalize i sign w v := by
  conv => lhs; rw [normalize]
  rw [contraction_normalize, differential_zero, normalize_chain, contraction_normalize, add_self, add_zero]

private theorem normalize_keepUpper (v : Cochain i sign w) :
    normalize i sign w (keepUpper i sign w v) = zero := by
  have on v' (fixed : keepUpper i sign w v' = v') :
      contraction i sign w v' = includeCircleOne i sign w v' := by
    have off : readLowerCircleX i sign w v' = zero := by rw [← fixed, readLower_upper_zero]
    rw [contraction, circleInclusion, off, fixed, zero_add]
  rw [normalize, on _ (upper_idempotent i sign w v), upper_pivot _ _ _ _ (upper_idempotent i sign w v),
    on _ (keepUpper_d _ _ _ _ (upper_idempotent i sign w v))]
  funext t
  simp [add, zero, Bool.xor_left_comm, Bool.xor_comm]

private theorem normalize_circleInclusion (v : Cochain i sign w) :
    normalize i sign w (circleInclusion i sign w v) = zero := by
  have off u : contraction i sign w (includeCircleOne i sign w u) = zero := by
    rw [contraction, circleInclusion, no_x_insertCircle, no_upper_insertCircle, insertCircle_zero, add_self]
  rw [normalize, off, differential_zero, zero_add, upper_pivot _ _ _ _ (upper_idempotent i sign w v),
    contraction_add, off, add_zero, contraction, readLower_upper_zero, zero_add]
  simp only [circleInclusion, upper_idempotent, add_self]

private def readThrough (v : Cochain i sign w) : Pivot.Vector (State w) :=
  fun s => v (throughState i sign w s)

private def readUpperCircleOne (v : Cochain i sign w) : Cochain i sign w :=
  fun s => if upper : Upper i sign w s then v (addCircle i sign w s upper false) else false

private theorem upper_readOne (v : Cochain i sign w) :
    keepUpper i sign w (readUpperCircleOne i sign w v) = readUpperCircleOne i sign w v := by
  funext t
  by_cases upper : Upper i sign w t <;> simp [keepUpper, readUpperCircleOne, upper]

private theorem readThrough_insertCircle (v : Cochain i sign w) :
    readThrough i sign w (includeCircleOne i sign w v) = zero := by
  funext s
  have no : ¬ DoubleCap i sign w (throughState i sign w s) :=
    fun caps => caps_not_through i sign w caps (throughState_through i sign w s)
  simp [readThrough, includeCircleOne, no, zero]

private theorem readThrough_keepUpper (v : Cochain i sign w) :
    readThrough i sign w (keepUpper i sign w v) = zero := by
  funext s
  simp [readThrough, keepUpper, through_not_upper i sign w (throughState_through i sign w s), zero]

private theorem readThrough_includeThrough (v : Pivot.Vector (State w)) :
    readThrough i sign w (includeThrough i sign w v) = v :=
  funext (includeThrough_at i sign w v)

private theorem readThrough_add (v z : Cochain i sign w) :
    readThrough i sign w (add v z) = add (readThrough i sign w v) (readThrough i sign w z) := rfl

private theorem includeThrough_add (v z : Pivot.Vector (State w)) :
    includeThrough i sign w (add v z) = add (includeThrough i sign w v) (includeThrough i sign w z) := by
  funext t
  by_cases through : Through i sign w t <;> simp [includeThrough, add, through]

private theorem normalize_decompose (v : Cochain i sign w) :
    normalize i sign w v =
      add (includeThrough i sign w (readThrough i sign w (normalize i sign w v)))
        (includeCircleOne i sign w (readUpperCircleOne i sign w (normalize i sign w v))) := by
  let u := normalize i sign w v
  funext s
  change u s = _
  rcases sector_cases i sign w s with lower | through | cap | upper
  · have off : u s = false := by
      simpa only [keepLower, lower, ite_true, zero] using congrFun (normalize_lower i sign w v) s
    have notThrough : ¬ Through i sign w s := fun t => through_not_lower i sign w t lower
    have notCaps : ¬ DoubleCap i sign w s := fun cap => caps_not_lower i sign w cap lower
    simp [off, add, includeThrough, includeCircleOne, notThrough, notCaps]
  · have notCaps : ¬ DoubleCap i sign w s := fun cap => caps_not_through i sign w cap through
    simp [add, includeThrough, includeCircleOne, through, notCaps, readThrough, u]
  · have notThrough := caps_not_through i sign w cap
    cases label : interiorLabel i sign w s
    · have comeBack := add_removeCircle i sign w s cap
      rw [label] at comeBack
      simp [add, includeThrough, notThrough, includeCircleOne, cap, readUpperCircleOne, label, comeBack, u]
    · have comeBack := add_removeLowerCircle i sign w s cap
      rw [label] at comeBack
      have off : u s = false := by
        have fact := congrFun (normalize_lowerCircle i sign w v) (removeLowerCircle i sign w s cap)
        simpa [readLowerCircleX, comeBack, zero] using fact
      simp [add, includeThrough, notThrough, includeCircleOne, cap, label, off]
  · have off : u s = false := by
      simpa only [keepUpper, upper, ite_true, zero] using congrFun (normalize_upper i sign w v) s
    have notThrough : ¬ Through i sign w s := fun t => through_not_upper i sign w t upper
    have notCaps : ¬ DoubleCap i sign w s := fun cap => caps_not_upper i sign w cap upper
    simp [off, add, includeThrough, includeCircleOne, notThrough, notCaps]

private theorem keepUpper_includeThrough_zero (v : Pivot.Vector (State w)) :
    keepUpper i sign w (includeThrough i sign w v) = zero := by
  funext t
  by_cases upper : Upper i sign w t
  · have no : ¬ Through i sign w t := fun tr => through_not_upper i sign w tr upper
    simp [keepUpper, upper, includeThrough, no, zero]
  · simp [keepUpper, upper, zero]

private theorem contraction_includeThrough (v : Pivot.Vector (State w)) :
    contraction i sign w (includeThrough i sign w v) = zero := by
  unfold contraction circleInclusion
  rw [keepUpper_includeThrough_zero, insertCircle_zero, add_zero]
  funext t
  by_cases lower : Lower i sign w t
  · have no := caps_not_through i sign w (addLowerCircle_caps i sign w t lower true)
    simp [readLowerCircleX, lower, includeThrough, no, zero]
  · simp [readLowerCircleX, lower, zero]

private theorem contraction_keepUpper (v : Cochain i sign w) :
    contraction i sign w (keepUpper i sign w v) = circleInclusion i sign w v := by
  simp only [contraction, circleInclusion, readLower_upper_zero, upper_idempotent, zero_add]

private theorem normalize_includeThrough (v : Pivot.Vector (State w)) :
    normalize i sign w (includeThrough i sign w v) =
      add (includeThrough i sign w v) (circleInclusion i sign w (differential i sign w (includeThrough i sign w v))) := by
  unfold normalize
  rw [contraction_includeThrough, differential_zero, zero_add, through_pivot, contraction_add,
    contraction_includeThrough, zero_add, contraction_keepUpper]
  simp only [circleInclusion, keepUpper_add, keepUpper_includeThrough_zero, zero_add, upper_idempotent]

private def pairInsert (v : Pivot.Vector (State w)) : Cochain i sign w :=
  normalize i sign w (includeThrough i sign w v)

private def pairDelete (v : Cochain i sign w) : Pivot.Vector (State w) :=
  readThrough i sign w (normalize i sign w v)

private theorem pairInsert_chain (v : Pivot.Vector (State w)) :
    pairInsert i sign w (oldDifferential w v) = differential i sign w (pairInsert i sign w v) := by
  rw [pairInsert, pairInsert, normalize_chain, through_pivot, normalize_add, normalize_keepUpper, add_zero]

private theorem pairDelete_chain (v : Cochain i sign w) :
    pairDelete i sign w (differential i sign w v) = oldDifferential w (pairDelete i sign w v) := by
  rw [pairDelete, pairDelete, ← normalize_chain]
  conv => lhs; arg 4; arg 4; rw [normalize_decompose]
  rw [differential_add, readThrough_add, through_pivot, readThrough_add, readThrough_includeThrough,
    readThrough_keepUpper, add_zero, upper_pivot _ _ _ _ (upper_readOne i sign w _),
    readThrough_add, ← upper_readOne i sign w (normalize i sign w v), readThrough_keepUpper,
    readThrough_insertCircle, add_self, add_zero]

private theorem delete_insert (v : Pivot.Vector (State w)) :
    pairDelete i sign w (pairInsert i sign w v) = v := by
  rw [pairDelete, pairInsert, normalize_idempotent, normalize_includeThrough, readThrough_add,
    readThrough_includeThrough, circleInclusion, readThrough_insertCircle, add_zero]

private theorem insert_delete (v : Cochain i sign w) :
    pairInsert i sign w (pairDelete i sign w v) = normalize i sign w v := by
  have fact := congrArg (normalize i sign w) (normalize_decompose i sign w v)
  rw [normalize_idempotent, normalize_add] at fact
  have discard : normalize i sign w (includeCircleOne i sign w (readUpperCircleOne i sign w (normalize i sign w v))) = zero := by
    simpa only [circleInclusion, upper_readOne] using normalize_circleInclusion i sign w (readUpperCircleOne i sign w (normalize i sign w v))
  rw [discard, add_zero] at fact
  exact fact.symm

private theorem filtered_add {α : Type} {grade : α → Int} {q : Int} {v z : Pivot.Vector α}
    (hv : Above grade q v) (hz : Above grade q z) : Above grade q (add v z) := by
  intro s below
  simp [add, hv s below, hz s below]

private theorem contraction_filtered {q : Int} {v : Cochain i sign w}
    (support : quantumFiltered q v) : quantumFiltered q (contraction i sign w v) :=
  filtered_add (readLowerCircleX_filtered i sign w support)
    (includeCircleOne_filtered i sign w (keepUpper_filtered i sign w support))

private theorem normalize_filtered {q : Int} {v : Cochain i sign w}
    (support : quantumFiltered q v) : quantumFiltered q (normalize i sign w v) :=
  filtered_add support (filtered_add (monomial_filtered (contraction_filtered i sign w support))
    (contraction_filtered i sign w (monomial_filtered support)))

private theorem pairInsert_filtered {q : Int} {v : Pivot.Vector (State w)}
    (support : quantumFiltered q v) : quantumFiltered q (pairInsert i sign w v) :=
  normalize_filtered i sign w (includeThrough_filtered i sign w support)

private theorem pairDelete_filtered {q : Int} {v : Cochain i sign w}
    (support : quantumFiltered q v) : quantumFiltered q (pairDelete i sign w v) := by
  intro s below
  exact normalize_filtered i sign w support _ ((through_quantum i sign w s).symm ▸ below)

private abbrev homological {a : BraidWord n} (s : State a) : Int := s.bidegree.1

private theorem through_homological (s : State w) : homological (throughState i sign w s) = homological s := by
  change homologicalDegree (pairWord i sign w) (codeHeight (throughState i sign w s).bits) =
    homologicalDegree w (codeHeight s.bits)
  rw [throughState_bits, height_vertical]
  cases sign <;> simp [homologicalDegree, negativeCrossings, Sign.flip] <;> omega

private theorem includeThrough_homological {h : Int} {v : Pivot.Vector (State w)}
    (support : supportedIn homological h v) : supportedIn homological h (includeThrough i sign w v) := by
  intro s outside
  by_cases through : Through i sign w s
  · rw [includeThrough, dite_eq_left through]
    apply support
    have same := through_homological i sign w (forgetThrough i sign w s through)
    rw [through_forgetState] at same
    exact fun equal => outside (same.trans equal)
  · simp [includeThrough, through]

private theorem contraction_homological {h : Int} {v : Cochain i sign w}
    (support : supportedIn homological h v) : supportedIn homological (h - 1) (contraction i sign w v) := by
  apply supportedIn.add
  · intro s outside
    by_cases lower : Lower i sign w s
    · rw [readLowerCircleX, dite_eq_left lower]
      apply support
      have step := addLowerCircle_homological i sign w s lower true
      change homological (addLowerCircle i sign w s lower true) = homological s + 1 at step
      omega
    · simp [readLowerCircleX, lower]
  · intro s outside
    by_cases cap : DoubleCap i sign w s
    · rw [circleInclusion, includeCircleOne, dite_eq_left cap, keepUpper,
        ite_eq_left (removeCircle_upper i sign w s cap)]
      have step := addCircle_homological i sign w (removeCircle i sign w s cap) (removeCircle_upper i sign w s cap)
        (interiorLabel i sign w s)
      rw [add_removeCircle] at step
      change homological s = homological (removeCircle i sign w s cap) - 1 at step
      rw [support _ (by omega), Bool.and_false]
    · simp [circleInclusion, includeCircleOne, cap]

private theorem normalize_homological {h : Int} {v : Cochain i sign w}
    (support : supportedIn homological h v) : supportedIn homological h (normalize i sign w v) := by
  have shift : RaisesDegree homological (monomialComplex (pairWord i sign w)) :=
    Reduction.monomial_raises_homological ⟨n, pairWord i sign w⟩
  have left := shift (contraction_homological i sign w support)
  have right := contraction_homological i sign w (shift support)
  rw [Int.sub_add_cancel] at left
  rw [Int.add_sub_cancel] at right
  exact support.add (left.add right)

private theorem pairInsert_homological {h : Int} {v : Pivot.Vector (State w)}
    (support : supportedIn homological h v) : supportedIn homological h (pairInsert i sign w v) :=
  normalize_homological i sign w (includeThrough_homological i sign w support)

private theorem pairDelete_homological {h : Int} {v : Cochain i sign w}
    (support : supportedIn homological h v) : supportedIn homological h (pairDelete i sign w v) := by
  intro s outside
  exact normalize_homological i sign w support _ (fun equal => outside ((through_homological i sign w s).symm.trans equal))

open Reduction (FilteredMap FilteredLift ofBraid GradedHomologyEquivalence braidNormalForm homologyDegrees)

private def insertion : FilteredMap (ofBraid ⟨n,w⟩) (ofBraid ⟨n,pairWord i sign w⟩) where
  map := pairInsert i sign w
  zeroMap := by
    change normalize i sign w (includeThrough i sign w zero) = zero
    have empty : includeThrough i sign w zero = zero := by
      funext t
      by_cases through : Through i sign w t <;> simp [includeThrough, through, zero]
    rw [empty, normalize, contraction_zero, differential_zero, contraction_zero, add_self, add_self]
  addMap u v := by
    exact (congrArg (normalize i sign w) (includeThrough_add i sign w u v)).trans
      (normalize_add i sign w _ _)
  filtered := pairInsert_filtered i sign w
  homological := by
    intro h v support
    rw [Int.add_zero]
    exact pairInsert_homological i sign w support

private def deletion : FilteredMap (ofBraid ⟨n,pairWord i sign w⟩) (ofBraid ⟨n,w⟩) where
  map := pairDelete i sign w
  zeroMap := by
    change readThrough i sign w (normalize i sign w zero) = zero
    rw [normalize, contraction_zero, differential_zero, contraction_zero, add_self, add_self]
    rfl
  addMap u v := by
    exact (congrArg (readThrough i sign w) (normalize_add i sign w u v)).trans
      (readThrough_add i sign w _ _)
  filtered := pairDelete_filtered i sign w
  homological := by
    intro h v support
    rw [Int.add_zero]
    exact pairDelete_homological i sign w support

private def pairContraction : FilteredMap
    (ofBraid ⟨n,pairWord i sign w⟩) (ofBraid ⟨n,pairWord i sign w⟩) (-1) where
  map := contraction i sign w
  zeroMap := contraction_zero i sign w
  addMap := contraction_add i sign w
  filtered := contraction_filtered i sign w
  homological := contraction_homological i sign w

private def zeroHomotopy (c : Reduction.FiniteComplex) : FilteredMap c c (-1) where
  map _ := zero
  zeroMap := rfl
  addMap := fun _ _ => (add_self zero).symm
  filtered := fun _ _ _ => rfl
  homological := fun _ _ _ => rfl

/-- Insertion or deletion of a leading inverse pair preserves the entire
ordinary reduced Khovanov bidegree table. -/
theorem homologyDegrees_cancel_front :
    (homologyDegrees ⟨n,pairWord i sign w⟩).Perm (homologyDegrees ⟨n,w⟩) := by
  let equivalence : GradedHomologyEquivalence (ofBraid ⟨n,w⟩) (ofBraid ⟨n,pairWord i sign w⟩) :=
    .ofFilteredHomotopy (FilteredLift.monomial _) (FilteredLift.monomial _)
      (insertion i sign w) (deletion i sign w) (pairInsert_chain i sign w) (pairDelete_chain i sign w)
      (zeroHomotopy _) (pairContraction i sign w)
      (by
        intro v
        change Pivot.Vector (State w) at v
        change add ((monomialComplex w).d (zero : Pivot.Vector (State w))) zero =
          add (pairDelete i sign w (pairInsert i sign w v)) v
        rw [(monomialComplex w).map_zero, delete_insert, add_self, add_self])
      (by
        intro v
        change Cochain i sign w at v
        simp only [FilteredLift.monomial, insertion, deletion, pairContraction]
        rw [insert_delete, normalize]
        funext t
        simp [add, Bool.xor_comm])
  exact (equivalence.degreeTable_perm (braidNormalForm _) (braidNormalForm _)).symm

end

end Jones.Khovanov.BarNatanReidemeisterTwo
