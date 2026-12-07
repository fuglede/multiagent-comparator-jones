import Proofs.BarNatanReidemeisterTwoCircle
import Proofs.BarNatanReidemeisterTwoThrough
import Proofs.BarNatanMirrorCube
import Proofs.BarNatanFilteredComplex
import Proofs.BarNatanReidemeisterTwoDiagonal
import Proofs.BarNatanMirrorPairing

/-! The lower cap and the two circle sectors in inverse-crossing cancellation. -/

namespace Jones.Khovanov.BarNatanReidemeisterTwo

open ConcreteCube ChainBasis
open MirrorCube (mirrorWord mirrorState unmirrorState)
open Pivot Linearization
open BarNatanBasisChange (coefficient changeCube changeCube_involutive)
open BarNatanConjugation (fiber mem_fiber fiber_nodup quantumFiltered changeCube_eq_transform transform)
open BarNatanLocalAlgebra (changeBasis)
open Classical

noncomputable section

variable {n : Nat} (i : Fin n) (sign : Sign) (w : BraidWord n)

/-- The all-zero local code resolves the lower cap-cup smoothing. -/
def Lower (s : PairState i sign w) : Prop := s.bits = lowerBits (tailBits s.bits)

theorem lower_iff_bits (s : PairState i sign w) :
    Lower i sign w s ↔ s.bits (positiveIndex sign) = false ∧ s.bits (negativeIndex sign) = false := by
  have rebuild := prefix_tailBits s.bits
  cases sign <;> simp only [Lower, positiveIndex, negativeIndex, lowerBits] <;> constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨first, last⟩
    rw [first, last] at rebuild
    exact rebuild.symm
  · intro h
    exact ⟨congrFun h 1, congrFun h 0⟩
  · rintro ⟨last, first⟩
    rw [first, last] at rebuild
    exact rebuild.symm

theorem sector_cases (s : PairState i sign w) :
    Lower i sign w s ∨ Through i sign w s ∨ DoubleCap i sign w s ∨ Upper i sign w s := by
  cases hp : s.bits (positiveIndex sign) <;> cases hn : s.bits (negativeIndex sign)
  · exact .inl ((lower_iff_bits i sign w s).mpr ⟨hp,hn⟩)
  · exact .inr (.inl ((vertical_iff_bits sign s.bits).mpr ⟨hp,hn⟩))
  · exact .inr (.inr (.inl ((cap_iff_bits sign s.bits).mpr ⟨hp,hn⟩)))
  · exact .inr (.inr (.inr ((upper_iff_bits sign s.bits).mpr ⟨hp,hn⟩)))

/-- Mirroring swaps the lower and upper caps while retaining all circle labels. -/
def mirrorPair (s : PairState i sign w) : PairState i sign.flip (mirrorWord w) := by
  cases sign <;> exact mirrorState s

def unmirrorPair (s : PairState i sign.flip (mirrorWord w)) : PairState i sign w := by
  cases sign <;> exact unmirrorState s

@[simp] theorem unmirror_mirrorPair (s : PairState i sign w) :
    unmirrorPair i sign w (mirrorPair i sign w s) = s := by
  cases sign <;> exact MirrorCube.unmirror_mirrorState s

@[simp] theorem mirror_unmirrorPair (s : PairState i sign.flip (mirrorWord w)) :
    mirrorPair i sign w (unmirrorPair i sign w s) = s := by
  cases sign
  · exact MirrorCube.mirror_unmirrorState (w := pairWord i .positive w) s
  · exact MirrorCube.mirror_unmirrorState (w := pairWord i .negative w) s

private theorem mirrorPair_positive (s : PairState i sign w) :
    (mirrorPair i sign w s).bits (positiveIndex sign.flip) = !s.bits (negativeIndex sign) := by
  cases sign <;> rfl

private theorem mirrorPair_negative (s : PairState i sign w) :
    (mirrorPair i sign w s).bits (negativeIndex sign.flip) = !s.bits (positiveIndex sign) := by
  cases sign <;> rfl

@[simp] theorem mirrorPair_color (s : PairState i sign w) :
    (mirrorPair i sign w s).color = s.color := by
  cases sign <;> rfl

@[simp] theorem mirrorPair_labels (s : PairState i sign w) :
    (mirrorPair i sign w s).labels = s.labels := by
  cases sign <;> rfl

@[simp] theorem unmirrorPair_labels (s : PairState i sign.flip (mirrorWord w)) :
    (unmirrorPair i sign w s).labels = s.labels := by
  cases sign <;> rfl

@[simp] theorem mirrorPair_homological (s : PairState i sign w) :
    (mirrorPair i sign w s).bidegree.1 = -s.bidegree.1 := by
  cases sign <;> exact MirrorCube.homological_mirror s

private theorem mirrorPair_quantum (s : PairState i sign w) :
    (mirrorPair i sign w s).bidegree.2 = -quantumShift (pairWord i sign w) s.height + labelDegree s.labels := by
  cases sign <;> exact MirrorCube.quantum_mirror s

theorem mirrorPair_upper (s : PairState i sign w) :
    Upper i sign.flip (mirrorWord w) (mirrorPair i sign w s) ↔ Lower i sign w s := by
  rw [Upper, upper_iff_bits sign.flip, lower_iff_bits]
  simp only [mirrorPair_positive, mirrorPair_negative, Bool.not_eq_true', and_comm]

theorem mirrorPair_caps (s : PairState i sign w) :
    DoubleCap i sign.flip (mirrorWord w) (mirrorPair i sign w s) ↔ DoubleCap i sign w s := by
  rw [DoubleCap, DoubleCap, cap_iff_bits sign.flip, cap_iff_bits sign]
  simp only [mirrorPair_positive, mirrorPair_negative, Bool.not_eq_true', Bool.not_eq_false', and_comm]

theorem unmirrorPair_lower (s : PairState i sign.flip (mirrorWord w)) :
    Lower i sign w (unmirrorPair i sign w s) ↔ Upper i sign.flip (mirrorWord w) s := by
  rw [← mirrorPair_upper, mirror_unmirrorPair]

theorem unmirrorPair_caps (s : PairState i sign.flip (mirrorWord w)) :
    DoubleCap i sign w (unmirrorPair i sign w s) ↔ DoubleCap i sign.flip (mirrorWord w) s := by
  rw [← mirrorPair_caps, mirror_unmirrorPair]

/-- Remove the interior circle using the lower cap chart. -/
def removeLowerCircle (s : PairState i sign w) (caps : DoubleCap i sign w s) : PairState i sign w :=
  unmirrorPair i sign w (removeCircle i sign.flip (mirrorWord w) (mirrorPair i sign w s)
    ((mirrorPair_caps i sign w s).mpr caps))

/-- Insert a circle with prescribed label at the lower cap. -/
def addLowerCircle (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) : PairState i sign w :=
  unmirrorPair i sign w (addCircle i sign.flip (mirrorWord w) (mirrorPair i sign w s)
    ((mirrorPair_upper i sign w s).mpr lower) b)

@[simp] theorem removeLowerCircle_lower (s : PairState i sign w) (caps : DoubleCap i sign w s) :
    Lower i sign w (removeLowerCircle i sign w s caps) := by
  rw [removeLowerCircle, unmirrorPair_lower]
  exact removeCircle_upper _ _ _ _ _

@[simp] theorem addLowerCircle_caps (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) :
    DoubleCap i sign w (addLowerCircle i sign w s lower b) := by
  rw [addLowerCircle, unmirrorPair_caps]
  exact addCircle_caps _ _ _ _ _ _

@[simp] theorem addLowerCircle_label (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) :
    interiorLabel i sign w (addLowerCircle i sign w s lower b) = b := by
  have colors (t : PairState i sign.flip (mirrorWord w)) : (unmirrorPair i sign w t).color = t.color := by
    cases sign <;> rfl
  change (unmirrorPair i sign w _).color (1,i.val) = b
  rw [colors]
  exact addCircle_label _ _ _ _ _ _

@[simp] theorem remove_addLowerCircle (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) :
    removeLowerCircle i sign w (addLowerCircle i sign w s lower b) (addLowerCircle_caps i sign w s lower b) = s := by
  simp [removeLowerCircle, addLowerCircle]

@[simp] theorem add_removeLowerCircle (s : PairState i sign w) (caps : DoubleCap i sign w s) :
    addLowerCircle i sign w (removeLowerCircle i sign w s caps) (removeLowerCircle_lower i sign w s caps)
      (interiorLabel i sign w s) = s := by
  have sameLabel : interiorLabel i sign.flip (mirrorWord w) (mirrorPair i sign w s) = interiorLabel i sign w s := by
    exact congrFun (mirrorPair_color i sign w s) (1,i.val)
  simp [removeLowerCircle, addLowerCircle, ← sameLabel]

theorem addCircle_homological (s : PairState i sign w) (upper : Upper i sign w s) (b : Bool) :
    (addCircle i sign w s upper b).bidegree.1 = s.bidegree.1 - 1 := by
  have capHeight := height_cap sign (tailBits s.bits)
  have upperHeight : s.height = codeHeight (tailBits s.bits) + 2 := by
    change codeHeight s.bits = _
    conv => lhs; rw [show s.bits = upperBits (tailBits s.bits) from upper]
    exact height_upper _
  change homologicalDegree (pairWord i sign w) (codeHeight (addCircle i sign w s upper b).bits) =
    homologicalDegree (pairWord i sign w) s.height - 1
  rw [addCircle_bits, capHeight, upperHeight]
  unfold homologicalDegree
  omega

theorem addLowerCircle_homological (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) :
    (addLowerCircle i sign w s lower b).bidegree.1 = s.bidegree.1 + 1 := by
  have slope := addCircle_homological i sign.flip (mirrorWord w) (mirrorPair i sign w s)
    ((mirrorPair_upper i sign w s).mpr lower) b
  have normalized : -(addLowerCircle i sign w s lower b).bidegree.1 = -s.bidegree.1 - 1 := by
    rw [← mirrorPair_homological i sign w (addLowerCircle i sign w s lower b)]
    simpa only [addLowerCircle, mirror_unmirrorPair, mirrorPair_homological] using slope
  omega

/-- In the lower cap the circle label X preserves the quantum degree. -/
theorem addLowerCircle_quantum (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) :
    (addLowerCircle i sign w s lower b).bidegree.2 = s.bidegree.2 + (if b then 0 else 2) := by
  let t := addLowerCircle i sign w s lower b
  have comparison := addCircle_quantum i sign.flip (mirrorWord w) (mirrorPair i sign w s)
    ((mirrorPair_upper i sign w s).mpr lower) b
  have mirrored : mirrorPair i sign w t = addCircle i sign.flip (mirrorWord w) (mirrorPair i sign w s)
      ((mirrorPair_upper i sign w s).mpr lower) b := by simp [t, addLowerCircle]
  rw [← mirrored, mirrorPair_quantum, mirrorPair_quantum] at comparison
  have hom : homologicalDegree (pairWord i sign w) t.height = homologicalDegree (pairWord i sign w) s.height + 1 :=
    addLowerCircle_homological i sign w s lower b
  change quantumShift (pairWord i sign w) t.height + labelDegree t.labels =
    quantumShift (pairWord i sign w) s.height + labelDegree s.labels + _
  simp only [quantumShift, hom] at comparison ⊢
  cases b <;> simp at comparison ⊢ <;> omega

theorem addLowerCircle_coefficient {s t : PairState i sign w} (hs : Lower i sign w s) (ht : Lower i sign w t)
    (bits : s.bits = t.bits) (a b : Bool) :
    BarNatanBasisChange.coefficient (addLowerCircle i sign w s hs a).labels (addLowerCircle i sign w t ht b).labels =
      (BarNatanBasisChange.coefficient s.labels t.labels && BarNatanLocalAlgebra.changeBasis a b) := by
  have equal : (mirrorPair i sign w s).bits = (mirrorPair i sign w t).bits := by
    cases sign
    · exact congrArg (MirrorCube.mirrorBits (pairWord i .positive w)) bits
    · exact congrArg (MirrorCube.mirrorBits (pairWord i .negative w)) bits
  have weights := addCircle_coefficient i sign.flip (mirrorWord w)
    ((mirrorPair_upper i sign w s).mpr hs) ((mirrorPair_upper i sign w t).mpr ht) equal a b
  rw [mirrorPair_labels, mirrorPair_labels] at weights
  simpa only [addLowerCircle, unmirrorPair_labels] using weights

private theorem mirrorPair_bits_eq (s t : PairState i sign w) :
    (mirrorPair i sign w s).bits = (mirrorPair i sign w t).bits ↔ s.bits = t.bits := by
  have compare {a : BraidWord n} (u v : State a) :
      (mirrorState u).bits = (mirrorState v).bits ↔ u.bits = v.bits :=
    ⟨fun eq => by simpa using congrArg (MirrorCube.unmirrorBits a) eq, congrArg (MirrorCube.mirrorBits a)⟩
  cases sign <;> exact compare s t

private theorem lower_bits_transport {s t : PairState i sign w} (equal : s.bits = t.bits) :
    Lower i sign w s ↔ Lower i sign w t := by
  simp only [lower_iff_bits, equal]

private theorem addLowerCircle_bits_eq {s t : PairState i sign w} (hs : Lower i sign w s) (ht : Lower i sign w t)
    (equal : s.bits = t.bits) (a b : Bool) :
    (addLowerCircle i sign w s hs a).bits = (addLowerCircle i sign w t ht b).bits := by
  apply (mirrorPair_bits_eq i sign w _ _).mp
  simp only [addLowerCircle, mirror_unmirrorPair, addCircle_bits,
    (mirrorPair_bits_eq i sign w s t).mpr equal]

private theorem removeLowerCircle_bits_eq {s t : PairState i sign w} (hs : DoubleCap i sign w s)
    (ht : DoubleCap i sign w t) (equal : s.bits = t.bits) :
    (removeLowerCircle i sign w s hs).bits = (removeLowerCircle i sign w t ht).bits := by
  apply (mirrorPair_bits_eq i sign w _ _).mp
  simp only [removeLowerCircle, mirror_unmirrorPair, removeCircle_bits,
    (mirrorPair_bits_eq i sign w s t).mpr equal]

private theorem lowerCircle_fiber (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) :
    (fiber (pairWord i sign w) (addLowerCircle i sign w s lower b).bits).Perm
      ((fiber (pairWord i sign w) s.bits).attach.flatMap fun t =>
        let ht := (lower_bits_transport i sign w (mem_fiber.mp t.property)).mpr lower
        [addLowerCircle i sign w t.val ht false, addLowerCircle i sign w t.val ht true]) := by
  let family (t : {x // x ∈ fiber (pairWord i sign w) s.bits}) :=
    let ht := (lower_bits_transport i sign w (mem_fiber.mp t.property)).mpr lower
    [addLowerCircle i sign w t.val ht false, addLowerCircle i sign w t.val ht true]
  have nodup : ((fiber (pairWord i sign w) s.bits).attach.flatMap family).Nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    constructor
    · intro t _
      let ht := (lower_bits_transport i sign w (mem_fiber.mp t.property)).mpr lower
      have ne : addLowerCircle i sign w t.val ht false ≠ addLowerCircle i sign w t.val ht true := by
        intro eq
        have labels := congrArg (interiorLabel i sign w) eq
        rw [addLowerCircle_label, addLowerCircle_label] at labels
        contradiction
      simp [family, ne]
    · let source := fiber (pairWord i sign w) s.bits
      have mapped : (source.attach.map Subtype.val).Nodup := by
        rw [show source.attach.map Subtype.val = source from
          (List.attach_map_val (f := id) (l := source)).trans (List.map_id _)]
        exact fiber_nodup _
      have attached : source.attach.Nodup :=
        (List.pairwise_map.mp mapped).imp (fun ne he => ne (congrArg Subtype.val he))
      refine attached.imp (fun ne t ht u hu equal => ne ?_)
      have remove (z : {x // x ∈ fiber (pairWord i sign w) s.bits}) (y) (member : y ∈ family z) :
          ∃ hy : DoubleCap i sign w y, removeLowerCircle i sign w y hy = z.val := by
        simp only [family, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact ⟨addLowerCircle_caps i sign w _ _ _, remove_addLowerCircle i sign w _ _ _⟩
        · exact ⟨addLowerCircle_caps i sign w _ _ _, remove_addLowerCircle i sign w _ _ _⟩
      obtain ⟨ct, rt⟩ := remove _ t ht
      obtain ⟨cu, ru⟩ := remove _ u hu
      subst u
      exact Subtype.ext (rt.symm.trans ru)
  apply (List.perm_ext_iff_of_nodup (fiber_nodup _) nodup).mpr
  intro t
  rw [mem_fiber, List.mem_flatMap]
  constructor
  · intro bits
    have caps : DoubleCap i sign w t := by
      unfold DoubleCap
      rw [bits]
      exact addLowerCircle_caps i sign w s lower b
    let u := removeLowerCircle i sign w t caps
    have same := removeLowerCircle_bits_eq i sign w caps (addLowerCircle_caps i sign w s lower b) bits
    rw [remove_addLowerCircle] at same
    refine ⟨⟨u,mem_fiber.mpr same⟩,List.mem_attach _ _,?_⟩
    have back := add_removeLowerCircle i sign w t caps
    cases label : interiorLabel i sign w t
    · exact List.mem_cons.mpr (.inl (by rw [label] at back; exact back.symm))
    · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr (by rw [label] at back; exact back.symm)))
  · rintro ⟨u,_,member⟩
    simp only [family, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact addLowerCircle_bits_eq i sign w _ lower (mem_fiber.mp u.property) false b
    · exact addLowerCircle_bits_eq i sign w _ lower (mem_fiber.mp u.property) true b

/-- In the idempotent basis, sum the two circle coefficients at each lower cap. -/
def foldLowerCircle (v : Vector (PairState i sign w)) : Vector (PairState i sign w) := fun s =>
  if lower : Lower i sign w s then
    v (addLowerCircle i sign w s lower false) ^^ v (addLowerCircle i sign w s lower true)
  else false

/-- In the monomial basis the same fold reads the circle labeled X. -/
def readLowerCircleX (v : Vector (PairState i sign w)) : Vector (PairState i sign w) := fun s =>
  if lower : Lower i sign w s then v (addLowerCircle i sign w s lower true)
  else false

private theorem changeCube_addLowerCircle (v : Vector (PairState i sign w))
    (s : PairState i sign w) (lower : Lower i sign w s) (b : Bool) :
    changeCube v (addLowerCircle i sign w s lower b) =
      (changeCube (fun t => if ht : Lower i sign w t then v (addLowerCircle i sign w t ht false) else false) s ^^
        (b && changeCube (readLowerCircleX i sign w v) s)) := by
  rw [changeCube_eq_transform, changeCube_eq_transform, changeCube_eq_transform, transform, transform, transform,
    sum_perm (lowerCircle_fiber i sign w s lower b), sum_flatMap, ← sum_and_left, ← sum_xor]
  let source := fiber (pairWord i sign w) s.bits
  have attach : source.attach.map Subtype.val = source := (List.attach_map_val (f := id) (l := source)).trans (List.map_id _)
  change _ = sum source _
  rw [← attach, sum_map_eq]
  apply sum_congr
  intro t _
  have ht := (lower_bits_transport i sign w (mem_fiber.mp t.property)).mpr lower
  simp only [sum_cons, sum_nil, Bool.xor_false, dite_eq_left ht, readLowerCircleX]
  change (v (addLowerCircle i sign w t.val ht false) &&
      coefficient (addLowerCircle i sign w t.val ht false).labels (addLowerCircle i sign w s lower b).labels ^^
    v (addLowerCircle i sign w t.val ht true) &&
      coefficient (addLowerCircle i sign w t.val ht true).labels (addLowerCircle i sign w s lower b).labels) = _
  rw [addLowerCircle_coefficient i sign w ht lower (mem_fiber.mp t.property),
    addLowerCircle_coefficient i sign w ht lower (mem_fiber.mp t.property)]
  simp [changeBasis, Bool.and_assoc, Bool.and_comm]

theorem foldLowerCircle_change (v : Vector (PairState i sign w)) :
    foldLowerCircle i sign w (changeCube v) = changeCube (readLowerCircleX i sign w v) := by
  funext s
  by_cases lower : Lower i sign w s
  · rw [foldLowerCircle, dite_eq_left lower, changeCube_addLowerCircle, changeCube_addLowerCircle]
    simp
  · rw [foldLowerCircle, dite_eq_right lower, changeCube_eq_transform, transform]
    rw [← sum_false (fiber (pairWord i sign w) s.bits)]
    apply sum_congr
    intro t member
    have no : ¬ Lower i sign w t :=
      fun yes => lower ((lower_bits_transport i sign w (mem_fiber.mp member)).mp yes)
    simp [readLowerCircleX, no]

theorem readLowerCircleX_filtered {q : Int} {v : Vector (PairState i sign w)} (support : quantumFiltered q v) :
    quantumFiltered q (readLowerCircleX i sign w v) := by
  intro s below
  by_cases lower : Lower i sign w s
  · rw [readLowerCircleX, dite_eq_left lower]
    apply support
    simpa only [addLowerCircle_quantum, ite_true, Int.add_zero] using below
  · simp [readLowerCircleX, lower]

section Adjoint

open BarNatan
open MirrorCube (dot matrixApply dot_matrix dot_basis dot_add_right idempotentMatrix idempotent_apply)
open LinearizedCube

private abbrev Node := PairState i sign w
private abbrev MirrorNode := PairState i sign.flip (mirrorWord w)
private abbrev nodes := states (pairWord i sign w)

/-- Project onto the all-zero local code. -/
def keepLower (v : Vector (Node i sign w)) : Vector (Node i sign w) :=
  fun s => if Lower i sign w s then v s else false

private def liftLower (v : Vector (Node i sign w)) : Vector (Node i sign w) := fun t =>
  if caps : DoubleCap i sign w t then v (removeLowerCircle i sign w t caps) else false

private def lowerKernel (s t : Node i sign w) : Bool :=
  if caps : DoubleCap i sign w t then (s == removeLowerCircle i sign w t caps) else false

private theorem sum_eval (v : Vector (Node i sign w)) (target : Node i sign w) :
    (sum (nodes i sign w) (fun s => v s && (s == target))) = v target := by
  rw [← sum_delta _ (states_nodup _) target (mem_states target) v]
  apply sum_congr
  intro s _
  by_cases same : s = target
  · simp [same]
  · rw [beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr (Ne.symm same), Bool.and_false, Bool.false_and]

private theorem lowerKernel_apply (v : Vector (Node i sign w)) :
    matrixApply (nodes i sign w) (lowerKernel i sign w) v = liftLower i sign w v := by
  funext t
  by_cases cap : DoubleCap i sign w t
  · simp only [matrixApply, lowerKernel, liftLower, dite_eq_left cap]
    exact sum_eval i sign w v _
  · simp [matrixApply, lowerKernel, liftLower, cap]

private theorem lowerKernel_eq_xor (s t : Node i sign w) (lower : Lower i sign w s) :
    lowerKernel i sign w s t =
      ((t == addLowerCircle i sign w s lower false) ^^ (t == addLowerCircle i sign w s lower true)) := by
  have distinct : addLowerCircle i sign w s lower false ≠ addLowerCircle i sign w s lower true := by
    intro eq
    have labels := congrArg (interiorLabel i sign w) eq
    rw [addLowerCircle_label, addLowerCircle_label] at labels
    contradiction
  by_cases first : t = addLowerCircle i sign w s lower false
  · subst t
    simp [lowerKernel, distinct]
  by_cases last : t = addLowerCircle i sign w s lower true
  · subst t
    simp [lowerKernel, distinct.symm]
  simp only [beq_eq_false_iff_ne.mpr first, beq_eq_false_iff_ne.mpr last, Bool.xor_false]
  by_cases cap : DoubleCap i sign w t
  · rw [lowerKernel, dite_eq_left cap]
    apply beq_eq_false_iff_ne.mpr
    intro same
    subst s
    have back := (add_removeLowerCircle i sign w t cap).symm
    cases label : interiorLabel i sign w t
    · exact first (by simpa only [label] using back)
    · exact last (by simpa only [label] using back)
  · simp [lowerKernel, cap]

private theorem lowerKernel_transpose (v : Vector (Node i sign w)) :
    matrixApply (nodes i sign w) (fun t s => lowerKernel i sign w s t) v = foldLowerCircle i sign w v := by
  funext s
  by_cases lower : Lower i sign w s
  · rw [matrixApply, foldLowerCircle, dite_eq_left lower]
    simp only [lowerKernel_eq_xor i sign w s _ lower, Bool.and_xor_distrib_left, sum_xor]
    rw [sum_eval, sum_eval]
  · rw [matrixApply, foldLowerCircle, dite_eq_right lower, ← sum_false (nodes i sign w)]
    apply sum_congr
    intro t _
    have off : lowerKernel i sign w s t = false := by
      by_cases cap : DoubleCap i sign w t
      · rw [lowerKernel, dite_eq_left cap]
        exact beq_eq_false_iff_ne.mpr (fun same => lower (same ▸ removeLowerCircle_lower i sign w t cap))
      · simp [lowerKernel, cap]
    simp [off]

private theorem fold_adjoint (v u : Vector (Node i sign w)) :
    dot (nodes i sign w) (foldLowerCircle i sign w v) u = dot (nodes i sign w) v (liftLower i sign w u) := by
  rw [← lowerKernel_transpose, dot_matrix, lowerKernel_apply]

private def pair (v : Vector (Node i sign w)) (u : Vector (MirrorNode i sign w)) : Bool :=
  dot (nodes i sign w) v (u ∘ mirrorPair i sign w)

private theorem pair_dupe (v : Vector (Node i sign w)) (u : Vector (MirrorNode i sign w)) :
    pair i sign w (foldLowerCircle i sign w v) u =
      pair i sign w v (duplicateCircle i sign.flip (mirrorWord w) u) := by
  rw [pair, pair, fold_adjoint]
  congr 1
  funext t
  by_cases cap : DoubleCap i sign w t
  · have cap' := (mirrorPair_caps i sign w t).mpr cap
    simp [liftLower, duplicateCircle, cap, cap', removeLowerCircle]
  · have no : ¬ DoubleCap i sign.flip (mirrorWord w) (mirrorPair i sign w t) :=
      fun yes => cap ((mirrorPair_caps i sign w t).mp yes)
    simp [liftLower, duplicateCircle, cap, no]

private theorem pair_differential (v : Vector (Node i sign w)) (u : Vector (MirrorNode i sign w)) :
    pair i sign w (differential v) u = pair i sign w v (differential u) := by
  have matrix : differential v = matrixApply (nodes i sign w) idempotentMatrix v :=
    funext (idempotent_apply v)
  rw [pair, pair, matrix, dot_matrix]
  congr 1
  funext t
  change sum (nodes i sign w) (fun s => u (mirrorPair i sign w s) && idempotentMatrix t s) =
    differential u (mirrorPair i sign w t)
  rw [idempotent_apply]
  cases sign
  · change Vector (State (mirrorWord (pairWord i .positive w))) at u
    change (sum (states (pairWord i .positive w)) (fun s => u (mirrorState s) && idempotentMatrix t s)) =
      sum (states (mirrorWord (pairWord i .positive w))) (fun s => u s && idempotentMatrix s (mirrorState t))
    rw [MirrorCube.sum_mirror]
    apply sum_congr
    intro s _
    rw [MirrorCube.mirror_idempotentMatrix]
  · change Vector (State (mirrorWord (pairWord i .negative w))) at u
    change (sum (states (pairWord i .negative w)) (fun s => u (mirrorState s) && idempotentMatrix t s)) =
      sum (states (mirrorWord (pairWord i .negative w))) (fun s => u s && idempotentMatrix s (mirrorState t))
    rw [MirrorCube.sum_mirror]
    apply sum_congr
    intro s _
    rw [MirrorCube.mirror_idempotentMatrix]

private theorem pair_basis (v : Vector (Node i sign w)) (s : Node i sign w) :
    pair i sign w v (basis (mirrorPair i sign w s)) = v s := by
  have same : basis (mirrorPair i sign w s) ∘ mirrorPair i sign w = basis s := by
    funext t
    have test : mirrorPair i sign w s = mirrorPair i sign w t ↔ s = t :=
      ⟨fun eq => by simpa using congrArg (unmirrorPair i sign w) eq, congrArg (mirrorPair i sign w)⟩
    simp [basis, test]
  rw [pair, same]
  have swap : dot (nodes i sign w) v (basis s) = dot (nodes i sign w) (basis s) v := by
    simp [dot, Bool.and_comm]
  rw [swap, dot_basis _ (states_nodup _) (mem_states _)]

/-- The two circle coefficients account for exactly the lower identity pivot.
The remaining term is the differential internal to the lower sector. -/
theorem foldLowerCircle_differential (v : Vector (Node i sign w)) :
    foldLowerCircle i sign w (differential v) =
      add (keepLower i sign w v) (keepLower i sign w (differential (foldLowerCircle i sign w v))) := by
  funext s
  by_cases lower : Lower i sign w s
  · let e : Vector (MirrorNode i sign w) := basis (mirrorPair i sign w s)
    have support : keepUpper i sign.flip (mirrorWord w) e = e := by
      funext t
      by_cases same : t = mirrorPair i sign w s
      · subst t
        have upper := (mirrorPair_upper i sign w s).mpr lower
        simp [keepUpper, upper]
      · simp [keepUpper, e, basis, Ne.symm same]
    have core := duplicateCircle_differential i sign.flip (mirrorWord w) e support
    have diagonal := congrArg (pair i sign w v) core
    change (foldLowerCircle i sign w (differential v)) s =
      (keepLower i sign w v s ^^ keepLower i sign w (differential (foldLowerCircle i sign w v)) s)
    simp only [keepLower, lower, ite_true]
    calc
      _ = pair i sign w (foldLowerCircle i sign w (differential v)) e := (pair_basis i sign w _ s).symm
      _ = pair i sign w v (differential (duplicateCircle i sign.flip (mirrorWord w) e)) := by
        rw [pair_dupe, pair_differential]
      _ = (pair i sign w v e ^^ pair i sign w v (duplicateCircle i sign.flip (mirrorWord w) (differential e))) := by
        rw [diagonal]
        exact dot_add_right _ _ _ _
      _ = _ := by rw [← pair_dupe, ← pair_differential, pair_basis, pair_basis]
  · simp [foldLowerCircle, keepLower, lower, add]

end Adjoint

end

end Jones.Khovanov.BarNatanReidemeisterTwo
