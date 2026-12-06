import Proofs.KhovanovIncidentRaising
import Proofs.KhovanovUnreducedIntegral

/-! Sum the one-saddle identities with the cube signs to obtain the
Bockstein relation on the unreduced braid cube. -/

namespace Jones.Khovanov.UnreducedCube

open BasepointSaddle (mul_sum_map sum_map_mul sum_add_map sum_swap)

variable {n : Nat} {word : BraidWord n}

private theorem int_length_flatMap (xs : List α) (f : α → List β) :
    ((xs.flatMap f).length : Int) = (xs.map fun x => ((f x).length : Int)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.flatMap_cons, List.length_append, Int.natCast_add, ih, List.map_cons, List.sum_cons]

private theorem sum_filter (xs : List α) (p : α → Bool) (f : α → Int) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases h : p x <;> simp [h, ih]

private theorem int_sum_perm (f : α → Int) {xs ys : List α} (perm : xs.Perm ys) :
    (xs.map f).sum = (ys.map f).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem before_count_sum (i : Fin word.length) (s t : State word) :
    ((raiseBeforeSaddle i s t).length : Int) = ((states word).map fun r =>
      ((raisingCircles s r).length : Int) * ((edge i r).count t : Int)).sum := by
  rw [raiseBeforeSaddle, int_length_flatMap]
  simp only [List.length_map]
  rw [sum_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [List.Nodup.count (edge_nodup i r)]
  by_cases h : t ∈ edge i r <;> simp [h]

private theorem after_count_sum (i : Fin word.length) (s t : State word) :
    ((raiseAfterSaddle i s t).length : Int) = ((states word).map fun r =>
      ((edge i s).count r : Int) * ((raisingCircles r t).length : Int)).sum := by
  have perm : (edge i s).Perm ((states word).filter fun r => decide (r ∈ edge i s)) := by
    apply (List.perm_ext_iff_of_nodup (edge_nodup i s) ((states_nodup word).filter _)).mpr
    simp [mem_states]
  rw [raiseAfterSaddle, int_length_flatMap]
  simp only [List.length_map]
  rw [int_sum_perm _ perm, sum_filter]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [List.Nodup.count (edge_nodup i s)]
  by_cases h : r ∈ edge i s <;> simp [h]

private theorem before_signed_count (i : Fin word.length) (s t : State word) :
    ((states word).map fun r => ((raisingCircles s r).length : Int) *
      (CubeSigns.edgeSign r.1.bits i * ((edge i r).count t : Int))).sum =
      CubeSigns.edgeSign s.1.bits i * ((raiseBeforeSaddle i s t).length : Int) := by
  rw [before_count_sum, mul_sum_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  cases h : raisingCircles s r with
  | nil => simp
  | cons c rest =>
    have member : c ∈ raisingCircles s r := by simp [h]
    have same := ((mem_raisingCircles_iff s r c).mp member).1
    rw [← same, Int.mul_left_comm]

private theorem after_signed_count (i : Fin word.length) (s t : State word) :
    ((states word).map fun r => (CubeSigns.edgeSign s.1.bits i * ((edge i s).count r : Int)) *
      ((raisingCircles r t).length : Int)).sum =
      CubeSigns.edgeSign s.1.bits i * ((raiseAfterSaddle i s t).length : Int) := by
  rw [after_count_sum, mul_sum_map]
  simp only [Int.mul_assoc]

private theorem signedCorrectionCoefficient_eq (i : Fin word.length) (s t : State word) :
    signedCorrectionCoefficient i s t = CubeSigns.edgeSign s.1.bits i * localSignedCorrection i s t := by
  unfold signedCorrectionCoefficient localSignedCorrection
  cases correctionCoefficient i s t <;> simp

private theorem signed_entry_commutator (s t : State word) :
    ((states word).map fun r => ((raisingCircles s r).length : Int) * signedCoefficient r t).sum =
      ((states word).map fun r => signedCoefficient s r * ((raisingCircles r t).length : Int)).sum +
        2 * ((List.finRange word.length).map fun i => signedCorrectionCoefficient i s t).sum := by
  have before : ((states word).map fun r => ((raisingCircles s r).length : Int) * signedCoefficient r t).sum =
      ((List.finRange word.length).map fun i => CubeSigns.edgeSign s.1.bits i *
        ((raiseBeforeSaddle i s t).length : Int)).sum := by
    simp only [signedCoefficient, mul_sum_map]
    rw [sum_swap]
    simp only [before_signed_count]
  have after : ((states word).map fun r => signedCoefficient s r * ((raisingCircles r t).length : Int)).sum =
      ((List.finRange word.length).map fun i => CubeSigns.edgeSign s.1.bits i *
        ((raiseAfterSaddle i s t).length : Int)).sum := by
    simp only [signedCoefficient, sum_map_mul]
    rw [sum_swap]
    simp only [after_signed_count]
  rw [before, after, mul_sum_map, ← sum_add_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [saddle_raising_counts, signedCorrectionCoefficient_eq, Int.mul_add, Int.mul_left_comm (CubeSigns.edgeSign _ _) 2]

/-- The executable integral differential and label raising have twice
the signed first correction as their commutator. -/
theorem integral_raise_commutator (z : State word → Int) (t : State word) :
    signedDifferential (integralRaise z) t =
      integralRaise (signedDifferential z) t + 2 * signedCorrection z t := by
  unfold signedDifferential integralRaise signedCorrection
  simp only [sum_map_mul]
  rw [sum_swap (states word) (states word) (fun r s =>
    z s * ((raisingCircles s r).length : Int) * signedCoefficient r t),
    sum_swap (states word) (states word) (fun r s =>
      z s * signedCoefficient s r * ((raisingCircles r t).length : Int))]
  simp only [Int.mul_assoc, ← mul_sum_map]
  rw [mul_sum_map (states word) 2, ← sum_add_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [signed_entry_commutator, Int.mul_add, Int.mul_left_comm (z s) 2, mul_sum_map]

def raiseOnHomology (word : BraidWord n) : (complex word).Homology → (complex word).Homology :=
  inducedHomologyMap raiseLabels raiseLabels_add
    (raise_chain_of_commutator integralRaise signedCorrection raiseLabels integral_raise_commutator modTwo_integralRaise)

def correctionOnHomology (word : BraidWord n) : (complex word).Homology → (complex word).Homology :=
  inducedHomologyMap correction correction_add
    (correction_chain_of_commutator integralRaise signedCorrection correction integral_raise_commutator
      modTwo_signedCorrection (integralRaise_zero word))

/-- On ordinary unreduced homology over F₂ the first correction is the
sum of the two compositions of label raising and the first Bockstein. -/
theorem unreduced_bockstein_relation (h : (complex word).Homology) :
    bockstein word (raiseOnHomology word h) =
      (complex word).addClasses (raiseOnHomology word (bockstein word h)) (correctionOnHomology word h) :=
  bockstein_commutator integralRaise signedCorrection raiseLabels correction integral_raise_commutator
    modTwo_integralRaise modTwo_signedCorrection (integralRaise_zero word) integralRaise_twice
    raiseLabels_add correction_add h

end Jones.Khovanov.UnreducedCube
