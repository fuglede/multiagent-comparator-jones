import Proofs.KhovanovMirrorOrdinary
import Proofs.KhovanovIntegralCanonicalClass
import Proofs.KhovanovUnreducedCommutator

/-! The prefix sign on a reversed edge differs by the parity of the
crossing index. A change of sign on enhanced states absorbs this factor. -/

namespace Jones.Khovanov.MirrorCube

open CubeSigns

variable {n : Nat} {w : BraidWord n}

private theorem prefix_indices_length {m : Nat} (i : Fin m) :
    ((List.finRange m).filter (fun j => decide (j.val < i.val))).length = i.val := by
  let embed (j : Fin i.val) : Fin m := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
  have injective : Function.Injective embed := fun _ _ h => Fin.ext (congrArg (fun j : Fin m => j.val) h)
  have nodup : ((List.finRange i.val).map embed).Nodup :=
    (List.nodup_finRange _).map _ (fun _ _ h eq => h (injective eq))
  have p : ((List.finRange i.val).map embed).Perm
      ((List.finRange m).filter (fun j => decide (j.val < i.val))) := by
    apply (List.perm_ext_iff_of_nodup nodup ((List.nodup_finRange _).filter _)).mpr
    intro x
    constructor
    · rintro member
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
      exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true j.isLt⟩
    · intro member
      have less := of_decide_eq_true (List.mem_filter.mp member).2
      exact List.mem_map.mpr ⟨⟨x.val,less⟩,List.mem_finRange _,Fin.ext rfl⟩
  simpa only [List.length_map, List.length_finRange] using p.length_eq.symm

private theorem prefix_count (bits : Fin m → Bool) (i : Fin m) :
    prefixHeight bits i = ((List.finRange m).filter (fun j => decide (j.val < i.val))).countP bits := by
  rw [prefixHeight, List.countP_filter]
  exact List.countP_congr (fun j _ => by simp only [weight, Bool.and_comm])

theorem prefixHeight_mirror_reverse (bits : Fin w.length → Bool) (i : Fin w.length) :
    prefixHeight bits i + prefixHeight (mirrorBits w (raise bits i)) (mirrorIndex w i) = i.val := by
  have reversed : prefixHeight (mirrorBits w (raise bits i)) (mirrorIndex w i) =
      ((List.finRange w.length).filter (fun j => decide (j.val < i.val))).countP (fun j => !bits j) := by
    unfold prefixHeight
    rw [← (mirrorIndices_perm w).countP_eq, List.countP_map, List.countP_filter]
    apply List.countP_congr
    intro j _
    change (decide (j.val < i.val) && mirrorBits w (raise bits i) (mirrorIndex w j)) = true ↔ _
    by_cases earlier : j.val < i.val
    · have ne : j ≠ i := fun eq => (Nat.lt_irrefl _) (eq ▸ earlier)
      simp [earlier, mirrorBits_at, raise, ne]
    · simp [earlier]
  rw [prefix_count, reversed]
  have count := (List.length_eq_countP_add_countP bits
    (l := (List.finRange w.length).filter (fun j => decide (j.val < i.val)))).symm
  have complement : (fun j => decide ¬bits j = true) = (fun j => !bits j) := by
    funext j
    cases bits j <;> decide
  rw [complement, prefix_indices_length i] at count
  exact count

private def countOddOn (bits : Fin m → Bool) : Nat :=
  (List.finRange m).countP (fun j => decide (j.val % 2 = 1) && bits j)

/-- Multiply the signs of the odd-numbered crossings whose cube bits are on. -/
def orientationGauge (bits : Fin m → Bool) : Int :=
  if countOddOn bits % 2 = 0 then 1 else -1

theorem orientationGauge_unit (bits : Fin m → Bool) :
    orientationGauge bits * orientationGauge bits = 1 := by
  unfold orientationGauge
  split <;> decide

private theorem oddCount_raise (ls : List (Fin m)) (bits : Fin m → Bool) (i : Fin m)
    (enabled : bits i = false) :
    ls.countP (fun j => decide (j.val % 2 = 1) && raise bits i j) =
      ls.countP (fun j => decide (j.val % 2 = 1) && bits j) +
        if i.val % 2 = 1 then ls.count i else 0 := by
  induction ls with
  | nil => simp
  | cons j rest ih =>
    by_cases same : j = i
    · subst j
      have raised : raise bits i i = true := by simp [raise]
      by_cases odd : i.val % 2 = 1 <;>
        simp [enabled, raised, odd, ih, Nat.add_assoc, Nat.add_comm] <;> omega
    · have elsewhere : raise bits i j = bits j := by simp [raise, same]
      by_cases odd : i.val % 2 = 1 <;>
        simp [List.countP_cons, elsewhere, same, odd, ih, Nat.add_comm, Nat.add_left_comm]

private theorem orientationGauge_raise (bits : Fin m → Bool) (i : Fin m) (enabled : bits i = false) :
    orientationGauge (raise bits i) =
      if i.val % 2 = 0 then orientationGauge bits else -orientationGauge bits := by
  have count := (List.nodup_iff_count_of_mem.mp (List.nodup_finRange m)) i (List.mem_finRange _)
  unfold orientationGauge countOddOn
  rw [oddCount_raise _ _ _ enabled, count]
  by_cases even : i.val % 2 = 0
  · simp [even]
  · have odd : i.val % 2 = 1 := by omega
    simp only [odd, ite_true]
    split <;> split <;> first | rfl | omega

/-- This sign twist makes the prefix orientations on a primal edge
and its reversed mirror edge agree under transposition. -/
theorem signed_mirror_orientation (bits : Fin w.length → Bool) (i : Fin w.length)
    (enabled : bits i = false) :
    orientationGauge (raise bits i) * edgeSign bits i =
      orientationGauge bits * edgeSign (mirrorBits w (raise bits i)) (mirrorIndex w i) := by
  have total := prefixHeight_mirror_reverse (w := w) bits i
  rw [orientationGauge_raise _ _ enabled]
  unfold edgeSign
  by_cases even : i.val % 2 = 0
  · rw [ite_eq_left even]
    split <;> split <;> first | rfl | omega
  · rw [ite_eq_right even]
    split <;> split <;> simp_all <;> omega

open ConcreteCube (State states)
open BarNatanConcreteSaddles (edgeCoefficient edgeCoefficient_iff)
open FourTailFaces (saddleRule)
open BasepointSaddle (mul_sum_map sum_map_mul sum_swap)
open UnreducedCube (int_sum_perm)

theorem signedOrdinary_edge_transpose (i : Fin w.length) (s t : State w) :
    orientationGauge t.bits *
        (edgeSign s.bits i * ((UnreducedCube.edge i (s,true)).count (t,true) : Int)) =
      orientationGauge s.bits *
        (edgeSign (ordinaryMirrorState t).bits (mirrorIndex w i) *
          ((UnreducedCube.edge (mirrorIndex w i) (ordinaryMirrorState t,true)).count
            (ordinaryMirrorState s,true) : Int)) := by
  rw [IntegralIdempotents.count_ordinary, IntegralIdempotents.count_ordinary, ordinaryMirror_edge]
  by_cases on : edgeCoefficient saddleRule i s t = true
  · have ⟨enabled,raised,_⟩ := (edgeCoefficient_iff _ _ _ _).mp on
    simp only [on, ite_true, Int.mul_one]
    rw [show (ordinaryMirrorState t).bits = mirrorBits w t.bits from rfl, raised]
    exact signed_mirror_orientation s.bits i enabled
  · simp [on]

/-- The signed ordinary reduced differential has transposed matrix
entries after the orientation change. -/
theorem signedOrdinary_matrix_transpose (s t : State w) :
    orientationGauge t.bits * UnreducedCube.signedCoefficient (s,true) (t,true) =
      orientationGauge s.bits *
        UnreducedCube.signedCoefficient (ordinaryMirrorState t,true) (ordinaryMirrorState s,true) := by
  unfold UnreducedCube.signedCoefficient
  rw [mul_sum_map, mul_sum_map, ← int_sum_perm _ (mirrorIndices_perm w)]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact signedOrdinary_edge_transpose i s t

/-- Pair the integral reduced cube with its mirror by the dual labels
and the orientation gauge. -/
def signedOrdinaryMirrorPair (v : State w → Int) (z : State (mirrorWord w) → Int) : Int :=
  ((states w).map fun s => v s * (orientationGauge s.bits * z (ordinaryMirrorState s))).sum

theorem signedOrdinaryMirrorPair_differential (v : State w → Int) (z : State (mirrorWord w) → Int) :
    signedOrdinaryMirrorPair (ReducedScalars.signedDifferential v) z =
      signedOrdinaryMirrorPair v (ReducedScalars.signedDifferential z) := by
  simp only [signedOrdinaryMirrorPair, IntegralIdempotents.signedDifferential_apply, sum_map_mul, mul_sum_map]
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← int_sum_perm _ (ordinaryMirrorStates_perm w)]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  have entry := signedOrdinary_matrix_transpose s t
  calc
    v s * UnreducedCube.signedCoefficient (s,true) (t,true) *
        (orientationGauge t.bits * z (ordinaryMirrorState t)) =
      v s * (orientationGauge t.bits * UnreducedCube.signedCoefficient (s,true) (t,true)) *
        z (ordinaryMirrorState t) := by ac_rfl
    _ = _ := by rw [entry]; ac_rfl

end Jones.Khovanov.MirrorCube
