import Proofs.CornerLoopIndependence

/-! Pairing selections at a loop with no incompatible loop neighbor. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube
open scoped Classical

/-- A loop compatible with every other loop is isolated in the
corner loop conflict graph. -/
def IsolatedCornerLoop (b : Braid) (base : Bool) (i : Fin b.word.length) : Prop :=
  CornerLoop b base i ∧ ∀ j, j ≠ i → CornerLoop b base j → LoopsCompatible b base i j

private theorem cornerIndependent_perm {b : Braid} {base : Bool} {left right : List (Fin b.word.length)}
    (p : left.Perm right) : CornerIndependent b base left ↔ CornerIndependent b base right := by
  constructor
  · intro h
    exact ⟨fun i hi => h.1 i (p.mem_iff.mpr hi),
      fun i hi j hj ne => h.2 i (p.mem_iff.mpr hi) j (p.mem_iff.mpr hj) ne⟩
  · intro h
    exact ⟨fun i hi => h.1 i (p.mem_iff.mp hi),
      fun i hi j hj ne => h.2 i (p.mem_iff.mp hi) j (p.mem_iff.mp hj) ne⟩

theorem cornerIndependentWeight_perm (b : Braid) (base : Bool) {left right : List (Fin b.word.length)}
    (p : left.Perm right) : cornerIndependentWeight b base left = cornerIndependentWeight b base right := by
  simp [cornerIndependentWeight,cornerIndependent_perm p,p.length_eq]

private theorem isolated_cons_iff {b : Braid} {base : Bool} {i : Fin b.word.length}
    (isolated : IsolatedCornerLoop b base i) (chosen : List (Fin b.word.length)) :
    CornerIndependent b base (i :: chosen) ↔ CornerIndependent b base chosen := by
  constructor
  · intro h
    exact ⟨fun j hj => h.1 j (List.mem_cons_of_mem _ hj),
      fun j hj k hk => h.2 j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk)⟩
  · intro h
    refine ⟨?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact isolated.1
      · exact h.1 j hj
    · intro j hj k hk ne
      rcases List.mem_cons.mp hj with atJ | hj
      · subst j
        rcases List.mem_cons.mp hk with atK | hk
        · exact (ne atK.symm).elim
        · exact isolated.2 k ne.symm (h.1 k hk)
      · rcases List.mem_cons.mp hk with atK | hk
        · subst k
          exact (loops_compatible_symm isolated.1 (h.1 j hj) ne.symm).mp
            (isolated.2 j ne (h.1 j hj))
        · exact h.2 j hj k hk ne

private theorem weight_cons_isolated {b : Braid} {base : Bool} {i : Fin b.word.length}
    (isolated : IsolatedCornerLoop b base i) (chosen : List (Fin b.word.length)) :
    cornerIndependentWeight b base (i :: chosen) = -cornerIndependentWeight b base chosen := by
  simp only [cornerIndependentWeight,isolated_cons_iff isolated,List.length_cons,Int.natCast_add]
  split
  · exact paritySign_add_one _
  · rfl

private theorem selected_toggle_self {m : Nat} (base : Bool) (bits : Fin m → Bool) (i : Fin m) :
    i ∈ selectedCrossings base (toggle bits i) ↔ i ∉ selectedCrossings base bits := by
  simp only [mem_selectedCrossings,toggle,ite_true]
  cases base <;> cases bits i <;> decide

private theorem selected_toggle_other {m : Nat} (base : Bool) (bits : Fin m → Bool) {i j : Fin m}
    (ne : j ≠ i) : j ∈ selectedCrossings base (toggle bits i) ↔ j ∈ selectedCrossings base bits := by
  simp [mem_selectedCrossings,toggle,ne]

private theorem toggle_cons_selected_perm {m : Nat} (base : Bool) (bits : Fin m → Bool) (i : Fin m)
    (fresh : i ∉ selectedCrossings base bits) :
    (selectedCrossings base (toggle bits i)).Perm (i :: selectedCrossings base bits) := by
  have nd : (selectedCrossings base bits).Nodup := (List.nodup_finRange _).filter _
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (List.nodup_cons.mpr ⟨fresh,nd⟩)).mpr
  intro j
  change j ∈ selectedCrossings base (toggle bits i) ↔ j ∈ i :: selectedCrossings base bits
  by_cases eq : j = i
  · subst j
    rw [selected_toggle_self]
    simp [fresh]
  · rw [selected_toggle_other base bits eq]
    simp [eq]

private theorem toggle_twice {m : Nat} (bits : Fin m → Bool) (i : Fin m) :
    toggle (toggle bits i) i = bits := by
  funext j
  by_cases eq : j = i <;> simp [toggle,eq]

private theorem isolated_toggle_weight {b : Braid} {base : Bool} {i : Fin b.word.length}
    (isolated : IsolatedCornerLoop b base i) (bits : Fin b.word.length → Bool) :
    cornerIndependentWeight b base (selectedCrossings base (toggle bits i)) =
      -cornerIndependentWeight b base (selectedCrossings base bits) := by
  by_cases fresh : i ∉ selectedCrossings base bits
  · rw [cornerIndependentWeight_perm b base (toggle_cons_selected_perm base bits i fresh),weight_cons_isolated isolated]
  · have notNew : i ∉ selectedCrossings base (toggle bits i) := fun h => fresh ((selected_toggle_self base bits i).mp h)
    have perm := toggle_cons_selected_perm base (toggle bits i) i notNew
    rw [toggle_twice] at perm
    rw [cornerIndependentWeight_perm b base perm,weight_cons_isolated isolated,Int.neg_neg]

/-- Flip a bit of a choice list, leaving other positions unchanged. -/
private def flipAt (bits : List Bool) (i : Nat) : List Bool :=
  bits.set i (!(bits[i]?.getD false))

private theorem sum_choices_flip_zero (m : Nat) (i : Fin m) (f : List Bool → Int)
    (opposite : ∀ bits ∈ choices m, f (flipAt bits i.val) = -f bits) :
    ((choices m).map f).sum = 0 := by
  induction m generalizing f with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [choices_pair_sum _ false]
    have member (flag : Bool) {bits : List Bool} (h : bits ∈ choices m) : flag :: bits ∈ choices (m+1) := by
      rw [choices,List.mem_flatMap]
      exact ⟨bits,h,by cases flag <;> simp⟩
    revert opposite
    refine Fin.cases ?_ (fun j => ?_) i
    · intro opposite
      have zeroMap : ((choices m).map fun bits => f (false :: bits) + f ((!false) :: bits)) =
          (choices m).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro bits hm
        have pair := opposite (false :: bits) (member false hm)
        simp only [flipAt,Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,Bool.not_false,List.set_cons_zero] at pair
        change f (false :: bits) + f (true :: bits) = 0
        omega
      rw [zeroMap, List.map_const', List.sum_replicate_int, Int.mul_zero]
    · intro opposite
      apply ih j
      intro bits hm
      have left := opposite (false :: bits) (member false hm)
      have right := opposite (true :: bits) (member true hm)
      simp only [flipAt,Fin.val_succ,List.getElem?_cons_succ,List.set_cons_succ] at left right
      change f (false :: flipAt bits j.val) = -f (false :: bits) at left
      change f (true :: flipAt bits j.val) = -f (true :: bits) at right
      change f (false :: flipAt bits j.val) + f (true :: flipAt bits j.val) =
        -(f (false :: bits) + f (true :: bits))
      rw [left,right]
      omega

private def readChoice {m : Nat} (bits : List Bool) (i : Fin m) : Bool := bits[i.val]?.getD false

private theorem readChoice_eq {m : Nat} (c : {bits // bits ∈ choices m}) :
    readChoice c.val = codeOfChoice c := by
  funext i
  have valid : i.val < c.val.length := by simpa only [choices_length c.property] using i.isLt
  simp [readChoice,codeOfChoice,List.getElem?_eq_getElem valid]

private theorem readChoice_flip {m : Nat} (i : Fin m) {bits : List Bool} (len : bits.length = m) :
    (readChoice (m := m) (flipAt bits i.val)) = toggle (readChoice bits) i := by
  funext j
  by_cases eq : j = i
  · subst j
    have inRange : i.val < bits.length := by simpa only [len] using i.isLt
    simp [readChoice,flipAt,toggle,List.getElem?_set_self inRange]
  · have ne : j.val ≠ i.val := fun h => eq (Fin.ext h)
    simp [readChoice,flipAt,toggle,eq,List.getElem?_set_ne (Ne.symm ne)]

/-- Any isolated corner loop pairs all extremal state contributions
with opposite signs. This applies when the other loops use both sides. -/
theorem corner_endpoint_zero_of_isolated_loop (b : Braid) (base : Bool) (i : Fin b.word.length)
    (isolated : IsolatedCornerLoop b base i) : reducedChainEulerCoefficient b (cornerQuantum b base) = 0 := by
  rw [corner_endpoint_coeff_eq_independent_sum]
  let f (bits : List Bool) : Int :=
    cornerIndependentWeight b base (selectedCrossings base (readChoice bits))
  have asList : cornerIndependentSum b base = ((choices b.word.length).map f).sum := by
    unfold cornerIndependentSum
    rw [← List.attach_map_val (f := f)]
    apply congrArg List.sum
    exact List.map_congr_left (fun c _ => by simp [f,readChoice_eq c])
  rw [asList,sum_choices_flip_zero b.word.length i f,Int.mul_zero]
  intro bits hm
  simp only [f,readChoice_flip i (choices_length hm)]
  exact isolated_toggle_weight isolated _

/-- If the raw endpoint is zero and Jones is unit, no loop at that
corner can be isolated. -/
theorem no_isolated_loop_of_unit_at_zero_endpoint (b : Braid) (base : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (degree : cornerQuantum b base = 0)
    (i : Fin b.word.length) : ¬ IsolatedCornerLoop b base i := by
  intro isolated
  have cancels := corner_endpoint_zero_of_isolated_loop b base i isolated
  rw [(jonesCoefficient_eq_one_iff b).mp unit,degree] at cancels
  simp [oneCoefficient] at cancels

/-- Each loop of a unit-Jones braid at a zero raw endpoint must
conflict with some loop of the opposite side. -/
theorem every_loop_conflicts_of_unit_at_zero_endpoint (b : Braid) (base : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (degree : cornerQuantum b base = 0)
    (i : Fin b.word.length) (loop : CornerLoop b base i) :
    ∃ j, CornerLoopConflict b base i j ∧ crossingTag b base i ≠ crossingTag b base j := by
  apply Classical.byContradiction
  intro absent
  apply no_isolated_loop_of_unit_at_zero_endpoint b base unit degree i
  refine ⟨loop,fun j distinct loopJ => ?_⟩
  apply Classical.byContradiction
  intro incompatible
  have conflict : CornerLoopConflict b base i j := ⟨loop,loopJ,distinct.symm,incompatible⟩
  exact absent ⟨j,conflict,cornerLoopConflict_different_tags conflict⟩

end Jones.Khovanov.Adequacy
