import Proofs.BarNatanConcreteDifferential
import Proofs.KhovanovLinearizedCube

/-! Simultaneous crossing-sign reversal and complementation of cube coordinates. -/

namespace Jones.Khovanov.MirrorCube

open ComponentGraph ConcreteCube ResolutionComponents SmoothingOrientation ChainBasis
open Linearization Pivot BarNatanColoring BarNatanConcreteSaddles

variable {n : Nat}

/-- Flip every crossing sign in the same word order. -/
def mirrorWord (w : BraidWord n) : BraidWord n :=
  w.map fun c => ⟨c.index,c.sign.flip⟩

@[simp] theorem mirrorWord_length (w : BraidWord n) : (mirrorWord w).length = w.length := List.length_map _

def mirror (b : Braid) : Braid := ⟨b.gaps, mirrorWord b.word⟩

@[simp] theorem mirror_knot (b : Braid) : IsKnot (mirror b) ↔ IsKnot b := by
  simp [mirror, mirrorWord, IsKnot, List.map_map, Function.comp_def]

private def flip {m k : Nat} (h : k = m) (bits : Fin m → Bool) (i : Fin k) : Bool :=
  !bits (Fin.cast h i)

/-- The same smoothing in the sign-reversed braid uses the opposite cube bit. -/
def mirrorBits (w : BraidWord n) (bits : Fin w.length → Bool) : Fin (mirrorWord w).length → Bool :=
  flip (mirrorWord_length w) bits

def unmirrorBits (w : BraidWord n) (bits : Fin (mirrorWord w).length → Bool) : Fin w.length → Bool :=
  flip (mirrorWord_length w).symm bits

@[simp] theorem unmirror_mirrorBits (w : BraidWord n) (bits : Fin w.length → Bool) :
    unmirrorBits w (mirrorBits w bits) = bits := by
  funext i
  simp [unmirrorBits, mirrorBits, flip]

@[simp] theorem mirror_unmirrorBits (w : BraidWord n) (bits : Fin (mirrorWord w).length → Bool) :
    mirrorBits w (unmirrorBits w bits) = bits := by
  funext i
  simp [unmirrorBits, mirrorBits, flip]

private theorem orientedRows_mirror (w : BraidWord n) (bits : Fin w.length → Bool) :
    orientedRows (mirrorWord w) (mirrorBits w bits) = orientedRows w bits := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [orientedRows, List.getElem_ofFn]
  have i : j < w.length := by simpa using hj'
  change atCrossing (mirrorWord w) (mirrorBits w bits) _ = atCrossing w bits ⟨j,i⟩
  unfold atCrossing
  simp only [mirrorWord, List.getElem_map, mirrorBits, flip]
  change ((w[j]'i).index, match (w[j]'i).sign.flip with
      | .positive => !bits ⟨j,i⟩
      | .negative => !!bits ⟨j,i⟩) = _
  cases h : w[j]'i |>.sign <;> simp [Sign.flip]

@[simp] theorem rows_mirror (w : BraidWord n) (bits : Fin w.length → Bool) :
    rows (mirrorWord w) (mirrorBits w bits) = rows w bits :=
  congrArg (List.map toRouting) (orientedRows_mirror w bits)

private theorem rows_unmirror (w : BraidWord n) (bits : Fin (mirrorWord w).length → Bool) :
    rows w (unmirrorBits w bits) = rows (mirrorWord w) bits := by
  rw [← rows_mirror, mirror_unmirrorBits]

/-- Pair the enhanced states with identical smoothing graph and labels. -/
def mirrorState {w : BraidWord n} (s : State w) : State (mirrorWord w) :=
  ⟨mirrorBits w s.bits, s.labels, by rw [rows_mirror]; exact s.valid⟩

def unmirrorState {w : BraidWord n} (s : State (mirrorWord w)) : State w :=
  ⟨unmirrorBits w s.bits, s.labels, by rw [rows_unmirror]; exact s.valid⟩

@[simp] theorem mirrorState_bits {w : BraidWord n} (s : State w) :
    (mirrorState s).bits = mirrorBits w s.bits := rfl

@[simp] theorem mirrorState_labels {w : BraidWord n} (s : State w) :
    (mirrorState s).labels = s.labels := rfl

@[simp] theorem mirrorState_color {w : BraidWord n} (s : State w) :
    (mirrorState s).color = s.color := rfl

@[simp] theorem unmirror_mirrorState {w : BraidWord n} (s : State w) :
    unmirrorState (mirrorState s) = s :=
  State.ext_by_bits_color (unmirror_mirrorBits w s.bits) rfl

@[simp] theorem mirror_unmirrorState {w : BraidWord n} (s : State (mirrorWord w)) :
    mirrorState (unmirrorState s) = s :=
  State.ext_by_bits_color (mirror_unmirrorBits w s.bits) rfl

private theorem mirrorState_injective {w : BraidWord n} : Function.Injective (mirrorState (w := w)) :=
  fun _ _ h => by simpa using congrArg unmirrorState h

/-- The correspondence enumerates every mirror state exactly once. -/
theorem mirrorStates_perm (w : BraidWord n) :
    ((states w).map mirrorState).Perm (states (mirrorWord w)) := by
  apply (List.perm_ext_iff_of_nodup ((states_nodup w).map _ (fun _ _ h eq => h (mirrorState_injective eq)))
    (states_nodup _)).mpr
  intro t
  exact ⟨fun _ => mem_states _, fun _ => List.mem_map.mpr ⟨unmirrorState t, mem_states _, mirror_unmirrorState t⟩⟩

@[simp] theorem mirror_canonical (w : BraidWord n) : mirrorState (canonical w) = canonical (mirrorWord w) := by
  apply State.ext_by_bits_color
  · funext i
    simp only [mirrorState_bits, canonical, canonicalBits, mirrorWord, List.getElem_map]
    change (!(match w[i.val].sign with | .positive => false | .negative => true)) = _
    cases w[i.val] |>.sign <;> rfl
  · simp only [mirrorState_color, canonical_color]
    funext x
    simp [canonicalColor]

private theorem ofFn_flip {m k : Nat} (h : k = m) (bits : Fin m → Bool) :
    List.ofFn (flip h bits) = (List.ofFn bits).map Bool.not := by
  subst k
  apply List.ext_getElem (by simp)
  simp [flip]

private theorem codeHeight_mirror (w : BraidWord n) (bits : Fin w.length → Bool) :
    codeHeight (mirrorBits w bits) + codeHeight bits = w.length := by
  unfold codeHeight mirrorBits
  rw [ofFn_flip, List.countP_map]
  have h := List.length_eq_countP_add_countP id (l := List.ofFn bits)
  have eq : (fun a : Bool => decide (¬ id a = true)) = Bool.not := by
    funext a
    cases a <;> rfl
  rw [eq, List.length_ofFn] at h
  exact (Nat.add_comm _ _).trans h.symm

private theorem negativeCrossings_mirror (w : BraidWord n) :
    negativeCrossings (mirrorWord w) + negativeCrossings w = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    unfold negativeCrossings at ih ⊢
    cases sign : c.sign <;> simp [mirrorWord, sign, Sign.flip] at ih ⊢ <;> omega

@[simp] theorem writhe_mirror (w : BraidWord n) : writhe (mirrorWord w) = -writhe w := by
  have flipExp (s : Sign) : s.flip.exponent = -s.exponent := by cases s <;> decide
  induction w with
  | nil => rfl
  | cons c w ih =>
    change c.sign.flip.exponent + writhe (mirrorWord w) = -(c.sign.exponent + writhe w)
    rw [flipExp, ih, Int.neg_add]

@[simp] theorem homological_mirror {w : BraidWord n} (s : State w) :
    (mirrorState s).bidegree.1 = -s.bidegree.1 := by
  have a := codeHeight_mirror w s.bits
  have b := negativeCrossings_mirror w
  change homologicalDegree (mirrorWord w) (codeHeight (mirrorBits w s.bits)) =
    -homologicalDegree w (codeHeight s.bits)
  unfold homologicalDegree
  omega

@[simp] theorem quantumShift_mirror {w : BraidWord n} (s : State w) :
    quantumShift (mirrorWord w) (mirrorState s).height = -quantumShift w s.height := by
  unfold quantumShift
  have h := homological_mirror s
  change homologicalDegree (mirrorWord w) (mirrorState s).height = -homologicalDegree w s.height at h
  rw [h, writhe_mirror, Int.neg_add]

theorem quantum_mirror {w : BraidWord n} (s : State w) :
    (mirrorState s).bidegree.2 = -quantumShift w s.height + labelDegree s.labels := by
  change quantumShift (mirrorWord w) (mirrorState s).height + labelDegree s.labels = _
  rw [quantumShift_mirror]

private def mirrorIndex (w : BraidWord n) (i : Fin w.length) : Fin (mirrorWord w).length :=
  Fin.cast (mirrorWord_length w).symm i

@[simp] private theorem mirrorBits_at (w : BraidWord n) (bits : Fin w.length → Bool) (i : Fin w.length) :
    mirrorBits w bits (mirrorIndex w i) = !bits i := by simp [mirrorBits, mirrorIndex, flip]

private theorem mirror_uphill_iff {w : BraidWord n} (i : Fin w.length) (s t : State w) :
    (s.bits i = false ∧ t.bits = raise s.bits i) ↔
      ((mirrorState t).bits (mirrorIndex w i) = false ∧
        (mirrorState s).bits = raise (mirrorState t).bits (mirrorIndex w i)) := by
  constructor
  · rintro ⟨enabled, raised⟩
    refine ⟨by simp [raised], ?_⟩
    funext j
    let k := Fin.cast (mirrorWord_length w) j
    have jEq : j = mirrorIndex w k := Fin.ext rfl
    rw [jEq]
    change (mirrorState s).bits (mirrorIndex w k) =
      raise (mirrorState t).bits (mirrorIndex w i) (mirrorIndex w k)
    by_cases h : k = i
    · rw [h, raise_same, mirrorState_bits, mirrorBits_at, enabled]
      rfl
    · have off : mirrorIndex w k ≠ mirrorIndex w i := fun eq =>
        h (Fin.ext (congrArg (fun j : Fin (mirrorWord w).length => j.val) eq))
      rw [raise_other _ off]
      simp [raised, raise_other _ h]
  · rintro ⟨enabled, raised⟩
    have atBit := congrFun raised (mirrorIndex w i)
    refine ⟨by simpa using atBit, ?_⟩
    funext j
    have h := congrFun raised (mirrorIndex w j)
    by_cases eq : j = i
    · subst j
      simp only [mirrorState_bits, mirrorBits_at] at enabled
      simpa using enabled
    · have off : mirrorIndex w j ≠ mirrorIndex w i := fun he =>
        eq (Fin.ext (congrArg (fun k : Fin (mirrorWord w).length => k.val) he))
      rw [raise_other _ off] at h
      simpa only [mirrorState_bits, mirrorBits_at, Bool.not_not, raise_other _ eq] using congrArg Bool.not h.symm

private theorem idempotent_edge_iff {w : BraidWord n} (i : Fin w.length) (s t : State w) :
    edgeCoefficient idempotentRule i s t = true ↔
      (s.bits i = false ∧ t.bits = raise s.bits i) ∧ s.color = t.color := by
  rw [edgeCoefficient_iff]
  exact ⟨fun ⟨enabled, raised, h⟩ => ⟨⟨enabled, raised⟩, (diagonal_iff_color i s t enabled raised).mp h⟩,
    fun ⟨⟨enabled, raised⟩, color⟩ => ⟨enabled, raised, (diagonal_iff_color i s t enabled raised).mpr color⟩⟩

private theorem mirror_edge {w : BraidWord n} (i : Fin w.length) (s t : State w) :
    edgeCoefficient idempotentRule (mirrorIndex w i) (mirrorState t) (mirrorState s) =
      edgeCoefficient idempotentRule i s t := by
  apply Bool.eq_iff_iff.mpr
  simp only [idempotent_edge_iff, mirrorState_color, ← mirror_uphill_iff i s t]
  exact and_congr_right (fun _ => eq_comm)

private theorem mirrorIndices_perm (w : BraidWord n) :
    ((List.finRange w.length).map (mirrorIndex w)).Perm (List.finRange (mirrorWord w).length) := by
  have injective : Function.Injective (mirrorIndex w) := fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin (mirrorWord w).length => i.val) h)
  apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map _ (fun _ _ h e => h (injective e)))
    (List.nodup_finRange _)).mpr
  intro j
  exact ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr
    ⟨Fin.cast (mirrorWord_length w) j, List.mem_finRange _, Fin.ext rfl⟩⟩

/-- Matrix coefficient of the concrete idempotent differential. -/
def idempotentMatrix {w : BraidWord n} (s t : State w) : Bool :=
  sum (List.finRange w.length) fun i => edgeCoefficient idempotentRule i s t

theorem idempotent_apply {w : BraidWord n} (v : Vector (State w)) (t : State w) :
    BarNatan.differential v t = sum (states w) (fun s => v s && idempotentMatrix s t) := by
  rw [← extendWith_idempotent]
  unfold extendWith idempotentMatrix
  apply sum_congr
  intro s _
  exact sum_and_left _ _ _

/-- The mirror idempotent differential has the transposed matrix. -/
theorem mirror_idempotentMatrix {w : BraidWord n} (s t : State w) :
    idempotentMatrix (mirrorState t) (mirrorState s) = idempotentMatrix s t := by
  unfold idempotentMatrix
  rw [← sum_perm (mirrorIndices_perm w), sum_map_eq]
  exact sum_congr (fun i _ => mirror_edge i s t)

theorem sum_mirror (w : BraidWord n) (f : State (mirrorWord w) → Bool) :
    sum (states (mirrorWord w)) f = sum (states w) (fun s => f (mirrorState s)) := by
  rw [← sum_perm (mirrorStates_perm w), sum_map_eq]

end Jones.Khovanov.MirrorCube
