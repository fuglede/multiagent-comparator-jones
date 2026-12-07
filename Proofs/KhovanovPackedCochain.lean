import Proofs.KhovanovPackedColumnSpan
import Proofs.KhovanovReduction

/-! Pack finite cochain projections and transfer boundary tests to bit vectors. -/

namespace Jones.Khovanov.PackedCochain

open Pivot Linearization Reduction PackedColumnSpan

def pack (rows : List α) (v : Vector α) : BitVec rows.length :=
  (BitVec.ofBoolListLE (rows.map v)).cast (List.length_map _)

theorem pack_bit (rows : List α) (v : Vector α) {j : Nat} (valid : j < rows.length) :
    (pack rows v).getLsbD j = v rows[j] := by
  simp [pack, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem valid]

theorem pack_eq_iff (rows : List α) (u v : Vector α) :
    pack rows u = pack rows v ↔ ∀ x ∈ rows, u x = v x := by
  constructor
  · intro eq x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa [pack_bit rows u hi,pack_bit rows v hi] using congrArg (fun w : BitVec rows.length => w.getLsbD i) eq
  · intro eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [pack_bit rows u hi,pack_bit rows v hi]
    exact eq rows[i] (List.getElem_mem hi)

theorem pack_zero (rows : List α) : pack rows (zero : Vector α) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [pack,zero,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem pack_add (rows : List α) (u v : Vector α) :
    pack rows (add u v) = pack rows u ^^^ pack rows v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [pack,add,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem pack_basis_index [DecidableEq α] (rows : List α) (nd : rows.Nodup) {i : Nat}
    (valid : i < rows.length) : pack rows (basis rows[i]) = BitVec.twoPow rows.length i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pack_bit _ _ hj, BitVec.getLsbD_twoPow]
  have same : rows[i] = rows[j] ↔ i = j := by
    constructor
    · intro equal
      have indices := congrArg rows.idxOf equal
      rwa [nd.idxOf_getElem i valid, nd.idxOf_getElem j hj] at indices
    · intro equal
      subst j
      rfl
  simp [basis, valid, same]

def projectedColumns {α : Type} [DecidableEq α] (d : Complex α) (rows sources : List α) :
    List (BitVec rows.length) := sources.map fun s => pack rows (d.d (basis s))

theorem projected_boundaries {α : Type} [DecidableEq α] (d : Complex α)
    (nodes rows sources : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes)
    (omitted : ∀ a, a ∉ sources → pack rows (d.d (basis a)) = 0) (target : BitVec rows.length) :
    InSpan (projectedColumns d rows sources) target ↔ ∃ w, pack rows (d.d w) = target := by
  constructor
  · intro span
    induction span with
    | zero => exact ⟨zero, by simp [pack_zero]⟩
    | add member _ ih =>
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp member
      obtain ⟨w,rfl⟩ := ih
      exact ⟨add (basis s) w, by rw [d.map_add, pack_add]⟩
  · rintro ⟨w,rfl⟩
    have spanColumn (s : α) : InSpan (projectedColumns d rows sources) (pack rows (d.d (basis s))) := by
      by_cases member : s ∈ sources
      · exact InSpan.column (List.mem_map_of_mem member)
      · rw [omitted s member]
        exact InSpan.zero
    let columns (ss : List α) : Vector α := fun a => sum ss (fun s => w s && d.d (basis s) a)
    have represent : d.d w = columns nodes := funext (FiniteComplex.differential_columns nodes nd complete d w)
    have combine (ss : List α) : InSpan (projectedColumns d rows sources) (pack rows (columns ss)) := by
      induction ss with
      | nil =>
        change InSpan (projectedColumns d rows sources) (pack rows zero)
        rw [pack_zero]
        exact InSpan.zero
      | cons s rest ih =>
        change InSpan (projectedColumns d rows sources) (pack rows (add (scale (w s) (d.d (basis s))) (columns rest)))
        rw [pack_add]
        apply InSpan.xor _ ih
        cases h : w s
        · rw [scale_false, pack_zero]
          exact InSpan.zero
        · simpa only [scale_true] using spanColumn s
    rw [represent]
    exact combine nodes

/-- Toggle one row for each listed output. Repeated outputs cancel modulo two. -/
def packedOutputs [BEq α] (rows : List α) (outputs : List α) : BitVec rows.length :=
  outputs.foldr (fun s rest => BitVec.twoPow rows.length (rows.idxOf s) ^^^ rest) 0

theorem packedOutputs_eq [BEq α] [LawfulBEq α] (rows : List α) (nd : rows.Nodup)
    (outputs : List α) : packedOutputs rows outputs = pack rows (coefficient outputs) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [pack_bit _ _ hj]
  induction outputs with
  | nil => simp [packedOutputs, coefficient]
  | cons s rest ih =>
    change (BitVec.twoPow rows.length (rows.idxOf s) ^^^ packedOutputs rows rest).getLsbD j =
      ((s == rows[j]) ^^ coefficient rest rows[j])
    rw [BitVec.getLsbD_xor, ih, BitVec.getLsbD_twoPow]
    have same : rows.idxOf s = j ↔ s = rows[j] := by
      constructor
      · intro eq
        have valid : rows.idxOf s < rows.length := by rwa [eq]
        simpa only [eq] using (List.getElem_idxOf valid).symm
      · intro eq
        rw [eq, nd.idxOf_getElem j hj]
    have bit : (decide (rows.idxOf s < rows.length) && decide (rows.idxOf s = j)) = (s == rows[j]) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun has => same.mp has.2, fun eq => ⟨(same.mpr eq).symm ▸ hj, same.mpr eq⟩⟩
    rw [bit]

end Jones.Khovanov.PackedCochain
