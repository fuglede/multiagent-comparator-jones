import Init.Data.BitVec.Lemmas
import Init.Data.List.Find
import Proofs.KhovanovLinearization

/-! Exact column-span membership over F₂ with packed columns. -/

namespace Jones.Khovanov.PackedColumnSpan

inductive InSpan (columns : List (BitVec width)) : BitVec width → Prop where
  | zero : InSpan columns 0
  | add {column v : BitVec width} : column ∈ columns → InSpan columns v → InSpan columns (column ^^^ v)

namespace InSpan

theorem column {columns : List (BitVec width)} {v : BitVec width} (member : v ∈ columns) :
    InSpan columns v := by simpa using add member zero

theorem xor {columns : List (BitVec width)} {x y : BitVec width}
    (first : InSpan columns x) (second : InSpan columns y) : InSpan columns (x ^^^ y) := by
  induction first with
  | zero => simpa using second
  | add member _ ih => simpa [BitVec.xor_assoc] using add member ih

theorem map_generators {old new : List (BitVec width)} {v : BitVec width}
    (h : InSpan old v) (includeColumn : ∀ a ∈ old, InSpan new a) : InSpan new v := by
  induction h with
  | zero => exact zero
  | add member _ ih => exact (includeColumn _ member).xor ih

end InSpan

private def clearRow (row : Nat) (pivot v : BitVec width) : BitVec width :=
  if v.getLsbD row then pivot ^^^ v else v

private theorem clearRow_xor (row : Nat) (pivot a b : BitVec width) :
    clearRow row pivot (a ^^^ b) = clearRow row pivot a ^^^ clearRow row pivot b := by
  cases ha : a.getLsbD row <;> cases hb : b.getLsbD row <;>
    simp [clearRow,ha,hb] <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
    simp only [BitVec.getLsbD_xor] <;>
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases pivot.getLsbD i <;> rfl

private theorem clearRow_span {columns : List (BitVec width)} {v pivot : BitVec width}
    (row : Nat) (member : pivot ∈ columns) :
    InSpan (columns.map (clearRow row pivot)) (clearRow row pivot v) ↔ InSpan columns v := by
  constructor
  · intro adjusted
    have included := adjusted.map_generators (new := columns) (fun u hu => by
      obtain ⟨col,hCol,rfl⟩ := List.mem_map.mp hu
      by_cases marked : col.getLsbD row
      · simpa [clearRow,marked] using InSpan.add member (InSpan.column hCol)
      · simpa [clearRow,marked] using InSpan.column hCol)
    by_cases marked : v.getLsbD row
    · have lifted := InSpan.add member included
      simpa [clearRow,marked,← BitVec.xor_assoc] using lifted
    · simpa [clearRow,marked] using included
  · intro h
    induction h with
    | zero => simpa [clearRow] using (InSpan.zero (columns := columns.map (clearRow row pivot)))
    | add present _ ih =>
      rw [clearRow_xor]
      exact InSpan.add (List.mem_map_of_mem present) ih

private def clearColumns (row : Nat) (pivot : BitVec width) (columns : List (BitVec width)) :
    List (BitVec width) :=
  columns.filterMap fun v =>
    let updated := clearRow row pivot v
    if updated == 0 then none else some updated

private theorem mem_clearColumns (row : Nat) (pivot : BitVec width) (columns : List (BitVec width))
    (v : BitVec width) :
    v ∈ clearColumns row pivot columns ↔ v ∈ columns.map (clearRow row pivot) ∧ v ≠ 0 := by
  simp only [clearColumns,List.mem_filterMap,List.mem_map]
  constructor
  · rintro ⟨col,member,eq⟩
    by_cases zero : clearRow row pivot col = 0
    · have eqZero := beq_iff_eq.mpr zero
      simp only [eqZero,ite_true] at eq
      cases eq
    · have notZero := beq_eq_false_iff_ne.mpr zero
      simp only [notZero,Bool.false_eq_true,ite_false,Option.some.injEq] at eq
      exact ⟨⟨col,member,eq⟩,eq ▸ zero⟩
  · rintro ⟨⟨col,member,rfl⟩,zero⟩
    have notZero := beq_eq_false_iff_ne.mpr zero
    exact ⟨col,member,by simp only [notZero,Bool.false_eq_true,ite_false]⟩

private theorem clearColumns_span (row : Nat) (pivot : BitVec width) (columns : List (BitVec width))
    (v : BitVec width) : InSpan (clearColumns row pivot columns) v ↔
      InSpan (columns.map (clearRow row pivot)) v := by
  constructor
  · intro h
    exact h.map_generators (fun col member => InSpan.column ((mem_clearColumns _ _ _ _).mp member).1)
  · intro h
    apply h.map_generators
    intro col member
    by_cases zero : col = 0
    · subst col
      exact InSpan.zero
    · exact InSpan.column ((mem_clearColumns _ _ _ _).mpr ⟨member,zero⟩)

/-- Restrict the span to vectors whose bits at the given rows are zero. -/
def zeroRowGenerators : List Nat → List (BitVec width) → List (BitVec width)
  | [], columns => columns
  | row :: rest, columns =>
    match columns.find? (fun v => v.getLsbD row) with
    | none => zeroRowGenerators rest columns
    | some pivot => zeroRowGenerators rest (clearColumns row pivot columns)

private theorem InSpan.row_zero {columns : List (BitVec width)} {v : BitVec width} {row : Nat}
    (span : InSpan columns v) (columnsZero : ∀ c ∈ columns, c.getLsbD row = false) :
    v.getLsbD row = false := by
  induction span with
  | zero => simp
  | add member _ ih => simp [BitVec.getLsbD_xor, columnsZero _ member, ih]

theorem zeroRowGenerators_correct (rows : List Nat) (columns : List (BitVec width)) (v : BitVec width) :
    InSpan (zeroRowGenerators rows columns) v ↔
      InSpan columns v ∧ ∀ row ∈ rows, v.getLsbD row = false := by
  induction rows generalizing columns with
  | nil => simp [zeroRowGenerators]
  | cons row rest ih =>
    unfold zeroRowGenerators
    cases found : columns.find? (fun c => c.getLsbD row) with
    | none =>
      rw [ih]
      have allZero (c : BitVec width) (member : c ∈ columns) : c.getLsbD row = false :=
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp found c member)
      exact ⟨fun ⟨span, zeroRest⟩ => ⟨span, fun i member =>
        (List.mem_cons.mp member).elim (fun equal => equal ▸ span.row_zero allZero) (zeroRest i)⟩,
        fun ⟨span, zeroAll⟩ => ⟨span, fun i member => zeroAll i (List.mem_cons_of_mem _ member)⟩⟩
    | some pivot =>
      rw [ih]
      have member := List.mem_of_find?_eq_some found
      have pivotBit := List.find?_some found
      have allZero (c : BitVec width) (selected : c ∈ clearColumns row pivot columns) :
          c.getLsbD row = false := by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ((mem_clearColumns _ _ _ _).mp selected).1
        cases bit : x.getLsbD row <;> simp [clearRow, bit, pivotBit, BitVec.getLsbD_xor]
      have span_iff : InSpan (clearColumns row pivot columns) v ↔
          InSpan columns v ∧ v.getLsbD row = false := by
        constructor
        · intro span
          have atRow := span.row_zero allZero
          have adjust : clearRow row pivot v = v := by simp [clearRow, atRow]
          exact ⟨(clearRow_span row member).mp
            (adjust.symm ▸ (clearColumns_span row pivot columns v).mp span), atRow⟩
        · rintro ⟨span, atRow⟩
          have adjusted := (clearRow_span row member).mpr span
          apply (clearColumns_span row pivot columns v).mpr
          simpa [clearRow, atRow] using adjusted
      rw [span_iff]
      simp [and_assoc]

/-- Eliminate each row in turn, using a packed xor to clear a row from
each other column and from the target. Drop zero columns and stop as
soon as the target becomes zero. -/
def containsWithin : List Nat → List (BitVec width) → BitVec width → Bool
  | [], _, target => target == 0
  | row :: rest, columns, target =>
    if target == 0 then true else
    match columns.find? (fun v => v.getLsbD row) with
    | none => !target.getLsbD row && containsWithin rest columns target
    | some pivot => containsWithin rest (clearColumns row pivot columns) (clearRow row pivot target)

private theorem zeroOutside_cons {row : Nat} {rest : List Nat} {v : BitVec width}
    (old : ∀ i, i ∉ row :: rest → v.getLsbD i = false) (atRow : v.getLsbD row = false) :
    ∀ i, i ∉ rest → v.getLsbD i = false := by
  intro i outside
  by_cases same : i = row
  · exact same ▸ atRow
  · exact old i (by simp [same,outside])

private theorem clearRow_zeroOutside {row : Nat} {rest : List Nat} {pivot v : BitVec width}
    (atRow : pivot.getLsbD row = true)
    (pivotOutside : ∀ i, i ∉ row :: rest → pivot.getLsbD i = false)
    (outside : ∀ i, i ∉ row :: rest → v.getLsbD i = false) :
    ∀ i, i ∉ rest → (clearRow row pivot v).getLsbD i = false := by
  apply zeroOutside_cons (row := row)
  · intro i hi
    cases h : v.getLsbD row <;> simp [clearRow,h,pivotOutside i hi,outside i hi]
  · cases h : v.getLsbD row <;> simp [clearRow,h,atRow]

theorem containsWithin_correct (rows : List Nat) (columns : List (BitVec width)) (target : BitVec width)
    (outsideColumns : ∀ v ∈ columns, ∀ i, i ∉ rows → v.getLsbD i = false)
    (outsideTarget : ∀ i, i ∉ rows → target.getLsbD i = false) :
    containsWithin rows columns target = true ↔ InSpan columns target := by
  induction rows generalizing columns target with
  | nil =>
    have zero : target = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simpa using outsideTarget i (by simp)
    simpa [containsWithin,zero] using (InSpan.zero (columns := columns))
  | cons row rest ih =>
    by_cases zero : target = 0
    · subst target
      simpa [containsWithin] using (InSpan.zero (columns := columns))
    have notZero : (target == (0 : BitVec width)) = false := beq_eq_false_iff_ne.mpr zero
    simp only [containsWithin,notZero,Bool.false_eq_true,ite_false]
    cases found : columns.find? (fun v => v.getLsbD row) with
    | none =>
      have noEntry (v : BitVec width) (member : v ∈ columns) : v.getLsbD row = false :=
        Bool.eq_false_iff.mpr (List.find?_eq_none.mp found v member)
      have noSpanEntry {v : BitVec width} (inSpan : InSpan columns v) : v.getLsbD row = false := by
        induction inSpan with
        | zero => simp
        | add member _ prev => simp [noEntry _ member,prev]
      by_cases atTarget : target.getLsbD row = false
      · simp only [atTarget,Bool.not_false,Bool.true_and]
        exact ih columns target (fun v h => zeroOutside_cons (outsideColumns v h) (noEntry v h))
          (zeroOutside_cons outsideTarget atTarget)
      · have mark : target.getLsbD row = true := by cases req : target.getLsbD row <;> simp_all
        simp only [mark,Bool.not_true,Bool.false_and,Bool.false_eq_true]
        exact ⟨False.elim,fun inSpan => atTarget (noSpanEntry inSpan)⟩
    | some pivot =>
      have member := List.mem_of_find?_eq_some found
      have atRow := List.find?_some found
      exact (ih _ _ (fun column h => by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((mem_clearColumns _ _ _ _).mp h).1
        exact clearRow_zeroOutside atRow (outsideColumns pivot member) (outsideColumns v hv))
        (clearRow_zeroOutside atRow (outsideColumns pivot member) outsideTarget)).trans
          ((clearColumns_span _ _ _ _).trans (clearRow_span row member))

/-- Test membership in the span of an arbitrary finite packed matrix. -/
def contains (columns : List (BitVec width)) (target : BitVec width) : Bool :=
  if target == 0 then true else containsWithin (List.range width) columns target

theorem contains_correct (columns : List (BitVec width)) (target : BitVec width) :
    contains columns target = true ↔ InSpan columns target := by
  by_cases zero : target = 0
  · subst target
    simpa [contains] using (InSpan.zero (columns := columns))
  simp only [contains,beq_iff_eq,ite_eq_right zero]
  have outside (v : BitVec width) (i : Nat) (notRow : i ∉ List.range width) : v.getLsbD i = false := by
    exact BitVec.getLsbD_of_ge v i (Nat.le_of_not_gt (fun lt => notRow (List.mem_range.mpr lt)))
  exact containsWithin_correct _ _ _ (fun v _ => outside v) (outside target)

private def columnPivots : List Nat → List (BitVec width) → List (Nat × Option (BitVec width))
  | [], _ => []
  | row :: rest, columns =>
    match columns.find? (fun v => v.getLsbD row) with
    | none => (row, none) :: columnPivots rest columns
    | some pivot => (row, some pivot) :: columnPivots rest (clearColumns row pivot columns)

private def containsUsingPivots : List (Nat × Option (BitVec width)) → BitVec width → Bool
  | [], target => target == 0
  | (row, pivot) :: rest, target =>
    if target == 0 then true else
    match pivot with
    | none => !target.getLsbD row && containsUsingPivots rest target
    | some col => containsUsingPivots rest (clearRow row col target)

private theorem containsUsingPivots_eq (rows : List Nat) (columns : List (BitVec width)) (target : BitVec width) :
    containsUsingPivots (columnPivots rows columns) target = containsWithin rows columns target := by
  induction rows generalizing columns target with
  | nil => rfl
  | cons row rest ih =>
    unfold columnPivots containsWithin
    cases columns.find? (fun v => v.getLsbD row) <;> simp only [containsUsingPivots, ih]

/-- Compute the column pivots once for repeated span tests. -/
def prepareContains (columns : List (BitVec width)) : BitVec width → Bool :=
  let pivots := columnPivots (List.range width) columns
  containsUsingPivots pivots

theorem prepareContains_eq (columns : List (BitVec width)) (target : BitVec width) :
    prepareContains columns target = contains columns target := by
  rw [prepareContains, containsUsingPivots_eq, contains]
  split
  next zero =>
    have same := beq_iff_eq.mp zero
    subst target
    cases List.range width <;> simp [containsWithin]
  next => rfl

open Linearization in
/-- Evaluate a packed row mask as an F₂-linear functional. -/
def dot (mask v : BitVec width) : Bool :=
  sum (List.range width) fun i => mask.getLsbD i && v.getLsbD i

private theorem dot_comm (a b : BitVec width) : dot a b = dot b a := by
  apply Linearization.sum_congr
  intro i _
  exact Bool.and_comm _ _

theorem dot_xor (mask a b : BitVec width) : dot mask (a ^^^ b) = (dot mask a ^^ dot mask b) := by
  simp only [dot,BitVec.getLsbD_xor,Bool.and_xor_distrib_left,Linearization.sum_xor]

private theorem dot_xor_left (a b v : BitVec width) : dot (a ^^^ b) v = (dot a v ^^ dot b v) := by
  rw [dot_comm (a ^^^ b) v,dot_xor,dot_comm v a,dot_comm v b]

@[simp] private theorem dot_zero (mask : BitVec width) : dot mask 0 = false := by simp [dot]

private theorem dot_single_row (v : BitVec width) {row : Nat} (valid : row < width) :
    dot (BitVec.twoPow width row) v = v.getLsbD row := by
  rw [dot, ← Linearization.sum_delta (List.range width) List.nodup_range row (List.mem_range.mpr valid) v.getLsbD]
  apply Linearization.sum_congr
  intro i _
  rw [BitVec.getLsbD_twoPow]
  by_cases same : row = i
  · subst i
    simp [valid]
  · simp [valid,same]

private def pullback (width : Nat) (row : Nat) (pivot mask : BitVec width) : BitVec width :=
  if dot mask pivot then mask ^^^ BitVec.twoPow width row else mask

private theorem dot_pullback (pivot mask v : BitVec width) {row : Nat} (valid : row < width) :
    dot (pullback width row pivot mask) v = dot mask (clearRow row pivot v) := by
  cases atPivot : dot mask pivot <;> cases atRow : v.getLsbD row <;>
    simp [pullback,clearRow,dot_xor,dot_xor_left,dot_single_row v valid,atRow,atPivot,Bool.xor_comm]

/-- A row mask that vanishes on all columns and is one on the target. -/
def Separates (columns : List (BitVec width)) (target mask : BitVec width) : Prop :=
  dot mask target = true ∧ ∀ v ∈ columns, dot mask v = false

/-- Verify a supplied certificate of column-span exclusion. -/
def checkObstruction (columns : List (BitVec width)) (target mask : BitVec width) : Bool :=
  dot mask target && columns.all (fun v => !dot mask v)

theorem checkObstruction_correct (columns : List (BitVec width)) (target mask : BitVec width) :
    checkObstruction columns target mask = true ↔ Separates columns target mask := by
  simp [checkObstruction,Separates,List.all_eq_true]

theorem not_inSpan_of_separates {columns : List (BitVec width)} {target mask : BitVec width}
    (witness : Separates columns target mask) : ¬ InSpan columns target := by
  have zeroOnSpan {v : BitVec width} (h : InSpan columns v) : dot mask v = false := by
    induction h with
    | zero => exact dot_zero mask
    | add member _ previous => rw [dot_xor,witness.2 _ member,previous]; rfl
  intro targetInSpan
  exact Bool.false_ne_true ((zeroOnSpan targetInSpan).symm.trans witness.1)

/-- If elimination fails, pull a separating row back through the
elimination steps as one packed row mask. -/
private def obstructionWithin : List Nat → List (BitVec width) → BitVec width → Option (BitVec width)
  | [], _, _ => none
  | row :: rest, columns, target =>
    if target == 0 then none else
    match columns.find? (fun v => v.getLsbD row) with
    | none => if target.getLsbD row then some (BitVec.twoPow width row)
        else obstructionWithin rest columns target
    | some pivot => (obstructionWithin rest (clearColumns row pivot columns) (clearRow row pivot target)).map
        (pullback width row pivot)

private theorem obstructionWithin_sound (rows : List Nat) (columns : List (BitVec width))
    (target mask : BitVec width) (valid : ∀ i ∈ rows, i < width)
    (found : obstructionWithin rows columns target = some mask) : Separates columns target mask := by
  induction rows generalizing columns target mask with
  | nil => simp [obstructionWithin] at found
  | cons row rest ih =>
    have tailValid : ∀ i ∈ rest, i < width := fun i member => valid i (List.mem_cons_of_mem _ member)
    have bounds : row < width := valid row List.mem_cons_self
    by_cases zero : target = 0
    · subst target
      simp [obstructionWithin] at found
    have notZero : (target == (0 : BitVec width)) = false := beq_eq_false_iff_ne.mpr zero
    simp only [obstructionWithin,notZero,Bool.false_eq_true,ite_false] at found
    cases next : columns.find? (fun v => v.getLsbD row) with
    | none =>
      rw [next] at found
      by_cases marked : target.getLsbD row = true
      · simp only [marked,ite_true,Option.some.injEq] at found
        subst mask
        refine ⟨?_,fun v member => ?_⟩
        · simpa only [dot_single_row target bounds] using marked
        · rw [dot_single_row v bounds]
          exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp next v member)
      · simp only [ite_eq_right marked] at found
        exact ih _ _ _ tailValid found
    | some pivot =>
      rw [next] at found
      obtain ⟨prev,restFound,rfl⟩ := Option.map_eq_some_iff.mp found
      have separator := ih _ _ _ tailValid restFound
      refine ⟨(dot_pullback pivot prev target bounds).trans separator.1,fun v member => ?_⟩
      rw [dot_pullback pivot prev v bounds]
      by_cases vanished : clearRow row pivot v = 0
      · rw [vanished,dot_zero]
      · exact separator.2 _ ((mem_clearColumns _ _ _ _).mpr ⟨List.mem_map_of_mem member,vanished⟩)

private theorem obstructionWithin_isSome (rows : List Nat) (columns : List (BitVec width)) (target : BitVec width)
    (outsideTarget : ∀ i, i ∉ rows → target.getLsbD i = false)
    (outsideColumns : ∀ v ∈ columns, ∀ i, i ∉ rows → v.getLsbD i = false) :
    (obstructionWithin rows columns target).isSome = !containsWithin rows columns target := by
  induction rows generalizing columns target with
  | nil =>
    have zero : target = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simpa using outsideTarget i (by simp)
    simp [zero,obstructionWithin,containsWithin]
  | cons row rest ih =>
    by_cases zero : target = 0
    · simp [zero,obstructionWithin,containsWithin]
    have notZero : (target == (0 : BitVec width)) = false := beq_eq_false_iff_ne.mpr zero
    simp only [obstructionWithin,containsWithin,notZero,Bool.false_eq_true,ite_false]
    cases found : columns.find? (fun v => v.getLsbD row) with
    | none =>
      cases targetBit : target.getLsbD row
      · simp only [Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and]
        exact ih _ _ (zeroOutside_cons outsideTarget targetBit) (fun v member =>
          zeroOutside_cons (outsideColumns v member) (Bool.eq_false_iff.mpr (List.find?_eq_none.mp found v member)))
      · simp
    | some pivot =>
      have member := List.mem_of_find?_eq_some found
      have atRow := List.find?_some found
      simp only [Option.isSome_map]
      apply ih
      · exact clearRow_zeroOutside atRow (outsideColumns pivot member) outsideTarget
      · intro col selected
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((mem_clearColumns _ _ _ _).mp selected).1
        exact clearRow_zeroOutside atRow (outsideColumns pivot member) (outsideColumns v hv)

def findObstruction (columns : List (BitVec width)) (target : BitVec width) : Option (BitVec width) :=
  obstructionWithin (List.range width) columns target

theorem findObstruction_sound {columns : List (BitVec width)} {target mask : BitVec width}
    (found : findObstruction columns target = some mask) : Separates columns target mask :=
  obstructionWithin_sound _ _ _ _ (fun _ => List.mem_range.mp) found

theorem findObstruction_isSome (columns : List (BitVec width)) (target : BitVec width) :
    (findObstruction columns target).isSome = !contains columns target := by
  have outside (v : BitVec width) (i : Nat) (notRow : i ∉ List.range width) : v.getLsbD i = false :=
    BitVec.getLsbD_of_ge v i (Nat.le_of_not_gt (fun lt => notRow (List.mem_range.mpr lt)))
  by_cases zero : target = 0
  · rw [findObstruction,obstructionWithin_isSome _ _ _ (outside target) (fun v _ => outside v)]
    subst target
    cases List.range width <;> simp [contains,containsWithin]
  · simp only [findObstruction,contains,beq_iff_eq,ite_eq_right zero]
    exact obstructionWithin_isSome _ _ _ (outside target) (fun v _ => outside v)

private def combineColumnsOf (read : Nat → Option (BitVec width)) : List Nat → Option (BitVec width)
  | [] => some 0
  | i :: rest => do
    let c ← read i
    let v ← combineColumnsOf read rest
    return c ^^^ v

/-- Verify a combination using an accessor for the selected columns. -/
def checkCombinationOf (read : Nat → Option (BitVec width)) (target : BitVec width) (indices : List Nat) : Bool :=
  combineColumnsOf read indices == some target

/-- Verify a supplied list of column indices by xoring the referenced
columns. Index lookup rejects a malformed certificate. -/
def checkCombination (columns : List (BitVec width)) (target : BitVec width) (indices : List Nat) : Bool :=
  checkCombinationOf (fun i => columns[i]?) target indices

private theorem combineColumns_sound (columns : List (BitVec width)) (indices : List Nat)
    {target : BitVec width} (result : combineColumnsOf (fun i => columns[i]?) indices = some target) : InSpan columns target := by
  induction indices generalizing target with
  | nil =>
    have eq := Option.some.inj result
    subst target
    exact InSpan.zero
  | cons i rest ih =>
    cases item : columns[i]? with
    | none => simp [combineColumnsOf,item] at result
    | some col =>
      have member := List.mem_of_getElem? item
      cases rem : combineColumnsOf (fun i => columns[i]?) rest with
      | none => simp [combineColumnsOf,item,rem] at result
      | some v =>
        have eq : col ^^^ v = target := by simpa [combineColumnsOf,item,rem] using result
        exact eq ▸ InSpan.add member (ih rem)

theorem checkCombination_sound {columns : List (BitVec width)} {target : BitVec width} {indices : List Nat}
    (verified : checkCombination columns target indices = true) : InSpan columns target :=
  combineColumns_sound columns indices (beq_iff_eq.mp verified)

theorem checkCombination_complete {columns : List (BitVec width)} {target : BitVec width}
    (present : InSpan columns target) : ∃ indices, checkCombination columns target indices = true := by
  induction present with
  | zero => exact ⟨[],rfl⟩
  | add member _ ih =>
    obtain ⟨i,valid,atIndex⟩ := List.mem_iff_getElem.mp member
    obtain ⟨rest,works⟩ := ih
    have item := List.getElem?_eq_some_iff.mpr ⟨valid,atIndex⟩
    have combined := beq_iff_eq.mp works
    exact ⟨i :: rest,by simp [checkCombination,checkCombinationOf,combineColumnsOf,item,combined]⟩


end Jones.Khovanov.PackedColumnSpan
