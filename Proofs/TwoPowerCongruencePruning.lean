import Proofs.TwoPowerCongruenceBalancedRelations

/-! Unit entries at leaf vertices allow a row and a column to be removed
without introducing new matrix entries or changing the remaining target.
A leaf column determines its sole equation. A leaf row with zero target
forces its sole unknown to be zero modulo the modulus. -/

namespace Jones.Khovanov.TwoPowerCongruence

private def Equations (m : Int) (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) : Prop :=
  ∃ x : Fin c → Int, ∀ i ∈ rows, m ∣ b i - dot cols (a i) x

private def unitEntry (z : Int) : Bool := z == 1 || z == -1

private def soleUnit (xs : List ι) (f : ι → Int) : Option ι :=
  match xs.filter (fun x => f x != 0) with
  | [x] => if unitEntry (f x) then some x else none
  | _ => none

private theorem soleUnit_spec {xs : List ι} {f : ι → Int} {x : ι}
    (found : soleUnit xs f = some x) :
    x ∈ xs ∧ (f x = 1 ∨ f x = -1) ∧ ∀ y ∈ xs, y ≠ x → f y = 0 := by
  unfold soleUnit at found
  split at found
  next y filtered =>
    split at found
    next isUnit =>
      cases found
      have inside : x ∈ xs.filter (fun y => f y != 0) := by simp [filtered]
      refine ⟨(List.mem_filter.mp inside).1, by simpa [unitEntry] using isUnit, ?_⟩
      intro y hy other
      apply Classical.byContradiction
      intro nonzero
      have present : y ∈ xs.filter (fun y => f y != 0) :=
        List.mem_filter.mpr ⟨hy, by simpa using nonzero⟩
      exact other (by simpa [filtered] using present)
    next => contradiction
  next => contradiction

private theorem soleUnit_complete [BEq ι] [LawfulBEq ι] (xs : List ι) (f : ι → Int) (x : ι)
    (nodup : xs.Nodup) (member : x ∈ xs) (sign : f x = 1 ∨ f x = -1)
    (zero : ∀ y ∈ xs, y ≠ x → f y = 0) : soleUnit xs f = some x := by
  have filtered : xs.filter (fun y => f y != 0) = xs.filter (· == x) := by
    apply List.filter_congr
    intro y hy
    by_cases same : y = x
    · subst y
      rcases sign with positive | negative
      · simp [positive]
      · simp [negative]
    · simp [same,zero y hy same]
  rw [soleUnit,filtered,List.filter_beq,nodup.count_of_mem member]
  rcases sign with positive | negative
  · simp [unitEntry,positive]
  · simp [unitEntry,negative]

private def leafPivot (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option (Fin r × Fin c) :=
  (cols.findSome? fun s => (soleUnit rows (fun i => a i s)).map fun i => (i,s)).or
    (rows.findSome? fun i =>
      if b i == 0 then (soleUnit cols (a i)).map fun s => (i,s) else none)

private theorem leafPivot_preserves_zero_pattern (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b d : Fin r → Int) (zero : ∀ i, b i = 0 ↔ d i = 0) :
    leafPivot rows cols a b = leafPivot rows cols a d := by
  have same : (fun i : Fin r => if b i == 0 then (soleUnit cols (a i)).map fun s => (i,s) else none) =
      (fun i : Fin r => if d i == 0 then (soleUnit cols (a i)).map fun s => (i,s) else none) := by
    funext i
    simp only [beq_iff_eq,zero i]
  unfold leafPivot
  rw [same]

private theorem leafPivot_spec {rows : List (Fin r)} {cols : List (Fin c)}
    {a : Fin r → Fin c → Int} {b : Fin r → Int} {i : Fin r} {s : Fin c}
    (found : leafPivot rows cols a b = some (i,s)) :
    i ∈ rows ∧ s ∈ cols ∧ (a i s = 1 ∨ a i s = -1) ∧
      ((∀ k ∈ rows, k ≠ i → a k s = 0) ∨ (b i = 0 ∧ ∀ t ∈ cols, t ≠ s → a i t = 0)) := by
  unfold leafPivot at found
  cases leaf : (cols.findSome? fun t => (soleUnit rows (fun k => a k t)).map fun k => (k,t)) with
  | some pair =>
    simp [leaf] at found
    subst pair
    obtain ⟨t,member,hit⟩ := List.exists_of_findSome?_eq_some leaf
    cases candidate : soleUnit rows (fun k => a k t) with
    | none => simp [candidate] at hit
    | some k =>
      simp only [candidate,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      obtain ⟨row,isUnit,zero⟩ := soleUnit_spec candidate
      exact ⟨row,member,isUnit,.inl zero⟩
  | none =>
    simp [leaf] at found
    obtain ⟨k,member,hit⟩ := List.exists_of_findSome?_eq_some found
    split at hit
    next targetZero =>
      cases candidate : soleUnit cols (a k) with
      | none => simp [candidate] at hit
      | some t =>
        simp only [candidate,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hit
        obtain ⟨rfl,rfl⟩ := hit
        obtain ⟨col,isUnit,zero⟩ := soleUnit_spec candidate
        exact ⟨member,col,isUnit,.inr ⟨targetZero,zero⟩⟩
    next => contradiction

private theorem dot_erase_set {cols : List (Fin c)} (distinct : cols.Nodup) (s : Fin c)
    (a x : Fin c → Int) (value : Int) :
    dot (cols.erase s) a (fun t => if t = s then value else x t) =
      dot (cols.erase s) a x := by
  unfold dot
  congr 1
  apply List.map_congr_left
  intro t mem
  have ne : t ≠ s := fun same => distinct.not_mem_erase (same ▸ mem)
  simp [ne]

private theorem residual_split {cols : List (Fin c)} {s : Fin c} (hs : s ∈ cols)
    (a x : Fin c → Int) (b : Int) :
    b - dot cols a x = b - dot (cols.erase s) a x - a s * x s := by
  rw [dot_erase cols s hs]
  omega

private theorem erasedRowDot_zero {cols : List (Fin c)} {s : Fin c}
    (distinct : cols.Nodup) {a : Fin c → Int} (x : Fin c → Int)
    (zero : ∀ t ∈ cols, t ≠ s → a t = 0) : dot (cols.erase s) a x = 0 := by
  unfold dot
  have allZero : ∀ t ∈ cols.erase s, a t * x t = 0 := by
    intro t ht
    have ne : t ≠ s := fun eq => distinct.not_mem_erase (eq ▸ ht)
    simp [zero t (List.mem_of_mem_erase ht) ne]
  rw [List.map_congr_left allZero]
  simp [List.map_const', List.sum_replicate_int]

private theorem leafColumn_remove {rows : List (Fin r)} {cols : List (Fin c)}
    {a : Fin r → Fin c → Int} {b : Fin r → Int} {i : Fin r} {s : Fin c}
    (m : Int) (rowDistinct : rows.Nodup) (colDistinct : cols.Nodup) (hs : s ∈ cols)
    (isUnit : a i s = 1 ∨ a i s = -1) (zero : ∀ k ∈ rows, k ≠ i → a k s = 0) :
    Equations m rows cols a b ↔ Equations m (rows.erase i) (cols.erase s) a b := by
  constructor
  · rintro ⟨x,sol⟩
    refine ⟨x,fun k hk => ?_⟩
    have inRows := List.mem_of_mem_erase hk
    have ne : k ≠ i := fun same => rowDistinct.not_mem_erase (same ▸ hk)
    simpa [residual_split hs,zero k inRows ne] using sol k inRows
  · rintro ⟨x,sol⟩
    let residual := b i - dot (cols.erase s) (a i) x
    let y : Fin c → Int := fun t => if t = s then a i s * residual else x t
    refine ⟨y,fun k hk => ?_⟩
    rw [residual_split hs,dot_erase_set colDistinct]
    by_cases same : k = i
    · subst k
      change m ∣ residual - a i s * y s
      rcases isUnit with positive | negative
      · simp [y,positive]
      · simp [y,negative,Int.neg_one_mul]
    · simpa [zero k hk same] using sol k ((List.mem_erase_of_ne same).mpr hk)

private def affineTarget (a : Fin r → Fin c → Int) (b : Fin r → Int) (i : Fin r) (s : Fin c) : Fin r → Int :=
  let value := a i s * b i
  fun k => b k - a k s * value

private theorem unit_involution {z : Int} (isUnit : z = 1 ∨ z = -1) (x : Int) : z * (z*x) = x := by
  rcases isUnit with rfl | rfl <;> simp

private theorem leafRow_remove {rows : List (Fin r)} {cols : List (Fin c)}
    {a : Fin r → Fin c → Int} {b : Fin r → Int} {i : Fin r} {s : Fin c}
    (m : Int) (colDistinct : cols.Nodup) (hi : i ∈ rows) (hs : s ∈ cols)
    (isUnit : a i s = 1 ∨ a i s = -1) (zero : ∀ t ∈ cols, t ≠ s → a i t = 0) :
    Equations m rows cols a b ↔ Equations m (rows.erase i) (cols.erase s) a (affineTarget a b i s) := by
  let value := a i s * b i
  constructor
  · rintro ⟨x,sol⟩
    have pivot := sol i hi
    rw [residual_split hs,erasedRowDot_zero colDistinct x zero,Int.sub_zero] at pivot
    have pivotScaled := Int.dvd_mul_of_dvd_right (b := a i s) pivot
    rw [Int.mul_sub,unit_involution isUnit] at pivotScaled
    have delta : m ∣ x s - value := by
      change m ∣ value - x s at pivotScaled
      simpa only [Int.neg_sub] using Int.dvd_neg.mpr pivotScaled
    refine ⟨x,fun k hk => ?_⟩
    have before := sol k (List.mem_of_mem_erase hk)
    rw [residual_split hs] at before
    have after := Int.dvd_add before (Int.dvd_mul_of_dvd_right (b := a k s) delta)
    change m ∣ b k - a k s * value - dot (cols.erase s) (a k) x
    rw [Int.mul_sub] at after
    rwa [show b k - dot (cols.erase s) (a k) x - a k s * x s + (a k s * x s - a k s * value) =
      b k - a k s * value - dot (cols.erase s) (a k) x by omega] at after
  · rintro ⟨x,sol⟩
    let y : Fin c → Int := fun t => if t = s then value else x t
    refine ⟨y,fun k hk => ?_⟩
    rw [residual_split hs,dot_erase_set colDistinct]
    by_cases same : k = i
    · subst k
      rw [erasedRowDot_zero colDistinct x zero,Int.sub_zero]
      change m ∣ b i - a i s * (if s = s then a i s * b i else x s)
      rw [ite_eq_left rfl,unit_involution isUnit,Int.sub_self]
      exact Int.dvd_zero _
    · have eq := sol k ((List.mem_erase_of_ne same).mpr hk)
      simp only [y,ite_true,affineTarget] at eq ⊢
      change m ∣ b k - dot (cols.erase s) (a k) x - a k s * (a i s * b i)
      rwa [show b k - a k s * (a i s * b i) - dot (cols.erase s) (a k) x =
        b k - dot (cols.erase s) (a k) x - a k s * (a i s * b i) by omega] at eq

private theorem zeroLeafRow_remove {rows : List (Fin r)} {cols : List (Fin c)}
    {a : Fin r → Fin c → Int} {b : Fin r → Int} {i : Fin r} {s : Fin c}
    (m : Int) (colDistinct : cols.Nodup) (hi : i ∈ rows) (hs : s ∈ cols)
    (isUnit : a i s = 1 ∨ a i s = -1) (targetZero : b i = 0)
    (zero : ∀ t ∈ cols, t ≠ s → a i t = 0) :
    Equations m rows cols a b ↔ Equations m (rows.erase i) (cols.erase s) a b := by
  simpa only [affineTarget,targetZero,Int.mul_zero,Int.sub_zero] using
    leafRow_remove (b := b) m colDistinct hi hs isUnit zero

private def peel (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) : List (Fin r) × List (Fin c) :=
  match _h : leafPivot rows cols a b with
  | none => (rows,cols)
  | some (i,s) => peel (rows.erase i) (cols.erase s) a b
termination_by rows.length
decreasing_by
  have hi := (leafPivot_spec _h).1
  have positive := List.length_pos_of_mem hi
  rw [List.length_erase_of_mem hi]
  omega

private theorem peel_preserves_zero_pattern (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b d : Fin r → Int) (zero : ∀ i, b i = 0 ↔ d i = 0) :
    peel rows cols a b = peel rows cols a d := by
  fun_induction peel rows cols a b
  · rename_i rows cols stopped
    conv => rhs; rw [peel,← leafPivot_preserves_zero_pattern rows cols a b d zero,stopped]
  · rename_i rows cols i s found ih
    conv => rhs; rw [peel,← leafPivot_preserves_zero_pattern rows cols a b d zero,found]
    exact ih

private theorem peel_valid (m : Int) (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (rowDistinct : rows.Nodup) (colDistinct : cols.Nodup) :
    let remaining := peel rows cols a b
    Equations m rows cols a b ↔ Equations m remaining.1 remaining.2 a b := by
  fun_induction peel rows cols a b
  · rfl
  · rename_i rows cols i s found ih
    obtain ⟨hi,hs,sign,column | ⟨targetZero,row⟩⟩ := leafPivot_spec found
    · exact (leafColumn_remove m rowDistinct colDistinct hs sign column).trans
        (ih (rowDistinct.erase i) (colDistinct.erase s))
    · exact (zeroLeafRow_remove m colDistinct hi hs sign targetZero row).trans
        (ih (rowDistinct.erase i) (colDistinct.erase s))

private theorem peel_nodup (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) (rowDistinct : rows.Nodup) (colDistinct : cols.Nodup) :
    (peel rows cols a b).1.Nodup ∧ (peel rows cols a b).2.Nodup := by
  fun_induction peel rows cols a b
  · exact ⟨rowDistinct,colDistinct⟩
  · rename_i i s _ ih
    exact ih (rowDistinct.erase i) (colDistinct.erase s)

private theorem peel_sizes_le (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (peel rows cols a b).1.length ≤ rows.length ∧ (peel rows cols a b).2.length ≤ cols.length := by
  fun_induction peel rows cols a b
  · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · rename_i rows cols i s found ih
    exact ⟨Nat.le_trans ih.1 (List.erase_sublist (a := i) (l := rows)).length_le,
      Nat.le_trans ih.2 (List.erase_sublist (a := s) (l := cols)).length_le⟩

private theorem peel_size_lt_of_pivot (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) (i : Fin r) (s : Fin c)
    (found : leafPivot rows cols a b = some (i,s)) :
    (peel rows cols a b).1.length + (peel rows cols a b).2.length < rows.length + cols.length := by
  obtain ⟨hi,hs,_,_⟩ := leafPivot_spec found
  have smaller := peel_sizes_le (rows.erase i) (cols.erase s) a b
  rw [peel,found]
  change (peel (rows.erase i) (cols.erase s) a b).1.length +
    (peel (rows.erase i) (cols.erase s) a b).2.length < rows.length + cols.length
  rw [List.length_erase_of_mem hi,List.length_erase_of_mem hs] at smaller
  have := List.length_pos_of_mem hi
  omega

private theorem peel_no_pivot (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let remaining := peel rows cols a b
    leafPivot remaining.1 remaining.2 a b = none := by
  fun_induction peel rows cols a b
  · assumption
  · assumption

private def peelAffine (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) : (List (Fin r) × List (Fin c)) × (Fin r → Int) :=
  match _h : leafPivot rows cols a (fun _ => 0) with
  | none => ((rows,cols),b)
  | some (i,s) => peelAffine (rows.erase i) (cols.erase s) a (tabulate (affineTarget a b i s))
termination_by rows.length
decreasing_by
  have hi := (leafPivot_spec _h).1
  have positive := List.length_pos_of_mem hi
  rw [List.length_erase_of_mem hi]
  omega

private theorem peelAffine_indices (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (peelAffine rows cols a b).1 = peel rows cols a (fun _ => 0) := by
  fun_induction peelAffine rows cols a b
  · rename_i rows cols stopped
    rw [peel,stopped]
  · rename_i rows cols i s found ih
    rw [peel,found]
    exact ih

private theorem leafAffine_remove {rows : List (Fin r)} {cols : List (Fin c)}
    {a : Fin r → Fin c → Int} {i : Fin r} {s : Fin c}
    (m : Int) (b : Fin r → Int) (rowDistinct : rows.Nodup) (colDistinct : cols.Nodup)
    (found : leafPivot rows cols a (fun _ => 0) = some (i,s)) :
    Equations m rows cols a b ↔ Equations m (rows.erase i) (cols.erase s) a (tabulate (affineTarget a b i s)) := by
  obtain ⟨hi,hs,sign,column | ⟨_,row⟩⟩ := leafPivot_spec found
  · have unchanged (k : Fin r) (hk : k ∈ rows.erase i) : tabulate (affineTarget a b i s) k = b k := by
      have ne : k ≠ i := fun same => rowDistinct.not_mem_erase (same ▸ hk)
      simp only [tabulate_eq,affineTarget,column k (List.mem_of_mem_erase hk) ne,Int.zero_mul,Int.sub_zero]
    refine (leafColumn_remove m rowDistinct colDistinct hs sign column).trans ?_
    constructor <;> rintro ⟨x,sol⟩ <;> refine ⟨x,fun k hk => ?_⟩
    · rw [unchanged k hk]
      exact sol k hk
    · simpa only [unchanged k hk] using sol k hk
  · rw [show tabulate (affineTarget a b i s) = affineTarget a b i s from funext (tabulate_eq _)]
    exact leafRow_remove m colDistinct hi hs sign row

private theorem peelAffine_valid (m : Int) (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (rowDistinct : rows.Nodup) (colDistinct : cols.Nodup) :
    let core := peelAffine rows cols a b
    Equations m rows cols a b ↔ Equations m core.1.1 core.1.2 a core.2 := by
  fun_induction peelAffine rows cols a b
  · rfl
  · rename_i rows cols b i s found ih
    exact (leafAffine_remove m b rowDistinct colDistinct found).trans
      (ih (rowDistinct.erase i) (colDistinct.erase s))

private theorem peelAffine_scale (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) (factor : Int) :
    peelAffine rows cols a (fun i => factor * b i) =
      ((peelAffine rows cols a b).1,fun i => factor * (peelAffine rows cols a b).2 i) := by
  fun_induction peelAffine rows cols a b
  · rename_i rows cols stopped
    rw [peelAffine,stopped]
  · rename_i rows cols b i s found ih
    conv => lhs; rw [peelAffine,found]
    have scale : tabulate (affineTarget a (fun i => factor * b i) i s) =
        fun k => factor * tabulate (affineTarget a b i s) k := by
      funext k
      simp only [tabulate_eq,affineTarget,Int.mul_sub]
      have commute : a k s * (a i s * (factor * b i)) = factor * (a k s * (a i s * b i)) := by ac_rfl
      rw [commute]
    change peelAffine (rows.erase i) (cols.erase s) a (tabulate (affineTarget a (fun i => factor * b i) i s)) = _
    rw [scale]
    exact ih

private def selected (xs : List α) : Fin xs.length → α :=
  let values := xs.toArray
  fun i => values[i.val]'(by simp [values])

private theorem selected_eq (xs : List α) (i : Fin xs.length) :
    selected xs i = xs[i.val] := by simp [selected]

private def restrictMatrix (a : Fin r → Fin c → Int) (rows : List (Fin r)) (cols : List (Fin c)) :
    Fin rows.length → Fin cols.length → Int :=
  let row := selected rows
  let col := selected cols
  fun i s => a (row i) (col s)

private theorem dot_selected (cols : List (Fin c)) (a x : Fin c → Int) :
    dot (List.finRange cols.length) (a ∘ selected cols) (x ∘ selected cols) = dot cols a x := by
  unfold dot
  change ((List.ofFn id).map fun s : Fin cols.length =>
    a (selected cols s) * x (selected cols s)).sum = _
  rw [List.map_ofFn]
  change (List.ofFn ((fun s => a s * x s) ∘ selected cols)).sum = _
  rw [← List.map_ofFn]
  have indices : List.ofFn (selected cols) = cols := by
    change (List.ofFn fun s : Fin cols.length => selected cols s) = cols
    simp only [selected_eq,List.ofFn_getElem]
  rw [indices]

private theorem reindex (j : Nat) (rows : List (Fin r)) (cols : List (Fin c))
    (a : Fin r → Fin c → Int) (b : Fin r → Int) (nodup : cols.Nodup) :
    Equations ((2 : Int)^j) rows cols a b ↔
      Soluble j (List.finRange rows.length) (restrictMatrix a rows cols) (b ∘ selected rows) := by
  constructor
  · rintro ⟨x,sol⟩
    refine ⟨x ∘ selected cols,fun i _ => ?_⟩
    change (2 : Int)^j ∣ b (selected rows i) -
      dot (List.finRange cols.length) (a (selected rows i) ∘ selected cols) (x ∘ selected cols)
    rw [dot_selected,selected_eq]
    exact sol _ (List.getElem_mem i.isLt)
  · rintro ⟨w,sol⟩
    let x (s : Fin c) : Int :=
      if member : s ∈ cols then w ⟨cols.idxOf s,List.idxOf_lt_length_of_mem member⟩ else 0
    have reads : x ∘ selected cols = w := by
      funext s
      simp [x,selected_eq,List.getElem_mem,nodup.idxOf_getElem]
    refine ⟨x,fun i member => ?_⟩
    obtain ⟨k,inside,rfl⟩ := List.mem_iff_getElem.mp member
    have eq := sol ⟨k,inside⟩ (List.mem_finRange _)
    change (2 : Int)^j ∣ b (selected rows ⟨k,inside⟩) -
      dot (List.finRange cols.length) (a (selected rows ⟨k,inside⟩) ∘ selected cols) w at eq
    rwa [← reads,dot_selected,selected_eq] at eq

/-- Original row and column indices that remain after leaf pruning. -/
def prunedIndices (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    List (Fin r) × List (Fin c) :=
  peel (List.finRange r) (List.finRange c) a b

private theorem pruned_equations_iff (j : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let core := prunedIndices a b
    Soluble j (List.finRange r) a b ↔ Equations ((2 : Int)^j) core.1 core.2 a b :=
  peel_valid ((2 : Int)^j) (List.finRange r) (List.finRange c) a b
    (List.nodup_finRange _) (List.nodup_finRange _)

/-- In a unit-bounded matrix, every surviving source on an edge has
another incident edge. A surviving zero-target row on an edge has
another incident edge as well. -/
theorem prunedIndices_edges (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) :
    let core := prunedIndices a b
    ∀ i ∈ core.1, ∀ s ∈ core.2, a i s ≠ 0 →
      (∃ k ∈ core.1, k ≠ i ∧ a k s ≠ 0) ∧
      (b i = 0 → ∃ t ∈ core.2, t ≠ s ∧ a i t ≠ 0) := by
  let core := prunedIndices a b
  have nodup : core.1.Nodup ∧ core.2.Nodup := peel_nodup (List.finRange r) (List.finRange c) a b
    (List.nodup_finRange _) (List.nodup_finRange _)
  have fixed : leafPivot core.1 core.2 a b = none :=
    peel_no_pivot (List.finRange r) (List.finRange c) a b
  rw [leafPivot,Option.or_eq_none_iff] at fixed
  dsimp only
  intro i hi s hs nonzero
  have sign : a i s = 1 ∨ a i s = -1 := by have bound := unitMatrix i s; omega
  constructor
  · apply Classical.byContradiction
    intro missing
    have zero k (hk : k ∈ core.1) (distinct : k ≠ i) : a k s = 0 :=
      Classical.byContradiction fun nonzero => missing ⟨k,hk,distinct,nonzero⟩
    have noCandidate := List.findSome?_eq_none_iff.mp fixed.1 s hs
    rw [soleUnit_complete core.1 (fun k => a k s) i nodup.1 hi sign zero] at noCandidate
    contradiction
  · intro targetZero
    apply Classical.byContradiction
    intro missing
    have zero t (ht : t ∈ core.2) (distinct : t ≠ s) : a i t = 0 :=
      Classical.byContradiction fun nonzero => missing ⟨t,ht,distinct,nonzero⟩
    have noCandidate := List.findSome?_eq_none_iff.mp fixed.2 i hi
    simp [targetZero,soleUnit_complete core.2 (a i) s nodup.2 hs sign zero] at noCandidate

/-- A finite threshold leaves a nonzero target after pruning. -/
theorem exists_pruned_nonzero_target (a : Fin r → Fin c → Int) (b : Fin r → Int) (e : Nat)
    (finite : threshold r c a b = some e) : ∃ i ∈ (prunedIndices a b).1, b i ≠ 0 := by
  apply Classical.byContradiction
  intro missing
  let core := prunedIndices a b
  have equations : Equations ((2 : Int)^(e+1)) core.1 core.2 a b := by
    refine ⟨fun _ => 0,fun i hi => ?_⟩
    have zero : b i = 0 := Classical.byContradiction fun nonzero => missing ⟨i,hi,nonzero⟩
    simp [zero,dot,List.map_const',List.sum_replicate_int]
  exact ((threshold_eq_some_iff e r c a b).mp finite).2 ((pruned_equations_iff (e+1) a b).mpr equations)

/-- When a source meets at most one nonzero target, each surviving
nonzero target of a mod-two soluble unit system shares a source
with a zero-target row receiving at least two surviving sources. -/
theorem prunedIndices_zero_target_overlap (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (soluble : Soluble 1 (List.finRange r) a b) :
    let core := prunedIndices a b
    ∀ i ∈ core.1, b i ≠ 0 →
      ∃ s ∈ core.2, ∃ k ∈ core.1, ∃ t ∈ core.2,
        b k = 0 ∧ s ≠ t ∧ a i s ≠ 0 ∧ a k s ≠ 0 ∧ a k t ≠ 0 := by
  let core := prunedIndices a b
  dsimp only
  intro i hi bi
  obtain ⟨x,equations⟩ := (pruned_equations_iff 1 a b).mp soluble
  have hasSource : ∃ s ∈ core.2, a i s ≠ 0 := by
    apply Classical.byContradiction
    intro missing
    have zero (s : Fin c) (hs : s ∈ core.2) : a i s * x s = 0 := by
      have entry : a i s = 0 := Classical.byContradiction fun h => missing ⟨s,hs,h⟩
      simp [entry]
    have dotZero : dot core.2 (a i) x = 0 := by
      unfold dot
      rw [List.map_congr_left zero]
      simp [List.map_const',List.sum_replicate_int]
    have even : (2 : Int) ∣ b i - dot core.2 (a i) x := equations i hi
    rw [dotZero,Int.sub_zero] at even
    have bound := unitTarget i
    omega
  obtain ⟨s,hs,ais⟩ := hasSource
  obtain ⟨⟨k,hk,distinct,aks⟩,_⟩ := prunedIndices_edges a b unitMatrix i hi s hs ais
  have bk : b k = 0 :=
    Classical.byContradiction fun nonzero => distinct ((unique i k s bi nonzero ais aks).symm)
  obtain ⟨t,ht,ne,akt⟩ := (prunedIndices_edges a b unitMatrix k hk s hs aks).2 bk
  exact ⟨s,hs,k,hk,t,ht,bk,Ne.symm ne,ais,aks,akt⟩

/-- Peel unit leaf pivots and solve the remaining active support components. -/
def prunedThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let core := prunedIndices a b
  componentThreshold (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

/-- The sparse preprocessing preserves the last soluble power of two. -/
theorem prunedThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    prunedThreshold a b = threshold r c a b := by
  apply eq_of_allows_iff
  intro j
  let core := prunedIndices a b
  have nodup : core.2.Nodup := (peel_nodup (List.finRange r) (List.finRange c) a b
    (List.nodup_finRange _) (List.nodup_finRange _)).2
  rw [prunedThreshold,componentThreshold_eq_threshold,← threshold_valid,← threshold_valid]
  exact ((pruned_equations_iff j a b).trans (reindex j core.1 core.2 a b nodup)).symm

/-- Largest number of surviving columns in a component with nonzero target. -/
def prunedActiveSupportColumnCount (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let core := prunedIndices a b
  activeSupportColumnCount (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

private theorem pruned_threshold_reduced (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    let core := prunedIndices a b
    threshold core.1.length core.2.length (restrictMatrix a core.1 core.2) (b ∘ selected core.1) =
      threshold r c a b := by
  let core := prunedIndices a b
  exact (componentThreshold_eq_threshold (restrictMatrix a core.1 core.2) (b ∘ selected core.1)).symm.trans
    (prunedThreshold_eq_threshold a b)

/-- Integer congruence data whose dimensions can change during reduction. -/
structure CongruenceSystem where
  rowCount : Nat
  columnCount : Nat
  matrix : Fin rowCount → Fin columnCount → Int
  target : Fin rowCount → Int

namespace CongruenceSystem

def ofMatrix (a : Fin r → Fin c → Int) (b : Fin r → Int) : CongruenceSystem :=
  let packed := packSystem fun i => (a i,b i)
  ⟨r,c,packed.1,packed.2⟩

def size (system : CongruenceSystem) : Nat := system.rowCount + system.columnCount

def threshold (system : CongruenceSystem) : Option Nat :=
  TwoPowerCongruence.threshold system.rowCount system.columnCount system.matrix system.target

theorem threshold_ofMatrix (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    (ofMatrix a b).threshold = TwoPowerCongruence.threshold r c a b := by
  rw [threshold,ofMatrix,packSystem_eq]

private def columnUnit (a : Fin r → Fin c → Int) (s : Fin c) : Int :=
  match (List.finRange r).find? (fun i => a i s != 0) with
  | none => 1
  | some i => if a i s < 0 then -1 else 1

private theorem columnUnit_involution (a : Fin r → Fin c → Int) (s : Fin c) (x : Int) :
    columnUnit a s * (columnUnit a s * x) = x := by
  apply unit_involution
  unfold columnUnit
  split
  · exact Or.inl rfl
  · split <;> simp

private def columnSignature (a : Fin r → Fin c → Int) (s : Fin c) : Array Int :=
  let sign := columnUnit a s
  Array.ofFn (fun i => sign * a i s)

private theorem columnSignature_entry (a : Fin r → Fin c → Int) (i : Fin r) (s : Fin c) :
    ((columnSignature a s)[i.val]?).getD 0 = columnUnit a s * a i s := by
  simp [columnSignature]

private def distinctColumns (a : Fin r → Fin c → Int) : List (Array Int) :=
  (List.ofFn (columnSignature a)).eraseDups

/-- Orient each nonzero column to have positive first entry and keep one copy
of each resulting column, in order of its first appearance. -/
def deduplicateColumns (system : CongruenceSystem) : CongruenceSystem :=
  let columns := distinctColumns system.matrix
  let read := selected columns
  ⟨system.rowCount,columns.length,fun i s => ((read s)[i.val]?).getD 0,system.target⟩

private theorem soluble_of_columnMap (j : Nat) (a : Fin r → Fin c → Int)
    (a' : Fin r → Fin d → Int) (b : Fin r → Int) (group : Fin c → Fin d)
    (scale : Fin c → Int) (matching : ∀ i s, scale s * a' i (group s) = a i s)
    (h : Soluble j (List.finRange r) a b) :
    Soluble j (List.finRange r) a' b := by
  obtain ⟨x,sol⟩ := h
  let y (t : Fin d) := dot (List.finRange c) x (fun s => if group s = t then scale s else 0)
  refine ⟨y,fun i hi => ?_⟩
  have equal : dot (List.finRange d) (a' i) y = dot (List.finRange c) (a i) x := calc
    _ = dot (List.finRange d) y (a' i) := dot_comm _ _ _
    _ = dot (List.finRange c) x (fun s => scale s * a' i (group s)) :=
      dot_grouped_columns group x scale (a' i)
    _ = _ := by
      rw [dot_comm _ (a i) x]
      simp only [matching]
  rw [equal]
  exact sol i hi

/-- Removing columns equal up to sign preserves congruence solvability at every exponent. -/
theorem deduplicateColumns_soluble_iff (system : CongruenceSystem) (j : Nat) :
    Soluble j (List.finRange system.deduplicateColumns.rowCount)
      system.deduplicateColumns.matrix system.deduplicateColumns.target ↔
    Soluble j (List.finRange system.rowCount) system.matrix system.target := by
  let a := system.matrix
  let columns := distinctColumns a
  let new (i : Fin system.rowCount) (s : Fin columns.length) := ((selected columns s)[i.val]?).getD 0
  change Soluble j (List.finRange system.rowCount) new system.target ↔
    Soluble j (List.finRange system.rowCount) a system.target
  constructor
  · intro h
    have original (s : Fin columns.length) : ∃ t, columnSignature a t = selected columns s := by
      apply List.mem_ofFn.mp
      apply List.mem_eraseDups.mp
      rw [selected_eq]
      exact List.getElem_mem s.isLt
    let pick (s : Fin columns.length) := Classical.choose (original s)
    apply soluble_of_columnMap j new a system.target pick (fun s => columnUnit a (pick s)) _ h
    intro i s
    have matched := Classical.choose_spec (original s)
    change columnUnit a (pick s) * a i (pick s) = ((selected columns s)[i.val]?).getD 0
    rw [← matched,columnSignature_entry]
  · intro h
    have retained (s : Fin system.columnCount) : columnSignature a s ∈ columns :=
      List.mem_eraseDups.mpr (List.mem_ofFn.mpr ⟨s,rfl⟩)
    let find (s : Fin system.columnCount) : Fin columns.length :=
      ⟨columns.idxOf (columnSignature a s),List.idxOf_lt_length_of_mem (retained s)⟩
    apply soluble_of_columnMap j a new system.target find (columnUnit a) _ h
    intro i s
    have key : selected columns (find s) = columnSignature a s := by
      rw [selected_eq]
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (retained s))
    simp only [new,key,columnSignature_entry,columnUnit_involution]

theorem deduplicateColumns_threshold (system : CongruenceSystem) :
    system.deduplicateColumns.threshold = system.threshold := by
  apply eq_of_allows_iff
  intro j
  simp only [CongruenceSystem.threshold,← threshold_valid]
  exact system.deduplicateColumns_soluble_iff j

/-- Multiply only the right-hand side of the system. -/
def scaleTarget (system : CongruenceSystem) (factor : Int) : CongruenceSystem :=
  { system with target := fun i => factor * system.target i }

def prune (system : CongruenceSystem) : CongruenceSystem :=
  let core := prunedIndices system.matrix system.target
  ⟨core.1.length,core.2.length,restrictMatrix system.matrix core.1 core.2,system.target ∘ selected core.1⟩

theorem deduplicateColumns_scaleTarget (system : CongruenceSystem) (factor : Int) :
    (system.scaleTarget factor).deduplicateColumns = system.deduplicateColumns.scaleTarget factor := rfl

theorem prune_scaleTarget (system : CongruenceSystem) {factor : Int} (nonzero : factor ≠ 0) :
    (system.scaleTarget factor).prune = system.prune.scaleTarget factor := by
  cases system with
  | mk r c a b =>
    have zero (i : Fin r) : factor * b i = 0 ↔ b i = 0 := by
      simp [Int.mul_eq_zero,nonzero]
    simp only [prune,scaleTarget,prunedIndices]
    rw [peel_preserves_zero_pattern _ _ _ _ _ zero]
    rfl

theorem prune_threshold (system : CongruenceSystem) : system.prune.threshold = system.threshold :=
  pruned_threshold_reduced system.matrix system.target

theorem prune_size_le (system : CongruenceSystem) : system.prune.size ≤ system.size := by
  have bounds := peel_sizes_le (List.finRange system.rowCount) (List.finRange system.columnCount)
    system.matrix system.target
  simpa only [prune,size,prunedIndices,List.length_finRange] using Nat.add_le_add bounds.1 bounds.2

/-- Whether a unit leaf column or a zero-target unit leaf row can be removed. -/
def hasUnitLeaf (system : CongruenceSystem) : Bool :=
  (leafPivot (List.finRange system.rowCount) (List.finRange system.columnCount) system.matrix system.target).isSome

theorem prune_size_lt_of_hasUnitLeaf (system : CongruenceSystem) (found : system.hasUnitLeaf = true) :
    system.prune.size < system.size := by
  unfold hasUnitLeaf at found
  cases pivot : leafPivot (List.finRange system.rowCount) (List.finRange system.columnCount)
      system.matrix system.target with
  | none => simp [pivot] at found
  | some p =>
    rcases p with ⟨i,s⟩
    simpa only [prune,size,prunedIndices,List.length_finRange] using
      peel_size_lt_of_pivot _ _ system.matrix system.target i s pivot

private def packAffineSystem (a : Fin r → Fin c → Int)
    (core : (List (Fin r) × List (Fin c)) × (Fin r → Int)) : CongruenceSystem :=
  ⟨core.1.1.length,core.1.2.length,restrictMatrix a core.1.1 core.1.2,core.2 ∘ selected core.1.1⟩

/-- Remove unit leaves, substituting a row's forced value even when its target is nonzero. -/
def pruneAffine (system : CongruenceSystem) : CongruenceSystem :=
  packAffineSystem system.matrix (peelAffine (List.finRange system.rowCount) (List.finRange system.columnCount)
    system.matrix system.target)

/-- Affine leaf substitution preserves solvability at every power of two. -/
theorem pruneAffine_threshold (system : CongruenceSystem) : system.pruneAffine.threshold = system.threshold := by
  apply eq_of_allows_iff
  intro j
  let rs := List.finRange system.rowCount
  let cs := List.finRange system.columnCount
  let core := peelAffine rs cs system.matrix system.target
  have nd : core.1.2.Nodup := by
    change (peelAffine rs cs system.matrix system.target).1.2.Nodup
    rw [peelAffine_indices]
    exact (peel_nodup rs cs system.matrix (fun _ => 0) (List.nodup_finRange _) (List.nodup_finRange _)).2
  change Allows (TwoPowerCongruence.threshold core.1.1.length core.1.2.length
      (restrictMatrix system.matrix core.1.1 core.1.2) (core.2 ∘ selected core.1.1)) j ↔
    Allows (TwoPowerCongruence.threshold system.rowCount system.columnCount system.matrix system.target) j
  rw [← threshold_valid,← threshold_valid]
  exact ((peelAffine_valid ((2 : Int)^j) rs cs system.matrix system.target
    (List.nodup_finRange _) (List.nodup_finRange _)).trans
      (reindex j core.1.1 core.1.2 system.matrix core.2 nd)).symm

theorem pruneAffine_size_le (system : CongruenceSystem) : system.pruneAffine.size ≤ system.size := by
  let rs := List.finRange system.rowCount
  let cs := List.finRange system.columnCount
  change (peelAffine rs cs system.matrix system.target).1.1.length +
    (peelAffine rs cs system.matrix system.target).1.2.length ≤ system.rowCount + system.columnCount
  rw [peelAffine_indices]
  have bounds := peel_sizes_le rs cs system.matrix (fun _ => 0)
  simpa only [rs,cs,List.length_finRange] using Nat.add_le_add bounds.1 bounds.2

/-- Test for a unit leaf without restricting the target on a row leaf. -/
def hasAffineUnitLeaf (system : CongruenceSystem) : Bool :=
  (leafPivot (List.finRange system.rowCount) (List.finRange system.columnCount) system.matrix (fun _ => 0)).isSome

theorem pruneAffine_size_lt_of_hasAffineUnitLeaf (system : CongruenceSystem)
    (found : system.hasAffineUnitLeaf = true) : system.pruneAffine.size < system.size := by
  let rs := List.finRange system.rowCount
  let cs := List.finRange system.columnCount
  change (peelAffine rs cs system.matrix system.target).1.1.length +
    (peelAffine rs cs system.matrix system.target).1.2.length < system.rowCount + system.columnCount
  rw [peelAffine_indices]
  change (leafPivot rs cs system.matrix (fun _ => 0)).isSome = true at found
  cases hit : leafPivot rs cs system.matrix (fun _ => 0) with
  | none => simp [hit] at found
  | some pair =>
    obtain ⟨i,s⟩ := pair
    simpa only [rs,cs,List.length_finRange] using peel_size_lt_of_pivot rs cs system.matrix (fun _ => 0) i s hit

theorem pruneAffine_scaleTarget (system : CongruenceSystem) (factor : Int) :
    (system.scaleTarget factor).pruneAffine = system.pruneAffine.scaleTarget factor := by
  cases system with
  | mk r c a b =>
    simp only [pruneAffine,scaleTarget,peelAffine_scale]
    rfl

end CongruenceSystem

/-- Peel unit leaves and use the transpose relations to combine rows. -/
def prunedSignedRowThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let packed := packSystem fun i => (a i,b i)
  let core := prunedIndices packed.1 packed.2
  signedRowThreshold (restrictMatrix packed.1 core.1 core.2) (packed.2 ∘ selected core.1)

theorem prunedSignedRowThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) : prunedSignedRowThreshold a b = threshold r c a b := by
  rw [prunedSignedRowThreshold,packSystem_eq]
  let core := prunedIndices a b
  exact (signedRowThreshold_eq_threshold (restrictMatrix a core.1 core.2) (b ∘ selected core.1)
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s))).trans (pruned_threshold_reduced a b)

/-- Peel unit leaves and apply both signed reductions. -/
def prunedCombinedSignedThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let packed := packSystem fun i => (a i,b i)
  let core := prunedIndices packed.1 packed.2
  combinedSignedThreshold (restrictMatrix packed.1 core.1 core.2) (packed.2 ∘ selected core.1)

theorem prunedCombinedSignedThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    prunedCombinedSignedThreshold a b = threshold r c a b := by
  rw [prunedCombinedSignedThreshold,packSystem_eq]
  let core := prunedIndices a b
  exact (combinedSignedThreshold_eq_threshold (restrictMatrix a core.1 core.2)
    (b ∘ selected core.1)).trans (pruned_threshold_reduced a b)

/-- Incidence check on the pruned system after combining rows and columns. -/
def prunedCombinedSignedIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let packed := packSystem fun i => (a i,b i)
  let core := prunedIndices packed.1 packed.2
  combinedSignedIncidenceProfile (restrictMatrix packed.1 core.1 core.2) (packed.2 ∘ selected core.1) baseExponent

theorem threshold_combinedSigned_incidence_weight_bound_after_pruning
    (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (base : Nat) (checked : (prunedCombinedSignedIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (prunedCombinedSignedIncidenceProfile a b (base+1)).maxTargetWeight := by
  let core := prunedIndices a b
  unfold prunedCombinedSignedIncidenceProfile at checked ⊢
  rw [packSystem_eq] at checked ⊢
  exact threshold_combinedSigned_incidence_weight_bound
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1)
    base checked e ((pruned_threshold_reduced a b).trans finite) started

/-- Incidence check on the pruned system with signed rows combined. -/
def prunedSignedRowIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let packed := packSystem fun i => (a i,b i)
  let core := prunedIndices packed.1 packed.2
  signedRowIncidenceProfile (restrictMatrix packed.1 core.1 core.2) (packed.2 ∘ selected core.1) baseExponent

theorem threshold_signedRow_incidence_weight_bound_after_pruning
    (a : Fin r → Fin c → Int) (b : Fin r → Int) (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1)
    (base : Nat) (checked : (prunedSignedRowIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (prunedSignedRowIncidenceProfile a b (base+1)).maxTargetWeight := by
  let core := prunedIndices a b
  unfold prunedSignedRowIncidenceProfile at checked ⊢
  rw [packSystem_eq] at checked ⊢
  exact threshold_signedRow_incidence_weight_bound
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1)
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s))
    base checked e ((pruned_threshold_reduced a b).trans finite) started

/-- Largest number of surviving nonzero entries in an active column. -/
def prunedActiveMaxColumnSupport (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let core := prunedIndices a b
  activeSupportMaxColumnSupport (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

/-- Largest number of surviving nonzero targets in one support component. -/
def prunedActiveSupportTargetCount (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let core := prunedIndices a b
  activeSupportTargetCount (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

theorem threshold_incidence_order_bound_after_pruning (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (incidence : prunedActiveMaxColumnSupport a b ≤ 2)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    2^e ≤ prunedActiveSupportTargetCount a b := by
  let core := prunedIndices a b
  exact threshold_incidence_order_bound_of_active_blocks
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1)
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s)) (fun i => unitTarget (selected core.1 i))
    incidence e ((pruned_threshold_reduced a b).trans finite) positive

/-- Number of variables after both unit-leaf pruning and collapsing
the surviving signed pair relations. -/
def prunedSignedPairColumnCount (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let core := prunedIndices a b
  signedPairColumnCount (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

/-- Peel unit leaves, collapse signed pair relations, and solve the
remaining support components. -/
def prunedSignedPairCollapseThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  let packed := packSystem fun i => (a i,b i)
  let core := prunedIndices packed.1 packed.2
  signedPairCollapseThreshold (restrictMatrix packed.1 core.1 core.2) (packed.2 ∘ selected core.1)

theorem prunedSignedPairCollapseThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) :
    prunedSignedPairCollapseThreshold a b = threshold r c a b := by
  rw [prunedSignedPairCollapseThreshold,packSystem_eq]
  let core := prunedIndices a b
  have exactCollapse := signedPairCollapseThreshold_eq_threshold
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1)
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s))
  exact exactCollapse.trans (pruned_threshold_reduced a b)

/-- Incidence check and target count after pruning and identifying
signed pairs. -/
def prunedSignedPairIncidenceProfile (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (baseExponent : Nat) : IncidenceProfile :=
  let packed := packSystem fun i => (a i,b i)
  let core := prunedIndices packed.1 packed.2
  signedPairIncidenceProfile (restrictMatrix packed.1 core.1 core.2) (packed.2 ∘ selected core.1) baseExponent

theorem threshold_signedPair_incidence_order_bound_after_pruning
    (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (base : Nat) (checked : (prunedSignedPairIncidenceProfile a b (base+1)).checked = true)
    (e : Nat) (finite : threshold r c a b = some e) (started : base+1 ≤ e) :
    2^e ≤ (prunedSignedPairIncidenceProfile a b (base+1)).maxTargets := by
  let core := prunedIndices a b
  unfold prunedSignedPairIncidenceProfile at checked ⊢
  rw [packSystem_eq] at checked ⊢
  exact threshold_signedPair_incidence_order_bound
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1)
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s)) (fun i => unitTarget (selected core.1 i))
    base checked e ((pruned_threshold_reduced a b).trans finite) started

/-- Largest number of reduced variables in an active block after
unit-leaf pruning and signed pair collapse. -/
def prunedSignedPairActiveColumnCount (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let core := prunedIndices a b
  let target := b ∘ selected core.1
  activeSupportColumnCount (signedPairCollapseMatrix (restrictMatrix a core.1 core.2) target) target

/-- Largest number of surviving sources identified into one signed pair class. -/
def prunedSignedPairMaxClassSize (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let core := prunedIndices a b
  signedPairMaxClassSize (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

private theorem pruned_target_unique (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k) :
    let core := prunedIndices a b
    let restricted := restrictMatrix a core.1 core.2
    let target := b ∘ selected core.1
    ∀ i k s, target i ≠ 0 → target k ≠ 0 → restricted i s ≠ 0 → restricted k s ≠ 0 → i = k := by
  let core := prunedIndices a b
  dsimp only
  intro i k s bi bk ai ak
  have same := unique (selected core.1 i) (selected core.1 k) (selected core.2 s) bi bk ai ak
  have nd : core.1.Nodup := (peel_nodup (List.finRange r) (List.finRange c) a b
    (List.nodup_finRange _) (List.nodup_finRange _)).1
  have indices := congrArg core.1.idxOf same
  simp only [selected_eq,nd.idxOf_getElem] at indices
  exact Fin.ext indices

/-- For a unit system whose sources each meet at most one nonzero target,
one variable per active reduced block bounds the finite positive order
by the largest surviving signed pair class. -/
theorem threshold_order_bound_after_signedPair_collapse (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (width : prunedSignedPairActiveColumnCount a b ≤ 1)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    2^e ≤ prunedSignedPairMaxClassSize a b := by
  let core := prunedIndices a b
  let restricted := restrictMatrix a core.1 core.2
  let target := b ∘ selected core.1
  obtain ⟨j,bound⟩ := exists_large_signedPair_class_of_finite restricted target width
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s))
    (fun i => unitTarget (selected core.1 i)) (pruned_target_unique a b unique) e
    ((pruned_threshold_reduced a b).trans finite) positive
  exact Nat.le_trans bound (signedPairClassSize_le_max restricted target j)

/-- The two-column order bound on the signed pair classes of the pruned system. -/
def prunedSignedPairTwoColumnOrderBound (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  let core := prunedIndices a b
  signedPairTwoColumnOrderBound (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

theorem threshold_order_bound_for_two_columns_after_signedPair_collapse
    (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (width : prunedSignedPairActiveColumnCount a b ≤ 2)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (unique : ∀ i k s, b i ≠ 0 → b k ≠ 0 → a i s ≠ 0 → a k s ≠ 0 → i = k)
    (e : Nat) (finite : threshold r c a b = some e) (positive : 0 < e) :
    2^e ≤ prunedSignedPairTwoColumnOrderBound a b := by
  let core := prunedIndices a b
  exact signedPair_two_column_order_bound (restrictMatrix a core.1 core.2) (b ∘ selected core.1) width
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s))
    (fun i => unitTarget (selected core.1 i)) (pruned_target_unique a b unique) e
    ((pruned_threshold_reduced a b).trans finite) positive

private theorem pruned_soluble_of_soluble (j : Nat) (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (soluble : Soluble j (List.finRange r) a b) :
    let core := prunedIndices a b
    Soluble j (List.finRange core.1.length) (restrictMatrix a core.1 core.2) (b ∘ selected core.1) :=
  (threshold_valid j ..).mpr ((pruned_threshold_reduced a b).symm ▸ (threshold_valid j r c a b).mp soluble)

/-- Check the zero-target pair condition after removing the unit
leaf pivots. -/
def checkPrunedSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int) : Bool :=
  let core := prunedIndices a b
  checkSeparatedZeroTargetPairs (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

theorem threshold_none_of_checkPrunedSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (checked : checkPrunedSeparatedZeroTargetPairs a b = true)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (four : Soluble 2 (List.finRange r) a b) : threshold r c a b = none := by
  let core := prunedIndices a b
  have none := threshold_none_of_checkSeparatedZeroTargetPairs
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1) checked
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s)) (fun i => oddTarget (selected core.1 i))
    (pruned_soluble_of_soluble 2 a b four)
  exact (pruned_threshold_reduced a b).symm.trans none

/-- Check separation and sign balance after pruning unit leaves. -/
def checkPrunedBalancedSeparatedZeroTargetPairs (a : Fin r → Fin c → Int) (b : Fin r → Int) : Bool :=
  let core := prunedIndices a b
  checkBalancedSeparatedZeroTargetPairs (restrictMatrix a core.1 core.2) (b ∘ selected core.1)

theorem threshold_none_of_checkPrunedBalancedSeparatedZeroTargetPairs
    (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (checked : checkPrunedBalancedSeparatedZeroTargetPairs a b = true)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (oddTarget : ∀ i, b i ≠ 0 → b i % 2 = 1)
    (two : Soluble 1 (List.finRange r) a b) : threshold r c a b = none := by
  let core := prunedIndices a b
  have none := threshold_none_of_checkBalancedSeparatedZeroTargetPairs
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1) checked
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s)) (fun i => oddTarget (selected core.1 i))
    (pruned_soluble_of_soluble 1 a b two)
  exact (pruned_threshold_reduced a b).symm.trans none

/-- Leaf pruning preserves coefficient bounds while removing columns
and possibly breaking up active components. -/
theorem threshold_exponent_bound_after_pruning (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (bits e : Nat) (bounded : ∀ i, (b i).natAbs ≤ 2^bits ∧ ∀ s, (a i s).natAbs ≤ 2^bits)
    (finite : threshold r c a b = some e) : e+1 ≤ 2^(prunedActiveSupportColumnCount a b) * (bits+1) := by
  let core := prunedIndices a b
  exact threshold_exponent_bound_of_active_blocks (restrictMatrix a core.1 core.2) (b ∘ selected core.1)
    bits e (fun i => ⟨(bounded _).1,fun s => (bounded _).2 _⟩) ((pruned_threshold_reduced a b).trans finite)

/-- Limiting the surviving active blocks to two sources forces a
finite exponent above one to be two and produces an obstruction
on original rows and columns. -/
theorem threshold_two_source_pattern_after_pruning (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (width : prunedActiveSupportColumnCount a b ≤ 2)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (e : Nat) (finite : threshold r c a b = some e) (atLeast : 2 ≤ e) :
    e = 2 ∧ MatrixTwoSourcePattern a b := by
  let core := prunedIndices a b
  obtain ⟨eq,pattern⟩ := threshold_two_source_pattern_of_active_blocks
    (restrictMatrix a core.1 core.2) (b ∘ selected core.1) width
    (fun i s => unitMatrix (selected core.1 i) (selected core.2 s)) (fun i => unitTarget (selected core.1 i))
    e ((pruned_threshold_reduced a b).trans finite) atLeast
  refine ⟨eq,MatrixTwoSourcePattern.of_reindex a b (selected core.1) (selected core.2) ?_ pattern⟩
  intro s t same
  have nd : core.2.Nodup := (peel_nodup (List.finRange r) (List.finRange c) a b
    (List.nodup_finRange _) (List.nodup_finRange _)).2
  have indices := congrArg core.2.idxOf same
  simp only [selected_eq,nd.idxOf_getElem] at indices
  exact Fin.ext indices

end Jones.Khovanov.TwoPowerCongruence
