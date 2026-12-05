import Proofs.KhovanovPackedColumnSpan
import Proofs.KhovanovStatesAtDegree
import Proofs.BarNatanMarkovFiltration
import Proofs.ClosurePermutation
import Proofs.JonesCoefficientSupport
import Proofs.JonesMarkovInvariance

/-! Decide the filtration cutoffs from projected boundaries. -/

namespace Jones.Khovanov.Reduction

open Pivot Linearization PackedColumnSpan

private def pack (rows : List α) (v : Vector α) : BitVec rows.length :=
  (BitVec.ofBoolListLE (rows.map v)).cast (List.length_map _)

private theorem pack_eq_iff (rows : List α) (u v : Vector α) :
    pack rows u = pack rows v ↔ ∀ x ∈ rows, u x = v x := by
  have bit (w : Vector α) {i : Nat} (hi : i < rows.length) :
      (pack rows w).getLsbD i = w rows[i] := by
    simp [pack, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  constructor
  · intro eq x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    simpa [bit u hi,bit v hi] using congrArg (fun w : BitVec rows.length => w.getLsbD i) eq
  · intro eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [bit u hi,bit v hi]
    exact eq rows[i] (List.getElem_mem hi)

private theorem pack_zero (rows : List α) : pack rows (zero : Vector α) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [pack,zero,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

private theorem pack_add (rows : List α) (u v : Vector α) :
    pack rows (add u v) = pack rows u ^^^ pack rows v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [pack,add,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

private def projectedColumns {α : Type} [DecidableEq α] (d : Complex α) (rows sources : List α) :
    List (BitVec rows.length) := sources.map fun s => pack rows (d.d (basis s))

private theorem projected_boundaries {α : Type} [DecidableEq α] (d : Complex α)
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

private theorem classAbove_iff_boundary {α : Type} (d : Complex α) (q : α → Int) (cutoff : Int)
    (u : d.Cycle) : d.classAbove q cutoff (Quotient.mk _ u) ↔
      ∃ w, ∀ a, q a < cutoff → d.d w a = u.val a := by
  constructor
  · rintro ⟨v,above,eq⟩
    obtain ⟨w,changeRep⟩ := Quotient.exact eq
    refine ⟨w,fun a below => ?_⟩
    have atRow := congrFun changeRep a
    simpa [add,above a below] using atRow
  · rintro ⟨w,atRows⟩
    let v : d.Cycle := ⟨add (d.d w) u.val, by rw [d.map_add,d.square_zero,u.property,zero_add]⟩
    refine ⟨v,fun a below => ?_,Quotient.sound ⟨w,?_⟩⟩
    · change (d.d w a ^^ u.val a) = false
      simp [atRows a below]
    · change d.d w = add (add (d.d w) u.val) u.val
      rw [add_assoc,add_self,add_zero]

private abbrev terminal (b : Braid) := (braidNormalForm b).terminal

private def transferredRepresentative (b : Braid) : (braidFilteredModel b).transferred.Cycle :=
  let m := braidFilteredModel b
  let u := BarNatanConjugation.monomialRepresentative b true
  ⟨m.lowerVector u.val, (m.lower_chain u.val).symm.trans
    ((congrArg m.lowerVector u.property).trans m.lower_zero)⟩

private theorem transferredRepresentative_class (b : Braid) :
    Quotient.mk _ (transferredRepresentative b) = transferredClass b true := by
  let m := braidFilteredModel b
  let u := BarNatanConjugation.monomialRepresentative b true
  exact (m.lower_representative u).trans (congrArg m.fromOriginal
    (BarNatanConjugation.monomialRepresentative_class b true))

/-- Project the transferred boundaries onto the rows below a filtration
cutoff and test if they span the corresponding part of the representative. -/
def canonicalClassAboveByPackedBoundary (b : Braid) (cutoff : Int) : Bool :=
  let c := terminal b
  let d := (braidFilteredModel b).transferred
  let rows := c.nodes.filter fun s => decide ((c.degree s).2 < cutoff)
  let sources := c.nodes.filter fun s => decide ((c.degree s).2 + 2 < cutoff)
  PackedColumnSpan.contains (projectedColumns d rows sources) (pack rows (transferredRepresentative b).val)

theorem canonicalClassAboveByPackedBoundary_correct (b : Braid) (cutoff : Int) :
    canonicalClassAboveByPackedBoundary b cutoff = true ↔ canonicalClassAbove b cutoff := by
  let c := terminal b
  let m := braidFilteredModel b
  let d := m.transferred
  let q (x : c.Index) := (c.degree x).2
  let rows := c.nodes.filter fun s => decide (q s < cutoff)
  let sources := c.nodes.filter fun s => decide (q s + 2 < cutoff)
  let u := transferredRepresentative b
  have omitted (s : c.Index) (outside : s ∉ sources) : pack rows (d.d (basis s)) = 0 := by
    rw [← pack_zero rows]
    apply (pack_eq_iff _ _ _).mpr
    intro t ht
    have below : q t < cutoff := of_decide_eq_true (List.mem_filter.mp ht).2
    apply Bool.eq_false_iff.mpr
    intro present
    have rise := gap_nonzero m.raises present
    change 2 ≤ q t - q s at rise
    exact outside (List.mem_filter.mpr ⟨c.complete s,decide_eq_true (by omega)⟩)
  change PackedColumnSpan.contains (projectedColumns d rows sources) (pack rows u.val) = true ↔ _
  rw [PackedColumnSpan.contains_correct, projected_boundaries d c.nodes rows sources c.nodup c.complete omitted]
  simp only [pack_eq_iff]
  have rowIff (s : c.Index) : s ∈ rows ↔ q s < cutoff := by simp [rows,c.complete s]
  simp only [rowIff]
  rw [← classAbove_iff_boundary d q cutoff u, transferredRepresentative_class]
  exact m.classAbove_iff.symm

private def monomialEntry {n : Nat} {w : BraidWord n} (s t : ConcreteCube.State w) : Bool :=
  match (List.finRange w.length).find? (fun i => s.bits i != t.bits i) with
  | none => false
  | some i => BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t

private theorem uniqueChangedCrossing {n : Nat} {w : BraidWord n} {s t : ConcreteCube.State w}
    {i : Fin w.length} (nonzero : BarNatanConcreteSaddles.edgeCoefficient
      BarNatanConcreteSaddles.deformedRule i s t = true) :
    s.bits i ≠ t.bits i ∧ ∀ j, j ≠ i → s.bits j = t.bits j := by
  have ⟨enabled,raised,_⟩ := (BarNatanConcreteSaddles.edgeCoefficient_iff _ _ _ _).mp nonzero
  refine ⟨?_,fun j other => ?_⟩
  · simp [enabled,raised]
  · simp [raised,ConcreteCube.raise_other _ other]

private theorem monomialEntry_eq_true_iff_saddle {n : Nat} {w : BraidWord n} (s t : ConcreteCube.State w) :
    monomialEntry s t = true ↔ ∃ i : Fin w.length,
      BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t = true := by
  unfold monomialEntry
  let changed (i : Fin w.length) := s.bits i != t.bits i
  change (match (List.finRange w.length).find? changed with
    | none => false
    | some i => BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t) = true ↔ _
  cases found : (List.finRange w.length).find? changed with
  | none =>
    constructor
    · simp
    · rintro ⟨i,present⟩
      have marked : changed i = true := by simpa [changed] using (uniqueChangedCrossing present).1
      exact (List.find?_eq_none.mp found i (by simp) marked).elim
  | some i =>
    change BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t = true ↔ _
    constructor
    · exact fun present => ⟨i,present⟩
    · rintro ⟨j,present⟩
      have marked : s.bits i ≠ t.bits i := by
        simpa [changed] using List.find?_some found
      have same : i = j := by
        apply Classical.byContradiction
        intro other
        exact marked ((uniqueChangedCrossing present).2 i other)
      exact same.symm ▸ present

private theorem monomialEntry_eq_sum {n : Nat} {w : BraidWord n} (s t : ConcreteCube.State w) :
    monomialEntry s t = sum (List.finRange w.length) (fun i =>
      BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t) := by
  let indices := List.finRange w.length
  let changed (i : Fin w.length) := s.bits i != t.bits i
  let entry (i : Fin w.length) := BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t
  have onlyChanged {i : Fin w.length} (nonzero : entry i = true) :
      changed i = true ∧ ∀ j, j ≠ i → changed j = false := by
    have unique := uniqueChangedCrossing nonzero
    simpa [changed] using unique
  change (match indices.find? changed with | none => false | some i => entry i) = sum indices entry
  cases found : indices.find? changed with
  | none =>
    rw [← sum_false indices]
    apply sum_congr
    intro i member
    symm
    exact Bool.eq_false_iff.mpr (fun nonzero => List.find?_eq_none.mp found i member (onlyChanged nonzero).1)
  | some i =>
    have marked := List.find?_some found
    change entry i = sum indices entry
    rw [← sum_delta indices (List.nodup_finRange _) i (List.mem_of_find?_eq_some found) entry]
    apply sum_congr
    intro j _
    by_cases same : i = j
    · simp [same]
    · have off : entry j = false := Bool.eq_false_iff.mpr (fun nonzero =>
        Bool.false_ne_true (((onlyChanged nonzero).2 i same).symm.trans marked))
      simp [off]

private theorem monomialEntry_eq {n : Nat} {w : BraidWord n} (s t : ConcreteCube.State w) :
    monomialEntry s t = (BarNatanConjugation.monomialComplex w).d (basis s) t := by
  change _ = sum (ConcreteCube.states w) (fun a =>
    sum (List.finRange w.length) fun i =>
      basis s a && BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i a t)
  rw [monomialEntry_eq_sum]
  rw [← sum_delta (ConcreteCube.states w) (ConcreteCube.states_nodup w) s (ConcreteCube.mem_states s)
    (fun a => sum (List.finRange w.length) fun i =>
      BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i a t)]
  apply sum_congr
  intro a _
  rw [sum_and_left]
  by_cases eq : s = a <;> simp [basis,eq]

/-- Compute the same boundary cutoff directly on the braid cube. Each
matrix entry is evaluated from its local saddles. -/
def canonicalClassAboveByLocalBoundaries (b : Braid) (cutoff : Int) : Bool :=
  let nodes := ConcreteCube.states b.word
  let rows := nodes.filter fun s => decide (s.bidegree.2 < cutoff)
  let u := BarNatanConjugation.monomialRepresentative b true
  PackedColumnSpan.contains (rows.map fun s => pack rows (monomialEntry s)) (pack rows u.val)

theorem canonicalClassAboveByLocalBoundaries_correct (b : Braid) (cutoff : Int) :
    canonicalClassAboveByLocalBoundaries b cutoff = true ↔ canonicalClassAbove b cutoff := by
  let d := BarNatanConjugation.monomialComplex b.word
  let nodes := ConcreteCube.states b.word
  let q (x : ConcreteCube.State b.word) := x.bidegree.2
  let rows := nodes.filter fun s => decide (q s < cutoff)
  let u := BarNatanConjugation.monomialRepresentative b true
  change PackedColumnSpan.contains (rows.map fun s => pack rows (monomialEntry s)) (pack rows u.val) = true ↔ _
  have local_eq : (rows.map fun s => pack rows (monomialEntry s)) = projectedColumns d rows rows := by
    apply List.map_congr_left
    intro s _
    exact congrArg (pack rows) (funext (monomialEntry_eq s))
  have omitted (s : ConcreteCube.State b.word) (outside : s ∉ rows) : pack rows (d.d (basis s)) = 0 := by
    rw [← pack_zero rows]
    apply (pack_eq_iff _ _ _).mpr
    intro t ht
    have below : q t < cutoff := of_decide_eq_true (List.mem_filter.mp ht).2
    have high : cutoff ≤ q s := Int.le_of_not_gt (fun low =>
      outside (List.mem_filter.mpr ⟨ConcreteCube.mem_states s, decide_eq_true low⟩))
    exact BarNatanConjugation.monomial_filtered (basis_above q s) t (Int.lt_of_lt_of_le below high)
  rw [local_eq,PackedColumnSpan.contains_correct,
    projected_boundaries d nodes rows rows (ConcreteCube.states_nodup b.word) ConcreteCube.mem_states omitted]
  simp only [pack_eq_iff]
  have rowIff (s : ConcreteCube.State b.word) : s ∈ rows ↔ q s < cutoff := by
    simp [rows,nodes,ConcreteCube.mem_states s]
  simp only [rowIff]
  rw [← classAbove_iff_boundary d q cutoff u, BarNatanConjugation.monomialRepresentative_class]
  rfl

theorem canonicalClassAboveByLocalBoundaries_eq_transferred (b : Braid) (cutoff : Int) :
    canonicalClassAboveByLocalBoundaries b cutoff = canonicalClassAboveByPackedBoundary b cutoff := by
  apply Bool.eq_iff_iff.mpr
  exact (canonicalClassAboveByLocalBoundaries_correct b cutoff).trans
    (canonicalClassAboveByPackedBoundary_correct b cutoff).symm

private def degreePart (h : α → Int) (i : Int) (v : Vector α) : Vector α :=
  fun a => if h a = i then v a else false

private theorem differential_degreePart {α : Type} [DecidableEq α] (d : Complex α)
    (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes) (h : α → Int)
    (shift : RaisesDegree h d) (i : Int) (w : Vector α) :
    d.d (degreePart h i w) = degreePart h (i+1) (d.d w) := by
  funext t
  by_cases same : h t = i+1
  · simp only [degreePart,ite_eq_left same]
    rw [FiniteComplex.differential_columns nodes nd complete,FiniteComplex.differential_columns nodes nd complete]
    apply sum_congr
    intro s _
    cases entry : d.d (basis s) t
    · simp
    · have step := degree_nonzero shift entry
      have source : h s = i := by omega
      simp [degreePart,source]
  · have supported : supportedIn h i (degreePart h i w) := fun _ outside => by simp [degreePart,outside]
    simpa [degreePart,same] using shift supported t same

private theorem classAbove_iff_degreeZeroBoundary {α : Type} [DecidableEq α] (d : Complex α)
    (nodes : List α) (nd : nodes.Nodup) (complete : ∀ a, a ∈ nodes) (h q : α → Int)
    (shift : RaisesDegree h d) (cutoff : Int) (u : d.Cycle)
    (degree : d.classInDegree h 0 (Quotient.mk _ u)) :
    d.classAbove q cutoff (Quotient.mk _ u) ↔
      ∃ w, ∀ a, h a = 0 → q a < cutoff → d.d w a = u.val a := by
  constructor
  · intro above
    obtain ⟨w,repair⟩ := (classAbove_iff_boundary d q cutoff u).mp above
    exact ⟨w,fun a _ => repair a⟩
  · rintro ⟨w,repair⟩
    obtain ⟨v,support,equalClass⟩ := degree
    obtain ⟨z,correction⟩ := Quotient.exact equalClass
    have above : d.classAbove q cutoff (Quotient.mk _ v) := by
      apply (classAbove_iff_boundary d q cutoff v).mpr
      refine ⟨degreePart h (-1) (add w z),fun a below => ?_⟩
      rw [differential_degreePart d nodes nd complete h shift,d.map_add,correction]
      change (if h a = 0 then d.d w a ^^ (v.val a ^^ u.val a) else false) = v.val a
      by_cases same : h a = 0
      · simp [same,repair a same below,← Bool.xor_assoc,Bool.xor_comm (u.val a) (v.val a)]
      · simp [same,support a same]
    exact equalClass ▸ above

private def canonicalTensorCoordinate {n : Nat} {w : BraidWord n}
    (s t : ConcreteCube.State w) : Bool :=
  (List.ofFn s.bits == List.ofFn t.bits) && BarNatanBasisChange.coefficient s.labels t.labels

private theorem canonicalTensorCoordinate_eq (b : Braid) (knot : IsKnot b) :
    canonicalTensorCoordinate (BarNatanColoring.canonical b.word) =
      (BarNatanConjugation.monomialRepresentative b true).val := by
  let s := BarNatanColoring.canonical b.word
  let u := (BarNatanConjugation.monomialRepresentative b true).val
  have basisImage : BarNatanBasisChange.changeCube u = basis s :=
    (BarNatanConjugation.monomialRepresentative_changeCube b true).trans
      (BarNatanConjugation.project_canonical_basis b knot)
  have asTensor : u = BarNatanBasisChange.changeCube (basis s) :=
    (BarNatanBasisChange.changeCube_involutive u).symm.trans
      (congrArg BarNatanBasisChange.changeCube basisImage)
  funext t
  change canonicalTensorCoordinate s t = u t
  rw [asTensor]
  by_cases same : s.bits = t.bits
  · rw [BarNatanConjugation.changeCube_basis_at same]
    simp [canonicalTensorCoordinate,same]
  · have notSame : List.ofFn s.bits ≠ List.ofFn t.bits := by
      intro eq
      apply same
      funext i
      have atCoordinate := congrArg (fun bits : List Bool => bits[i.val]?) eq
      have get (bits : Fin b.word.length → Bool) : (List.ofFn bits)[i.val]? = some (bits i) :=
        List.getElem?_eq_some_iff.mpr ⟨by simp, List.getElem_ofFn _⟩
      exact Option.some.inj (by simpa only [get] using atCoordinate)
    simp only [canonicalTensorCoordinate,beq_eq_false_iff_ne.mpr notSame,Bool.false_and,
      BarNatanConjugation.changeCube_eq_transform,BarNatanConjugation.transform]
    rw [← sum_false (BarNatanConjugation.fiber b.word t.bits)]
    apply sum_congr
    intro x hx
    have xBits := BarNatanConjugation.mem_fiber.mp hx
    have different : s ≠ x := fun eq => same (congrArg ConcreteCube.State.bits eq |>.trans xBits)
    simp [basis,different]

private inductive RowTrie (α : Type) where
  | empty
  | node (rows : List α) (zeros ones : RowTrie α)

private def RowTrie.lookup : RowTrie α → List Bool → List α
  | .empty, _ => []
  | .node rows _ _, [] => rows
  | .node _ zeros _, false :: rest => zeros.lookup rest
  | .node _ _ ones, true :: rest => ones.lookup rest

private def RowTrie.insert (row : α) : List Bool → RowTrie α → RowTrie α
  | [], .empty => .node [row] .empty .empty
  | [], .node rows zeros ones => .node (row :: rows) zeros ones
  | false :: rest, .empty => .node [] (insert row rest .empty) .empty
  | true :: rest, .empty => .node [] .empty (insert row rest .empty)
  | false :: rest, .node rows zeros ones => .node rows (insert row rest zeros) ones
  | true :: rest, .node rows zeros ones => .node rows zeros (insert row rest ones)

private theorem RowTrie.lookup_insert (tree : RowTrie α) (row : α) (key query : List Bool) :
    (tree.insert row key).lookup query =
      if key = query then row :: tree.lookup query else tree.lookup query := by
  induction key generalizing tree query with
  | nil =>
    cases query with
    | nil => cases tree <;> simp [RowTrie.lookup,RowTrie.insert]
    | cons first tail => cases first <;> cases tree <;> simp [RowTrie.lookup,RowTrie.insert]
  | cons bit rest ih =>
    cases bit <;> cases tree <;> cases query with
    | nil => simp [RowTrie.lookup,RowTrie.insert]
    | cons first tail => cases first <;> simp [RowTrie.lookup,RowTrie.insert,ih]

private abbrev TaggedBoundaryRow (w : BraidWord n) (width : Nat) := Fin width × ConcreteCube.State w × Int

private def rowsByResolution {n : Nat} {w : BraidWord n} {width : Nat} :
    List (TaggedBoundaryRow w width) → RowTrie (TaggedBoundaryRow w width)
  | [] => .empty
  | row :: rest =>
    (rowsByResolution rest).insert row (List.ofFn row.2.1.bits)

private theorem mem_rowsByResolution {n : Nat} {w : BraidWord n} {width : Nat}
    (indexed : List (TaggedBoundaryRow w width)) (key : List Bool) (row : TaggedBoundaryRow w width) :
    row ∈ (rowsByResolution indexed).lookup key ↔ row ∈ indexed ∧ List.ofFn row.2.1.bits = key := by
  induction indexed with
  | nil => simp [rowsByResolution,RowTrie.lookup]
  | cons first tail ih =>
    simp only [rowsByResolution,RowTrie.lookup_insert]
    by_cases same : List.ofFn first.2.1.bits = key
    · simp only [same,ite_eq_left,List.mem_cons,ih]
      constructor
      · rintro (rfl | member)
        · exact ⟨Or.inl rfl,same⟩
        · exact ⟨Or.inr member.1,member.2⟩
      · rintro ⟨rfl | inTail,sameKey⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨inTail,sameKey⟩
    · simp only [same,ite_false,ih,List.mem_cons]
      constructor
      · rintro ⟨member,sameKey⟩
        exact ⟨Or.inr member,sameKey⟩
      · rintro ⟨rfl | member,sameKey⟩
        · exact (same sameKey).elim
        · exact ⟨member,sameKey⟩

private def markedRows (width : Nat) (indices : List (Fin width)) : BitVec width :=
  indices.foldr (fun i acc => BitVec.twoPow width i.val ||| acc) 0

private theorem markedRows_bit (width : Nat) (indices : List (Fin width)) (i : Fin width) :
    (markedRows width indices).getLsbD i.val = true ↔ i ∈ indices := by
  induction indices with
  | nil => simp [markedRows]
  | cons j rest ih =>
    change (BitVec.twoPow width j.val ||| markedRows width rest).getLsbD i.val = true ↔ _
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq,j.isLt,true_and,ih,List.mem_cons,Fin.ext_iff]
    exact or_congr eq_comm Iff.rfl

private def indexedRows {w : BraidWord n} (rows : List (ConcreteCube.State w)) :
    List (TaggedBoundaryRow w rows.length) :=
  (List.finRange rows.length).map fun i =>
    let t := rows[i.val]
    (i,t,t.bidegree.2)

private theorem in_indexedRows {w : BraidWord n} (rows : List (ConcreteCube.State w))
    {i : Fin rows.length} {t : ConcreteCube.State w} {q : Int} :
    (i,t,q) ∈ indexedRows rows ↔ t = rows[i.val] ∧ q = t.bidegree.2 := by
  simp only [indexedRows,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨index,_,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨i,by simp,rfl,rfl,rfl⟩

open ComponentGraph ResolutionLabelDegree in
private theorem cutPathOutsideBridge (bridge : Bridge) {x y : Vertex}
    (path : Connected bridge.joined x y) (outside : ¬ bridge.Affected x) :
    Connected bridge.edges x y := by
  induction path with
  | refl => exact .refl _
  | edge inGraph =>
    rcases List.mem_append.mp inGraph with inCut | extra
    · exact .edge inCut
    · cases List.mem_singleton.mp extra
      exact (outside (.inl (.refl _))).elim
  | symm path ih =>
    exact (ih (fun affected => outside ((bridge.affected_join path).mp affected))).symm
  | trans left _ ihLeft ihRight =>
    exact (ihLeft outside).trans (ihRight (fun affected => outside ((bridge.affected_join left).mpr affected)))

open ComponentGraph ResolutionComponents BraidSaddleConnectivity in
private theorem unaffectedPathSurvives {n : Nat} {w : BraidWord n}
    (i : Fin w.length) (s t : ConcreteCube.State w)
    (enabled : s.bits i = false) (raised : t.bits = ConcreteCube.raise s.bits i) {x y : Vertex}
    (path : Connected (closedEdges (ConcreteCube.rows w s.bits)) x y)
    (outsideLeft : ¬ Connected (closedEdges (ConcreteCube.rows w s.bits)) (BraidCubeDifferential.leftSource w i) x)
    (outsideRight : ¬ Connected (closedEdges (ConcreteCube.rows w s.bits)) (BraidCubeDifferential.rightSource w i) x) :
    Connected (closedEdges (ConcreteCube.rows w t.bits)) x y := by
  let old := ConcreteCube.orientedRows w s.bits
  let row := ConcreteCube.atCrossing w s.bits i
  have position : old[i.val]? = some (row.1,row.2) := ConcreteCube.rowAt_spec w s.bits i
  let bridge := switchBridge old position
  have next : ConcreteCube.orientedRows w t.bits = old.set i.val (row.1,!row.2) := by
    rw [raised]
    exact BraidCubeDifferential.rows_raise w s.bits i enabled
  change Connected (graph (ConcreteCube.orientedRows w t.bits)) x y
  rw [next]
  rcases switch_connectivity old position with ⟨toCut,toJoined⟩ | ⟨toJoined,toCut⟩
  · exact (toJoined x y).mpr (bridge.lift ((toCut x y).mp path))
  · apply (toCut x y).mpr
    apply cutPathOutsideBridge bridge ((toJoined x y).mp path)
    rintro (left | right)
    · exact outsideLeft ((toJoined bridge.a x).mpr (bridge.lift left))
    · exact outsideRight ((toJoined bridge.b x).mpr (bridge.lift right))

private def matchesRepresentative (part : List Vertex × Bool) (color : Vertex → Bool) : Bool :=
  match part.1 with
  | [] => true
  | x :: _ => part.2 == color x

private def localCoefficientFromLabels {n : Nat} {w : BraidWord n}
    (i : Fin w.length) (s t : ConcreteCube.State w) : Bool :=
  let u := BraidCubeDifferential.leftSource w i
  let v := BraidCubeDifferential.rightSource w i
  let split := s.labels.any fun part => part.1.contains u && part.1.contains v
  BarNatanConcreteSaddles.deformedRule split (s.color u) (s.color v) (t.color u) (t.color v) &&
    s.labels.all fun part => part.1.contains u || part.1.contains v ||
      matchesRepresentative part t.color

open ChainBasis ResolutionComponents ComponentGraph SaddleEnumeration in
private theorem localCoefficientFromLabels_correct {n : Nat} {w : BraidWord n}
    (i : Fin w.length) (s t : ConcreteCube.State w) (enabled : s.bits i = false)
    (raised : t.bits = ConcreteCube.raise s.bits i) :
    localCoefficientFromLabels i s t =
      BarNatanConcreteSaddles.localCoefficient BarNatanConcreteSaddles.deformedRule i s t := by
  let resolved := ConcreteCube.rows w s.bits
  let u := BraidCubeDifferential.leftSource w i
  let v := BraidCubeDifferential.rightSource w i
  have projection : s.labels.map Prod.fst = closedComponents resolved :=
    ((ChainBasis.mem_labelings_iff _ _).mp s.valid).1
  have partition := (closedComponents_flatten_perm resolved).nodup_iff.mpr (closedVertices_nodup _ _)
  have labelComponent (part : List Vertex × Bool) (member : part ∈ s.labels) :
      part.1 ∈ closedComponents resolved := projection ▸ List.mem_map_of_mem member
  have split : (s.labels.any fun part => part.1.contains u && part.1.contains v) = sameCircle resolved u v := by
    rw [sameCircle,← projection,List.any_map]
    rfl
  have sameAt (part : List Vertex × Bool) (member : part ∈ s.labels) {x : Vertex} (inPart : x ∈ part.1)
      (y : Vertex) : sameCircle resolved y x = part.1.contains y := by
    apply Bool.eq_iff_iff.mpr
    simp only [sameCircle,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]
    constructor
    · rintro ⟨other,inOther,yIn,xIn⟩
      have equal := component_eq_of_mem _ partition (labelComponent part member) inOther inPart xIn
      exact equal.symm ▸ yIn
    · intro yIn
      exact ⟨part.1,labelComponent part member,yIn,inPart⟩
  have matchesAll (l : List Vertex × Bool) (member : l ∈ s.labels)
      (outside : ¬ (l.1.contains u = true ∨ l.1.contains v = true)) :
      matchesRepresentative l t.color = true ↔ ∀ x ∈ l.1, (l.2 == t.color x) = true := by
    have component := labelComponent l member
    cases l with
    | mk vertices value =>
      cases vertices with
      | nil => simp [matchesRepresentative]
      | cons first rest =>
        have firstMember : first ∈ first :: rest := List.mem_cons_self
        have onGrid : first ∈ closedVertices n resolved.length := (closedComponents_flatten_perm resolved).mem_iff.mp
          (List.mem_flatten.mpr ⟨first :: rest,component,firstMember⟩)
        have noLeft : ¬ Connected (closedEdges resolved) u first := by
          intro path
          apply outside
          left
          have h := (sameCircle_iff_connected resolved (ConcreteCube.leftSource_mem w s.bits i)).mpr path
          rwa [sameAt _ member firstMember u] at h
        have noRight : ¬ Connected (closedEdges resolved) v first := by
          intro path
          apply outside
          right
          have h := (sameCircle_iff_connected resolved (ConcreteCube.rightSource_mem w s.bits i)).mpr path
          rwa [sameAt _ member firstMember v] at h
        constructor
        · intro stored x present
          have connected := (closedComponents_connected resolved onGrid).mp
            ⟨first :: rest,component,firstMember,present⟩
          have equal := t.colored (unaffectedPathSurvives i s t enabled raised connected noLeft noRight)
          rw [← equal]
          exact stored
        · intro all
          exact all first firstMember
  have allAt : (s.labels.all fun part => part.1.contains u || part.1.contains v ||
      matchesRepresentative part t.color) =
      ((closedVertices n resolved.length).all fun x =>
        sameCircle resolved u x || sameCircle resolved v x || (s.color x == t.color x)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro checked x onGrid
      obtain ⟨part,within,contains,_⟩ := closedComponents_unique_block resolved onGrid
      rw [← projection] at within
      obtain ⟨l,member,rfl⟩ := List.mem_map.mp within
      have color : s.color x = l.2 := vertexColor_of_circle resolved s.valid member contains
      rw [sameAt l member contains u,sameAt l member contains v,color]
      have keep := checked l member
      simp only [Bool.or_eq_true] at keep ⊢
      by_cases incoming : l.1.contains u = true ∨ l.1.contains v = true
      · exact Or.inl incoming
      · exact Or.inr ((matchesAll l member incoming).mp (keep.resolve_left incoming) x contains)
    · intro checked l member
      simp only [Bool.or_eq_true]
      by_cases incoming : l.1.contains u = true ∨ l.1.contains v = true
      · exact Or.inl incoming
      · right
        apply (matchesAll l member incoming).mpr
        intro x contains
        have onGrid : x ∈ closedVertices n resolved.length := (closedComponents_flatten_perm resolved).mem_iff.mp
          (List.mem_flatten.mpr ⟨l.1,labelComponent l member,contains⟩)
        have color : s.color x = l.2 := vertexColor_of_circle resolved s.valid member contains
        have keep := checked x onGrid
        rw [sameAt l member contains u,sameAt l member contains v,color] at keep
        simp only [Bool.or_eq_true] at keep
        exact keep.resolve_left incoming
  change ((BarNatanConcreteSaddles.deformedRule _ _ _ _ _) && _) =
    SaddleEnumeration.allowedWith BarNatanConcreteSaddles.deformedRule resolved u v s.color t.color
  rw [SaddleEnumeration.allowedWith,split,allAt]

open BarNatanConcreteSaddles in
private theorem edgeQuantumChange {n : Nat} {w : BraidWord n} (i : Fin w.length)
    (s t : ConcreteCube.State w) (nonzero : edgeCoefficient deformedRule i s t = true) :
    t.bidegree.2 = s.bidegree.2 ∨ t.bidegree.2 = s.bidegree.2 + 2 := by
  rw [deformed_edgeCoefficient] at nonzero
  by_cases ordinary : edgeCoefficient FourTailFaces.saddleRule i s t = true
  · obtain ⟨enabled,raised,coefficient⟩ := (edgeCoefficient_iff _ _ _ _).mp ordinary
    have member : t ∈ ConcreteCube.edge i s := (ConcreteCube.mem_edge_iff i s t).mpr ⟨enabled,raised,coefficient⟩
    have grade := congrArg (fun g : Int × Int => g.2) (ConcreteCube.edge_bidegree i member)
    exact .inl grade
  · have correction : edgeCoefficient correctionRule i s t = true := by
      have vanishes := Bool.eq_false_iff.mpr ordinary
      simpa [vanishes] using nonzero
    obtain ⟨enabled,raised,coefficient⟩ := (edgeCoefficient_iff _ _ _ _).mp correction
    exact .inr (congrArg Prod.snd (correction_bidegree i s t enabled raised coefficient))

private def sparseMonomialColumn {n : Nat} {w : BraidWord n} {width : Nat}
    (table : RowTrie (TaggedBoundaryRow w width))
    (s : ConcreteCube.State w) : BitVec width :=
  let quantum := s.bidegree.2
  markedRows width ((List.finRange w.length).flatMap fun i =>
    if s.bits i then []
    else (table.lookup (List.ofFn (ConcreteCube.raise s.bits i))).filterMap fun (j,t,degree) =>
      if (degree == quantum || degree == quantum + 2) && localCoefficientFromLabels i s t then some j else none)

private theorem sparseMonomialColumn_correct {n : Nat} {w : BraidWord n} (rows : List (ConcreteCube.State w))
    (s : ConcreteCube.State w) :
    sparseMonomialColumn (rowsByResolution (indexedRows rows)) s = pack rows (monomialEntry s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin rows.length := ⟨j,hj⟩
  let t := rows[j]
  have atRow : (pack rows (monomialEntry s)).getLsbD j = monomialEntry s t := by
    simp [pack,t,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  rw [atRow]
  apply Bool.eq_iff_iff.mpr
  change (markedRows rows.length _).getLsbD i.val = true ↔ monomialEntry s t = true
  rw [markedRows_bit,monomialEntry_eq_true_iff_saddle]
  constructor
  · intro hm
    obtain ⟨k,_,atIndex⟩ := List.mem_flatMap.mp hm
    by_cases enabled : s.bits k = false
    · simp only [enabled,Bool.false_eq_true,ite_false,List.mem_filterMap] at atIndex
      obtain ⟨⟨idx,candidate,degree⟩,bucket,selected⟩ := atIndex
      by_cases contributes : ((degree == s.bidegree.2 || degree == s.bidegree.2 + 2) &&
          localCoefficientFromLabels k s candidate) = true
      · simp only [contributes,ite_true,Option.some.injEq] at selected
        subst idx
        have ⟨member,bits⟩ := (mem_rowsByResolution _ _ _).mp bucket
        have identity : candidate = t := ((in_indexedRows rows).mp member).1
        subst candidate
        have raised : t.bits = ConcreteCube.raise s.bits k := by
          funext a
          have atBit := congrArg (fun code : List Bool => code[a.val]?) bits
          have get (b : Fin w.length → Bool) : (List.ofFn b)[a.val]? = some (b a) :=
            List.getElem?_eq_some_iff.mpr ⟨by simp, List.getElem_ofFn _⟩
          exact Option.some.inj (by simpa only [get] using atBit)
        exact ⟨k,(BarNatanConcreteSaddles.edgeCoefficient_iff _ _ _ _).mpr
          ⟨enabled,raised,(localCoefficientFromLabels_correct k s t enabled raised).symm.trans
            (Bool.and_eq_true_iff.mp contributes).2⟩⟩
      · simp [contributes] at selected
    · have disabled : s.bits k = true := by cases req : s.bits k <;> simp_all
      simp [disabled] at atIndex
  · rintro ⟨k,nonzero⟩
    obtain ⟨enabled,raised,contributes⟩ := (BarNatanConcreteSaddles.edgeCoefficient_iff _ _ _ _).mp nonzero
    have degree : (t.bidegree.2 == s.bidegree.2 || t.bidegree.2 == s.bidegree.2 + 2) = true := by
      simpa only [Bool.or_eq_true,beq_iff_eq] using edgeQuantumChange k s t nonzero
    refine List.mem_flatMap.mpr ⟨k,by simp,?_⟩
    simp only [enabled,Bool.false_eq_true,ite_false]
    refine List.mem_filterMap.mpr ⟨(i,t,t.bidegree.2),?_,?_⟩
    · exact (mem_rowsByResolution _ _ _).mpr ⟨(in_indexedRows rows).mpr ⟨rfl,rfl⟩,congrArg List.ofFn raised⟩
    · simp [degree,localCoefficientFromLabels_correct k s t enabled raised,contributes]

private def containsWhenNeeded (target : BitVec width) (build : Unit → List (BitVec width)) : Bool :=
  if target == 0 then true else PackedColumnSpan.contains (build ()) target

private theorem containsWhenNeeded_eq (target : BitVec width) (build : Unit → List (BitVec width)) :
    containsWhenNeeded target build = PackedColumnSpan.contains (build ()) target := by
  by_cases zero : target = 0
  · simp [containsWhenNeeded,PackedColumnSpan.contains,zero]
  · have positive : (target == (0 : BitVec width)) = false := beq_eq_false_iff_ne.mpr zero
    simp only [containsWhenNeeded,positive,Bool.false_eq_true,ite_false]

private def degreeBlockRows (b : Braid) (cutoff : Int) : List (ConcreteCube.State b.word) :=
  (ConcreteCube.statesAtDegree b.word 0).filter fun s => decide (s.bidegree.2 < cutoff)

private def degreeBlockSources (b : Braid) (cutoff : Int) : List (ConcreteCube.State b.word) :=
  (ConcreteCube.statesAtDegree b.word (-1)).filter fun s => decide (s.bidegree.2 < cutoff)

private def degreeBlockColumns (b : Braid) (cutoff : Int) (rows : List (ConcreteCube.State b.word)) :
    List (BitVec rows.length) :=
  let table := rowsByResolution (indexedRows rows)
  (degreeBlockSources b cutoff).map (sparseMonomialColumn table)

private def degreeBlockTarget (b : Braid) (rows : List (ConcreteCube.State b.word)) : BitVec rows.length :=
  pack rows (canonicalTensorCoordinate (BarNatanColoring.canonical b.word))

/-- Compute the cutoff on the incoming differential from homological
degree minus one to degree zero, constructing enhancements only there. -/
def canonicalClassAboveByDegreeBlock (b : Braid) (cutoff : Int) : Bool :=
  let rows := degreeBlockRows b cutoff
  containsWhenNeeded (degreeBlockTarget b rows) fun _ => degreeBlockColumns b cutoff rows

theorem canonicalClassAboveByDegreeBlock_correct (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    canonicalClassAboveByDegreeBlock b cutoff = true ↔ canonicalClassAbove b cutoff := by
  let d := BarNatanConjugation.monomialComplex b.word
  let nodes := ConcreteCube.states b.word
  let h (x : ConcreteCube.State b.word) := x.bidegree.1
  let q (x : ConcreteCube.State b.word) := x.bidegree.2
  let rows := (ConcreteCube.statesAtDegree b.word 0).filter (fun s => decide (q s < cutoff))
  let sources := (ConcreteCube.statesAtDegree b.word (-1)).filter (fun s => decide (q s < cutoff))
  let u := BarNatanConjugation.monomialRepresentative b true
  have shift : RaisesDegree h d := monomial_raises_homological b
  have rowIff (s : ConcreteCube.State b.word) : s ∈ rows ↔ h s = 0 ∧ q s < cutoff := by
    simp [rows,h,ConcreteCube.mem_statesAtDegree]
  have sourceIff (s : ConcreteCube.State b.word) : s ∈ sources ↔ h s = -1 ∧ q s < cutoff := by
    simp [sources,h,ConcreteCube.mem_statesAtDegree]
  change containsWhenNeeded (pack rows (canonicalTensorCoordinate (BarNatanColoring.canonical b.word)))
    (fun _ => sources.map (sparseMonomialColumn (rowsByResolution (indexedRows rows)))) = true ↔ _
  rw [containsWhenNeeded_eq,canonicalTensorCoordinate_eq b knot]
  have local_eq : (sources.map (sparseMonomialColumn (rowsByResolution (indexedRows rows)))) =
      projectedColumns d rows sources := by
    apply List.map_congr_left
    intro s _
    exact (sparseMonomialColumn_correct rows s).trans (congrArg (pack rows) (funext (monomialEntry_eq s)))
  have omitted (s : ConcreteCube.State b.word) (outside : s ∉ sources) : pack rows (d.d (basis s)) = 0 := by
    rw [← pack_zero rows]
    apply (pack_eq_iff _ _ _).mpr
    intro t ht
    have ⟨zero,below⟩ := (rowIff t).mp ht
    apply Bool.eq_false_iff.mpr
    intro present
    have step := degree_nonzero shift present
    have pred : h s = -1 := by omega
    have low : q s < cutoff := by
      apply Int.lt_of_not_ge
      intro high
      have vanishes := BarNatanConjugation.monomial_filtered (basis_above q s) t (Int.lt_of_lt_of_le below high)
      exact Bool.false_ne_true (vanishes.symm.trans present)
    exact outside ((sourceIff s).mpr ⟨pred,low⟩)
  rw [local_eq,PackedColumnSpan.contains_correct,
    projected_boundaries d nodes rows sources (ConcreteCube.states_nodup b.word) ConcreteCube.mem_states omitted]
  simp only [pack_eq_iff,rowIff,and_imp]
  have degree : d.classInDegree h 0 (Quotient.mk _ u) :=
    BarNatanConjugation.monomialClass_in_degree_zero b knot true
  rw [← classAbove_iff_degreeZeroBoundary d nodes (ConcreteCube.states_nodup b.word) ConcreteCube.mem_states
    h q shift cutoff u degree, BarNatanConjugation.monomialRepresentative_class]
  rfl

theorem canonicalClassAboveByDegreeBlock_eq_local (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    canonicalClassAboveByDegreeBlock b cutoff = canonicalClassAboveByLocalBoundaries b cutoff := by
  apply Bool.eq_iff_iff.mpr
  exact (canonicalClassAboveByDegreeBlock_correct b knot cutoff).trans
    (canonicalClassAboveByLocalBoundaries_correct b cutoff).symm

/-- Produce a separating row mask for a failed cutoff. -/
def findDegreeBlockObstruction (b : Braid) (cutoff : Int) : Option Nat :=
  let rows := degreeBlockRows b cutoff
  let target := degreeBlockTarget b rows
  if target == 0 then none else
    (PackedColumnSpan.findObstruction (degreeBlockColumns b cutoff rows) target).map BitVec.toNat

/-- Check an exclusion by testing its mask on the packed columns and target. -/
def checkDegreeBlockObstruction (b : Braid) (cutoff : Int) (mask : Nat) : Bool :=
  let rows := degreeBlockRows b cutoff
  let target := degreeBlockTarget b rows
  PackedColumnSpan.checkObstruction (degreeBlockColumns b cutoff rows) target (BitVec.ofNat rows.length mask)

theorem checkDegreeBlockObstruction_sound (b : Braid) (knot : IsKnot b) (cutoff : Int) {mask : Nat}
    (accepted : checkDegreeBlockObstruction b cutoff mask = true) : ¬ canonicalClassAbove b cutoff := by
  intro above
  have hit := (canonicalClassAboveByDegreeBlock_correct b knot cutoff).mpr above
  rw [canonicalClassAboveByDegreeBlock,containsWhenNeeded_eq,PackedColumnSpan.contains_correct] at hit
  let rows := degreeBlockRows b cutoff
  have separates : PackedColumnSpan.Separates (degreeBlockColumns b cutoff rows)
      (degreeBlockTarget b rows) (BitVec.ofNat rows.length mask) :=
    (PackedColumnSpan.checkObstruction_correct _ _ _).mp accepted
  exact PackedColumnSpan.not_inSpan_of_separates separates hit

theorem findDegreeBlockObstruction_verified (b : Braid) (cutoff : Int) {mask : Nat}
    (found : findDegreeBlockObstruction b cutoff = some mask) :
    checkDegreeBlockObstruction b cutoff mask = true := by
  let rows := degreeBlockRows b cutoff
  let target := degreeBlockTarget b rows
  let columns := degreeBlockColumns b cutoff rows
  change (if target == 0 then none else (PackedColumnSpan.findObstruction columns target).map BitVec.toNat) =
    some mask at found
  by_cases zero : target = 0
  · have eq := beq_iff_eq.mpr zero
    simp only [eq,ite_true] at found
    cases found
  · have eq := beq_eq_false_iff_ne.mpr zero
    simp only [eq,Bool.false_eq_true,ite_false] at found
    obtain ⟨dual,certificate,rfl⟩ := Option.map_eq_some_iff.mp found
    change PackedColumnSpan.checkObstruction columns target (BitVec.ofNat rows.length dual.toNat) = true
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact (PackedColumnSpan.checkObstruction_correct _ _ _).mpr (PackedColumnSpan.findObstruction_sound certificate)

theorem findDegreeBlockObstruction_isSome (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    (findDegreeBlockObstruction b cutoff).isSome = true ↔ ¬ canonicalClassAbove b cutoff := by
  let rows := degreeBlockRows b cutoff
  let target := degreeBlockTarget b rows
  let columns := degreeBlockColumns b cutoff rows
  have decision := canonicalClassAboveByDegreeBlock_correct b knot cutoff
  rw [canonicalClassAboveByDegreeBlock,containsWhenNeeded_eq] at decision
  change (if target == 0 then none else (PackedColumnSpan.findObstruction columns target).map BitVec.toNat).isSome =
    true ↔ ¬ canonicalClassAbove b cutoff
  by_cases zero : target = 0
  · have eq := beq_iff_eq.mpr zero
    have above : canonicalClassAbove b cutoff := decision.mp (by
      change PackedColumnSpan.contains columns target = true
      simp [PackedColumnSpan.contains,zero])
    simp only [eq,ite_true,Option.isSome_none,Bool.false_eq_true,above,not_true]
  · have eq := beq_eq_false_iff_ne.mpr zero
    simp only [eq,Bool.false_eq_true,ite_false,Option.isSome_map,PackedColumnSpan.findObstruction_isSome]
    constructor
    · intro no above
      have hit : PackedColumnSpan.contains columns target = true := decision.mpr above
      simp [hit] at no
    · intro no
      cases result : PackedColumnSpan.contains columns target
      · rfl
      · exact (no (decision.mp result)).elim

theorem exists_counterexample_of_checkDegreeBlockZeroObstruction {b : Braid} (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) {mask : Nat}
    (accepted : checkDegreeBlockObstruction b 0 mask = true) :
    ∃ c : Braid, IsKnot c ∧ jonesCoefficient c = oneCoefficient ∧ ¬ IsUnknot c := by
  refine ⟨b,knot,unit,fun trivial => checkDegreeBlockObstruction_sound b knot 0 accepted ?_⟩
  exact (canonicalClassAbove_of_isUnknot trivial 0).mpr (Int.le_refl _)

/-- Verify a boundary below the cutoff by xoring the listed source columns. -/
def checkDegreeBlockBoundary (b : Braid) (cutoff : Int) (indices : List Nat) : Bool :=
  let rows := degreeBlockRows b cutoff
  let table := rowsByResolution (indexedRows rows)
  let sources := degreeBlockSources b cutoff
  PackedColumnSpan.checkCombinationOf (fun i => sources[i]?.map (sparseMonomialColumn table))
    (degreeBlockTarget b rows) indices

private theorem checkDegreeBlockBoundary_eq_full (b : Braid) (cutoff : Int) (indices : List Nat) :
    checkDegreeBlockBoundary b cutoff indices =
      PackedColumnSpan.checkCombination (degreeBlockColumns b cutoff (degreeBlockRows b cutoff))
        (degreeBlockTarget b (degreeBlockRows b cutoff)) indices := by
  simp only [checkDegreeBlockBoundary,degreeBlockColumns,PackedColumnSpan.checkCombination,List.getElem?_map]

theorem exists_degreeBlockBoundary_iff (b : Braid) (knot : IsKnot b) (cutoff : Int) :
    (∃ indices, checkDegreeBlockBoundary b cutoff indices = true) ↔ canonicalClassAbove b cutoff := by
  have decision := canonicalClassAboveByDegreeBlock_correct b knot cutoff
  rw [canonicalClassAboveByDegreeBlock,containsWhenNeeded_eq,PackedColumnSpan.contains_correct] at decision
  simp only [checkDegreeBlockBoundary_eq_full]
  exact (Iff.intro
    (fun ⟨_,verified⟩ => PackedColumnSpan.checkCombination_sound verified)
    PackedColumnSpan.checkCombination_complete).trans decision

theorem exists_counterexample_of_checkDegreeBlockPositiveBoundary {b : Braid} (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) {indices : List Nat}
    (accepted : checkDegreeBlockBoundary b 1 indices = true) :
    ∃ c : Braid, IsKnot c ∧ jonesCoefficient c = oneCoefficient ∧ ¬ IsUnknot c := by
  have above := (exists_degreeBlockBoundary_iff b knot 1).mp ⟨indices,accepted⟩
  refine ⟨b,knot,unit,fun trivial => ?_⟩
  have impossible := (canonicalClassAbove_of_isUnknot trivial 1).mp above
  omega

/-- A cutoff test for nonzero canonical level, with no ordinary rank restriction. -/
def checkJonesCounterexampleByPackedBoundary (b : Braid) : Bool :=
  (ClosurePermutation.cycleCount (b.word.map Crossing.index) == 1) &&
    CoefficientSupport.checkUnitJones b &&
    (!canonicalClassAboveByDegreeBlock b 0 || canonicalClassAboveByDegreeBlock b 1)

theorem checkJonesCounterexampleByPackedBoundary_eq_true_iff (b : Braid) :
    checkJonesCounterexampleByPackedBoundary b = true ↔
      IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧
        ¬(canonicalClassAbove b 0 ∧ ¬canonicalClassAbove b 1) := by
  have level (knot : IsKnot b) : (!canonicalClassAboveByDegreeBlock b 0 || canonicalClassAboveByDegreeBlock b 1) = true ↔
      ¬(canonicalClassAbove b 0 ∧ ¬canonicalClassAbove b 1) := by
    rw [canonicalClassAboveByDegreeBlock_eq_local b knot 0, canonicalClassAboveByDegreeBlock_eq_local b knot 1]
    have correct₀ := canonicalClassAboveByLocalBoundaries_correct b 0
    have correct₁ := canonicalClassAboveByLocalBoundaries_correct b 1
    cases h₀ : canonicalClassAboveByLocalBoundaries b 0 <;>
      cases h₁ : canonicalClassAboveByLocalBoundaries b 1 <;> simp_all
  have closure : ClosurePermutation.cycleCount (b.word.map Crossing.index) = 1 ↔ IsKnot b := by
    rw [IsKnot,ClosurePermutation.componentCount_eq_cycleCount b.word]
  simp only [checkJonesCounterexampleByPackedBoundary,Bool.and_eq_true,beq_iff_eq,
    CoefficientSupport.checkUnitJones_eq_true_iff,and_assoc,closure]
  exact ⟨fun ⟨knot,unit,h⟩ => ⟨knot,unit,(level knot).mp h⟩,
    fun ⟨knot,unit,h⟩ => ⟨knot,unit,(level knot).mpr h⟩⟩

theorem exists_counterexample_of_checkJonesCounterexampleByPackedBoundary {b : Braid}
    (hit : checkJonesCounterexampleByPackedBoundary b = true) :
    ∃ c : Braid, IsKnot c ∧ jonesCoefficient c = oneCoefficient ∧ ¬ IsUnknot c := by
  obtain ⟨knot,unit,nonzero⟩ := (checkJonesCounterexampleByPackedBoundary_eq_true_iff b).mp hit
  refine ⟨b,knot,unit,fun trivial => nonzero ⟨(canonicalClassAbove_of_isUnknot trivial 0).mpr (Int.le_refl _),?_⟩⟩
  intro above
  have invalid := (canonicalClassAbove_of_isUnknot trivial 1).mp above
  omega

theorem checkJonesCounterexampleByPackedBoundary_markov {a b : Braid} (move : MarkovEquivalent a b) :
    checkJonesCounterexampleByPackedBoundary a = checkJonesCounterexampleByPackedBoundary b := by
  apply Bool.eq_iff_iff.mpr
  change checkJonesCounterexampleByPackedBoundary a = true ↔ checkJonesCounterexampleByPackedBoundary b = true
  rw [checkJonesCounterexampleByPackedBoundary_eq_true_iff,checkJonesCounterexampleByPackedBoundary_eq_true_iff]
  by_cases knot : IsKnot a
  · have targetKnot := (isKnot_markov move).mp knot
    rw [jonesCoefficient_markov move,canonicalClassAbove_markov move knot 0,canonicalClassAbove_markov move knot 1]
    simp [knot,targetKnot]
  · have targetNotKnot : ¬ IsKnot b := fun target => knot ((isKnot_markov move).mpr target)
    simp [knot,targetNotKnot]


end Jones.Khovanov.Reduction
