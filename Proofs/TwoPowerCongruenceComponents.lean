import Proofs.ComponentGraph
import Proofs.TwoPowerCongruenceTwoColumns

/-! The bipartite graph of the nonzero matrix entries separates the
congruence system into independent blocks. Only blocks meeting a
nonzero target need to be solved. -/

namespace Jones.Khovanov.TwoPowerCongruence

open ComponentGraph (Components Connected)

private def rowVertex (i : Fin r) : Vertex := (0, i.val)

private def columnVertex (s : Fin c) : Vertex := (1, s.val)

private def supportVertices (r c : Nat) : List Vertex :=
  (List.finRange r).map rowVertex ++ (List.finRange c).map columnVertex

/-- Edges record exactly the nonzero entries of the matrix. The first
coordinate distinguishes rows from columns. -/
def supportEdges (a : Fin r → Fin c → Int) : List Edge :=
  let columns := List.finRange c
  (List.finRange r).flatMap fun i =>
    (columns.filter fun s => a i s != 0).map fun s => (rowVertex i, columnVertex s)

/-- The vertex blocks of the matrix support graph. -/
def supportBlocks (a : Fin r → Fin c → Int) : Components :=
  (supportEdges a).foldl joinComponents (ComponentGraph.singletons (supportVertices r c))

private theorem rowVertex_mem (i : Fin r) (c : Nat) : rowVertex i ∈ supportVertices r c :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))

private theorem columnVertex_mem (s : Fin c) (r : Nat) : columnVertex s ∈ supportVertices r c :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange s))

private theorem supportVertices_nodup (r c : Nat) : (supportVertices r c).Nodup := by
  rw [supportVertices,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · exact (List.nodup_finRange r).map rowVertex (fun i j ne eq => ne (Fin.ext (congrArg Prod.snd eq)))
  · exact (List.nodup_finRange c).map columnVertex (fun s t ne eq => ne (Fin.ext (congrArg Prod.snd eq)))
  · intro x hx y hy same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hy
    exact Nat.zero_ne_one (congrArg Prod.fst same)

private theorem supportEdges_mem {a : Fin r → Fin c → Int} {i : Fin r} {s : Fin c}
    (nonzero : a i s ≠ 0) : (rowVertex i, columnVertex s) ∈ supportEdges a := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨List.mem_finRange s,by simpa using nonzero⟩,rfl⟩⟩

theorem supportEdge_of_nonzero {a : Fin r → Fin c → Int} {i : Fin r} {s : Fin c}
    (nonzero : a i s ≠ 0) : ((0,i.val),(1,s.val)) ∈ supportEdges a :=
  supportEdges_mem nonzero

private theorem supportEdges_valid (a : Fin r → Fin c → Int) (edge : Edge) (h : edge ∈ supportEdges a) :
    edge.1 ∈ supportVertices r c ∧ edge.2 ∈ supportVertices r c := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hi
  exact ⟨rowVertex_mem i c,columnVertex_mem s r⟩

private theorem flatten_supportBlocks (a : Fin r → Fin c → Int) :
    (supportBlocks a).flatten.Perm (supportVertices r c) := by
  simpa only [supportBlocks,ComponentGraph.flatten_singletons] using
    ComponentGraph.fold_flatten_perm (supportEdges a) (ComponentGraph.singletons (supportVertices r c))

private theorem supportBlocks_disjoint (a : Fin r → Fin c → Int) : (supportBlocks a).flatten.Nodup :=
  (flatten_supportBlocks a).nodup_iff.mpr (supportVertices_nodup r c)

private theorem vertex_block (a : Fin r → Fin c → Int) {v : Vertex} (mem : v ∈ supportVertices r c) :
    ∃ B ∈ supportBlocks a, v ∈ B :=
  List.mem_flatten.mp ((flatten_supportBlocks a).mem_iff.mpr mem)

private theorem column_in_row_block (a : Fin r → Fin c → Int) {B : List Vertex}
    (block : B ∈ supportBlocks a) {i : Fin r} {s : Fin c} (row : rowVertex i ∈ B)
    (nonzero : a i s ≠ 0) : columnVertex s ∈ B := by
  obtain ⟨C,cBlock,cRow,cCol⟩ := (ComponentGraph.together_fold_iff_connected
      (supportEdges a) (supportVertices r c) (supportVertices_nodup r c)
      (supportEdges_valid a) (rowVertex_mem i c)).mpr
    (Connected.edge (supportEdges_mem nonzero))
  exact ComponentGraph.component_eq_of_mem (supportBlocks a) (supportBlocks_disjoint a)
    cBlock block cRow row ▸ cCol

/-- Rows of a support block, in their original order. -/
def blockRows (r : Nat) (B : List Vertex) : List (Fin r) :=
  (List.finRange r).filter fun i => B.contains (rowVertex i)

/-- Columns of a support block, in their original order. -/
def blockColumns (c : Nat) (B : List Vertex) : List (Fin c) :=
  (List.finRange c).filter fun s => B.contains (columnVertex s)

private theorem blockRows_mem {B : List Vertex} {i : Fin r} : i ∈ blockRows r B ↔ rowVertex i ∈ B := by
  simp [blockRows,List.contains_eq_mem]

private theorem blockColumns_mem {B : List Vertex} {s : Fin c} :
    s ∈ blockColumns c B ↔ columnVertex s ∈ B := by
  simp [blockColumns,List.contains_eq_mem]

theorem connected_columns_in_supportBlock (a : Fin r → Fin c → Int) {s t : Fin c}
    (path : Connected (supportEdges a) (1,s.val) (1,t.val)) :
    ∃ B ∈ supportBlocks a, s ∈ blockColumns c B ∧ t ∈ blockColumns c B := by
  obtain ⟨B,hB,hs,ht⟩ := (ComponentGraph.together_fold_iff_connected
    (supportEdges a) (supportVertices r c) (supportVertices_nodup r c)
    (supportEdges_valid a) (columnVertex_mem s r)).mpr path
  exact ⟨B,hB,blockColumns_mem.mpr hs,blockColumns_mem.mpr ht⟩

private def coordinate (xs : List α) (i : Fin xs.length) : α := xs[i.val]

private theorem coordinate_present (xs : List α) (i : Fin xs.length) : coordinate xs i ∈ xs :=
  List.getElem_mem i.isLt

private theorem coordinate_exists (xs : List α) {v : α} (member : v ∈ xs) :
    ∃ i, coordinate xs i = v := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp member
  exact ⟨⟨i,hi⟩,eq⟩

/-- Compressed matrix of a support component. -/
def blockMatrix (a : Fin r → Fin c → Int) (B : List Vertex) :
    Fin (blockRows r B).length → Fin (blockColumns c B).length → Int :=
  let rs := (blockRows r B).toArray
  let cs := (blockColumns c B).toArray
  fun i s => a (rs[i.val]'(by simp [rs])) (cs[s.val]'(by simp [cs]))

/-- Target vector of a support component. -/
def blockTarget (b : Fin r → Int) (B : List Vertex) : Fin (blockRows r B).length → Int :=
  let rs := (blockRows r B).toArray
  fun i => b (rs[i.val]'(by simp [rs]))

private theorem blockMatrix_apply (a : Fin r → Fin c → Int) (B : List Vertex)
    (i : Fin (blockRows r B).length) (s : Fin (blockColumns c B).length) :
    blockMatrix a B i s = a (coordinate (blockRows r B) i) (coordinate (blockColumns c B) s) := by
  simp [blockMatrix,coordinate]

private theorem blockTarget_apply (b : Fin r → Int) (B : List Vertex) (i : Fin (blockRows r B).length) :
    blockTarget b B i = b (coordinate (blockRows r B) i) := by
  simp [blockTarget,coordinate]

/-- Components that contain a row with a nonzero right-hand side. -/
def activeSupportBlocks (a : Fin r → Fin c → Int) (b : Fin r → Int) : Components :=
  (supportBlocks a).filter fun B => (blockRows r B).any (fun i => b i != 0)

private theorem activeSupportBlocks_mem (a : Fin r → Fin c → Int) (b : Fin r → Int) (B : List Vertex) :
    B ∈ activeSupportBlocks a b ↔ B ∈ supportBlocks a ∧ ∃ i, rowVertex i ∈ B ∧ b i ≠ 0 := by
  simp only [activeSupportBlocks,List.mem_filter,List.any_eq_true,blockRows_mem,bne_iff_ne]

private theorem block_dot_eq (a : Fin r → Fin c → Int) {B : List Vertex}
    (block : B ∈ supportBlocks a) (i : Fin (blockRows r B).length) (x : Fin c → Int) :
    dot (List.finRange (blockColumns c B).length) (blockMatrix a B i)
      (fun s => x (coordinate (blockColumns c B) s)) =
      dot (List.finRange c) (a (coordinate (blockRows r B) i)) x := by
  let row := coordinate (blockRows r B) i
  have rowMem := blockRows_mem.mp (coordinate_present (blockRows r B) i)
  unfold dot
  simp only [blockMatrix_apply]
  change ((List.ofFn id).map fun s : Fin (blockColumns c B).length =>
    a row (coordinate (blockColumns c B) s) * x (coordinate (blockColumns c B) s)).sum = _
  rw [List.map_ofFn]
  change (List.ofFn ((fun s => a row s * x s) ∘ coordinate (blockColumns c B))).sum = _
  rw [← List.map_ofFn]
  change (((List.ofFn fun s : Fin (blockColumns c B).length => (blockColumns c B)[s.val]).map
    fun t => a row t * x t).sum) = _
  rw [List.ofFn_getElem]
  have sum_filter (ls : List (Fin c)) :
      ((ls.filter fun s => B.contains (columnVertex s)).map fun s => a row s * x s).sum =
        (ls.map fun s => a row s * x s).sum := by
    induction ls with
    | nil => rfl
    | cons s ls ih =>
      have zeroEntry : s ∉ blockColumns c B → a row s = 0 := fun absent =>
        Classical.byContradiction (fun h => absent (blockColumns_mem.mpr (column_in_row_block a block rowMem h)))
      simp only [List.contains_eq_mem] at ih ⊢
      by_cases inside : columnVertex s ∈ B
      · simp [inside,ih]
      · simp [inside,ih,zeroEntry (fun hs => inside (blockColumns_mem.mp hs))]
  exact sum_filter (List.finRange c)

private theorem zero_dot_of_zero_row {a : Fin r → Fin c → Int} {i : Fin r} {x : Fin c → Int}
    (zeroRow : ∀ s, a i s * x s = 0) : dot (List.finRange c) (a i) x = 0 := by
  unfold dot
  simp only [zeroRow,List.map_const',List.sum_replicate_int,Int.mul_zero]

/-- A modulus is soluble exactly when it is soluble on each block
containing a nonzero target. -/
theorem soluble_iff_activeSupportBlocks (a : Fin r → Fin c → Int) (b : Fin r → Int) (j : Nat) :
    Soluble j (List.finRange r) a b ↔
      ∀ B ∈ activeSupportBlocks a b, Soluble j (List.finRange (blockRows r B).length) (blockMatrix a B) (blockTarget b B) := by
  constructor
  · rintro ⟨x,sol⟩ B active
    have block := ((activeSupportBlocks_mem a b B).mp active).1
    refine ⟨fun s => x (coordinate (blockColumns c B) s),fun i _ => ?_⟩
    rw [block_dot_eq a block i x,blockTarget_apply]
    exact sol _ (List.mem_finRange _)
  · intro soluble
    classical
    let blockOf (s : Fin c) := Classical.choose (vertex_block a (columnVertex_mem s r))
    have attached (s : Fin c) : blockOf s ∈ supportBlocks a ∧ columnVertex s ∈ blockOf s :=
      Classical.choose_spec (vertex_block a (columnVertex_mem s r))
    let witness (B : List Vertex) (active : B ∈ activeSupportBlocks a b) :=
      Classical.choose (soluble B active)
    let x (s : Fin c) : Int :=
      if active : blockOf s ∈ activeSupportBlocks a b then
        (witness (blockOf s) active)
          ⟨(blockColumns c (blockOf s)).idxOf s,
            List.idxOf_lt_length_of_mem (blockColumns_mem.mpr (attached s).2)⟩
      else 0
    have readAt (s : Fin c) (B : List Vertex) (eq : blockOf s = B)
        (active : B ∈ activeSupportBlocks a b) (member : s ∈ blockColumns c B) :
        x s = witness B active ⟨(blockColumns c B).idxOf s,List.idxOf_lt_length_of_mem member⟩ := by
      subst B
      simp only [x,dite_eq_left active]
    refine ⟨x,fun i _ => ?_⟩
    obtain ⟨B,block,rowMem⟩ := vertex_block a (rowVertex_mem i c)
    have owner (s : Fin c) (inBlock : s ∈ blockColumns c B) : blockOf s = B :=
      ComponentGraph.component_eq_of_mem _ (supportBlocks_disjoint a)
        (attached s).1 block (attached s).2 (blockColumns_mem.mp inBlock)
    by_cases active : B ∈ activeSupportBlocks a b
    · obtain ⟨k,readRow⟩ := coordinate_exists (blockRows r B) (blockRows_mem.mpr rowMem)
      have readWitness (s : Fin (blockColumns c B).length) :
          x (coordinate (blockColumns c B) s) = witness B active s := by
        have eq := owner _ (coordinate_present (blockColumns c B) s)
        have nd : (blockColumns c B).Nodup := (List.nodup_finRange c).filter _
        rw [readAt _ B eq active (coordinate_present (blockColumns c B) s)]
        simp only [coordinate,nd.idxOf_getElem]
      have localSol := (Classical.choose_spec (soluble B active)) k (List.mem_finRange k)
      change (2 : Int)^j ∣ blockTarget b B k - dot _ (blockMatrix a B k) (witness B active) at localSol
      have vecEq : (fun s => x (coordinate (blockColumns c B) s)) = witness B active := funext readWitness
      rw [← vecEq,block_dot_eq a block k x,blockTarget_apply,readRow] at localSol
      exact localSol
    · have bZero : b i = 0 := by
        apply Classical.byContradiction
        intro nonzero
        exact active ((activeSupportBlocks_mem a b B).mpr ⟨block,i,rowMem,nonzero⟩)
      have allZero (s : Fin c) : a i s * x s = 0 := by
        by_cases nonzero : a i s ≠ 0
        · have eq := owner s (blockColumns_mem.mpr (column_in_row_block a block rowMem nonzero))
          simp [x,eq,active]
        · simp [show a i s = 0 from Classical.byContradiction (fun h => nonzero h)]
      rw [bZero,zero_dot_of_zero_row allZero,Int.sub_self]
      exact Int.dvd_zero _

private def minimumThreshold : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

private theorem allows_minimumThreshold (a b : Option Nat) (j : Nat) :
    Allows (minimumThreshold a b) j ↔ Allows a j ∧ Allows b j := by
  cases a <;> cases b <;> simp [minimumThreshold,Allows,Nat.le_min]

private theorem allows_thresholdList (es : List (Option Nat)) (j : Nat) :
    Allows (es.foldr minimumThreshold none) j ↔ ∀ e ∈ es, Allows e j := by
  induction es with
  | nil => simp [Allows]
  | cons e es ih =>
    rw [List.foldr_cons,allows_minimumThreshold,ih]
    simp

/-- Compute the threshold by solving only support components that
meet a nonzero right-hand side. -/
def componentThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  ((activeSupportBlocks a b).map fun B =>
    threshold _ _ (blockMatrix a B) (blockTarget b B)).foldr minimumThreshold none

theorem componentThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    componentThreshold a b = threshold r c a b := by
  apply eq_of_allows_iff
  intro j
  rw [← threshold_valid,soluble_iff_activeSupportBlocks,componentThreshold,allows_thresholdList]
  constructor
  · intro h B active
    exact (threshold_valid j ..).mpr (h _ (List.mem_map_of_mem active))
  · intro h k hk
    obtain ⟨B,active,rfl⟩ := List.mem_map.mp hk
    exact (threshold_valid j ..).mp (h B active)

/-- Compute the threshold by contracting odd pivots in each active component first. -/
def componentOddPairThreshold (a : Fin r → Fin c → Int) (b : Fin r → Int) : Option Nat :=
  ((activeSupportBlocks a b).map fun B =>
    (contractOddPairColumns (blockMatrix a B) (blockTarget b B)).threshold).foldr minimumThreshold none

theorem componentOddPairThreshold_eq_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int) :
    componentOddPairThreshold a b = threshold r c a b := by
  rw [← componentThreshold_eq_threshold a b]
  simp only [componentOddPairThreshold,componentThreshold,contractOddPairColumns_threshold]

private theorem minimum_is_operand (a b : Option Nat) :
    minimumThreshold a b = a ∨ minimumThreshold a b = b := by
  cases a <;> cases b <;> simp [minimumThreshold,Nat.min_def]
  omega

private theorem finite_minimum_mem (es : List (Option Nat)) (e : Nat)
    (h : es.foldr minimumThreshold none = some e) : some e ∈ es := by
  induction es with
  | nil => contradiction
  | cons d es ih =>
    rw [List.foldr_cons] at h
    rcases minimum_is_operand d (es.foldr minimumThreshold none) with left | right
    · exact List.mem_cons.mpr (.inl (h.symm.trans left))
    · exact List.mem_cons_of_mem _ (ih (right.symm.trans h))

/-- A finite threshold is attained by a support component that meets
a nonzero right-hand side. -/
theorem exists_activeSupportBlock_of_finite_threshold (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (e : Nat) (finite : threshold r c a b = some e) :
    ∃ B ∈ activeSupportBlocks a b, threshold _ _ (blockMatrix a B) (blockTarget b B) = some e := by
  have eq := (componentThreshold_eq_threshold a b).trans finite
  exact List.mem_map.mp (finite_minimum_mem _ e eq)

/-- Maximum number of columns in a component with nonzero target.
The result is zero if there is no such component. -/
def activeSupportColumnCount (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  ((activeSupportBlocks a b).map fun B => (blockColumns c B).length).foldr max 0

private theorem le_fold_max_of_mem (ns : List Nat) (k : Nat) (member : k ∈ ns) :
    k ≤ ns.foldr max 0 := by
  induction ns with
  | nil => simp at member
  | cons n ns ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih rest) (Nat.le_max_right ..)

/-- Number of nonzero coordinates of a finite integer vector. -/
def nonzeroCount (v : Fin n → Int) : Nat :=
  ((List.finRange n).filter fun i => v i != 0).length

/-- Sum of absolute values of the target coordinates. -/
def targetL1Norm (v : Fin n → Int) : Nat :=
  ((List.finRange n).map fun i => (v i).natAbs).sum

/-- Largest number of nonzero entries in any column. -/
def maxColumnSupport (a : Fin r → Fin c → Int) : Nat :=
  ((List.finRange c).map fun s => nonzeroCount (fun i => a i s)).foldr max 0

theorem nonzeroCount_column_le_max (a : Fin r → Fin c → Int) (s : Fin c) :
    nonzeroCount (fun i => a i s) ≤ maxColumnSupport a :=
  le_fold_max_of_mem _ _ (List.mem_map_of_mem (List.mem_finRange s))

/-- Largest number of nonzero entries in a column in an active block. -/
def activeSupportMaxColumnSupport (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  ((activeSupportBlocks a b).map fun B => maxColumnSupport (blockMatrix a B)).foldr max 0

theorem maxColumnSupport_block_le_active (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {B : List Vertex} (active : B ∈ activeSupportBlocks a b) :
    maxColumnSupport (blockMatrix a B) ≤ activeSupportMaxColumnSupport a b :=
  le_fold_max_of_mem _ _ (List.mem_map_of_mem active)

/-- Largest number of nonzero target coordinates in one support component. -/
def activeSupportTargetCount (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  ((activeSupportBlocks a b).map fun B => nonzeroCount (blockTarget b B)).foldr max 0

theorem nonzeroCount_blockTarget_le_active (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {B : List Vertex} (active : B ∈ activeSupportBlocks a b) :
    nonzeroCount (blockTarget b B) ≤ activeSupportTargetCount a b :=
  le_fold_max_of_mem _ _ (List.mem_map_of_mem active)

/-- Largest absolute target sum in a component meeting the target. -/
def activeSupportTargetWeight (a : Fin r → Fin c → Int) (b : Fin r → Int) : Nat :=
  ((activeSupportBlocks a b).map fun B => targetL1Norm (blockTarget b B)).foldr max 0

theorem targetWeight_blockTarget_le_active (a : Fin r → Fin c → Int) (b : Fin r → Int)
    {B : List Vertex} (active : B ∈ activeSupportBlocks a b) :
    targetL1Norm (blockTarget b B) ≤ activeSupportTargetWeight a b :=
  le_fold_max_of_mem _ _ (List.mem_map_of_mem active)

theorem blockTarget_unit (b : Fin r → Int) (B : List Vertex) (unitTarget : ∀ i, (b i).natAbs ≤ 1) :
    ∀ i, (blockTarget b B i).natAbs ≤ 1 := by
  intro i
  rw [blockTarget_apply]
  exact unitTarget _

theorem blockSystem_unit (a : Fin r → Fin c → Int) (b : Fin r → Int) (B : List Vertex)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1) :
    (∀ i s, (blockMatrix a B i s).natAbs ≤ 1) ∧ (∀ i, (blockTarget b B i).natAbs ≤ 1) := by
  refine ⟨fun i s => ?_,blockTarget_unit b B unitTarget⟩
  rw [blockMatrix_apply]
  exact unitMatrix _ _

/-- The finite exponent bound depends only on the largest active
block, even if the full system has many more columns. -/
theorem threshold_exponent_bound_of_active_blocks (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (bits e : Nat) (bounded : ∀ i, (b i).natAbs ≤ 2^bits ∧ ∀ s, (a i s).natAbs ≤ 2^bits)
    (finite : threshold r c a b = some e) :
    e+1 ≤ 2^(activeSupportColumnCount a b) * (bits+1) := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  have bound := threshold_exponent_bound (blockMatrix a B) (blockTarget b B) bits e (by
    intro i
    simp only [blockMatrix_apply,blockTarget_apply]
    exact ⟨(bounded _).1,fun s => (bounded _).2 _⟩) exactThreshold
  have columns : (blockColumns c B).length ≤ activeSupportColumnCount a b :=
    le_fold_max_of_mem _ _ (List.mem_map_of_mem active)
  exact Nat.le_trans bound (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) columns))

/-- If each active block has at most one column, a finite positive
threshold is witnessed by a cross difference in an attaining block. -/
theorem threshold_one_column_residual_of_active_blocks (a : Fin r → Fin c → Int)
    (b : Fin r → Int) (width : activeSupportColumnCount a b ≤ 1)
    (unitTarget : ∀ i, (b i).natAbs ≤ 1) (e : Nat) (finite : threshold r c a b = some e)
    (positive : 0 < e) :
    ∃ (i k : Fin r) (s : Fin c), b i ≠ 0 ∧
      (2 : Int)^e ∣ a i s * b k - a k s * b i ∧
      ¬ (2 : Int)^(e+1) ∣ a i s * b k - a k s * b i := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  have size := Nat.le_trans (le_fold_max_of_mem _ _ (List.mem_map_of_mem active :
    (blockColumns c B).length ∈ (activeSupportBlocks a b).map fun C => (blockColumns c C).length)) width
  have nonempty : (blockColumns c B).length ≠ 0 := by
    intro empty
    have bound := threshold_exponent_bound (blockMatrix a B) (blockTarget b B) 0 e (by
      intro i
      refine ⟨?_,fun s => ?_⟩
      · rw [blockTarget_apply]
        exact unitTarget _
      · have := s.isLt
        omega) exactThreshold
    simp [empty] at bound
    omega
  obtain ⟨i,k,s,hi,divisible,fails⟩ := threshold_one_column_residual
    (blockMatrix a B) (blockTarget b B) (by omega)
    (fun i => by rw [blockTarget_apply]; exact unitTarget _) e exactThreshold positive
  refine ⟨coordinate (blockRows r B) i,coordinate (blockRows r B) k,
    coordinate (blockColumns c B) s, ?_⟩
  simpa only [blockMatrix_apply,blockTarget_apply] using And.intro hi ⟨divisible,fails⟩

/-- The two-column obstruction can be read on the rows and columns of
an active component attaining the finite threshold. -/
theorem threshold_small_column_obstruction_of_active_blocks (a : Fin r → Fin c → Int)
    (b : Fin r → Int) (width : activeSupportColumnCount a b ≤ 2)
    (unitTarget : ∀ i, (b i).natAbs ≤ 1) (e : Nat) (finite : threshold r c a b = some e)
    (positive : 0 < e) : SmallColumnObstruction a b e := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  have size := Nat.le_trans (le_fold_max_of_mem _ _ (List.mem_map_of_mem active :
    (blockColumns c B).length ∈ (activeSupportBlocks a b).map fun C => (blockColumns c C).length)) width
  let row := coordinate (blockRows r B)
  let col := coordinate (blockColumns c B)
  have distinct (s t : Fin (blockColumns c B).length) (ne : s ≠ t) : col s ≠ col t := by
    intro same
    have nd : (blockColumns c B).Nodup := (List.nodup_finRange c).filter _
    have eq := congrArg (blockColumns c B).idxOf same
    simp only [col,coordinate,nd.idxOf_getElem] at eq
    exact ne (Fin.ext eq)
  rcases threshold_small_column_obstruction (blockMatrix a B) (blockTarget b B) size
      (fun i => by rw [blockTarget_apply]; exact unitTarget _) e exactThreshold positive with
      ⟨i,k,s,hi,nonzero,divides⟩ | ⟨i,j,k,s,t,hi,ne,nonzero,divides⟩
  · refine .inl ⟨row i,row k,col s,?_⟩
    simpa only [blockTarget_apply,blockMatrix_apply] using And.intro hi ⟨nonzero,divides⟩
  · refine .inr ⟨row i,row j,row k,col s,col t,?_,distinct s t ne,?_⟩
    · simpa only [blockTarget_apply] using hi
    · simpa only [augmentedTwoColumnMinor,blockTarget_apply,blockMatrix_apply] using
        And.intro nonzero divides

/-- If each active block has at most two sources, a finite exponent
above one is two and its attaining block contains a signed obstruction. -/
theorem threshold_two_source_pattern_of_active_blocks (a : Fin r → Fin c → Int) (b : Fin r → Int)
    (width : activeSupportColumnCount a b ≤ 2)
    (unitMatrix : ∀ i s, (a i s).natAbs ≤ 1) (unitTarget : ∀ i, (b i).natAbs ≤ 1)
    (e : Nat) (finite : threshold r c a b = some e) (atLeast : 2 ≤ e) :
    e = 2 ∧ MatrixTwoSourcePattern a b := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  have size := Nat.le_trans (le_fold_max_of_mem _ _ (List.mem_map_of_mem active :
    (blockColumns c B).length ∈ (activeSupportBlocks a b).map fun C => (blockColumns c C).length)) width
  obtain ⟨exponent,pattern⟩ := threshold_two_source_pattern_of_columns (blockMatrix a B) (blockTarget b B)
    size (fun i s => by rw [blockMatrix_apply]; exact unitMatrix _ _)
    (fun i => by rw [blockTarget_apply]; exact unitTarget _) e exactThreshold atLeast
  let rows := coordinate (blockRows r B)
  let cols := coordinate (blockColumns c B)
  have mEq : blockMatrix a B = fun i s => a (rows i) (cols s) := by
    funext i s
    exact blockMatrix_apply a B i s
  have bEq : blockTarget b B = b ∘ rows := funext (blockTarget_apply b B)
  rw [mEq,bEq] at pattern
  refine ⟨exponent,MatrixTwoSourcePattern.of_reindex a b rows cols ?_ pattern⟩
  intro s t same
  have nd : (blockColumns c B).Nodup := (List.nodup_finRange c).filter _
  have eq := congrArg (blockColumns c B).idxOf same
  simp only [cols,coordinate,nd.idxOf_getElem] at eq
  exact Fin.ext eq

/-- At exponent at least two, a row with overlapping sources lies
in a component containing a nonzero target. -/
theorem exists_connected_overlap_of_threshold_at_least_two (a : Fin r → Fin c → Int)
    (b : Fin r → Int) (e : Nat) (finite : threshold r c a b = some e) (atLeast : 2 ≤ e)
    (unitMatrix : ∀ i s, -1 ≤ a i s ∧ a i s ≤ 1) (unitTarget : ∀ i, -1 ≤ b i ∧ b i ≤ 1) :
    ∃ i j s t, s ≠ t ∧ a i s ≠ 0 ∧ a i t ≠ 0 ∧ b j ≠ 0 ∧
      Connected (supportEdges a) (0,i.val) (0,j.val) := by
  obtain ⟨B,active,exactThreshold⟩ := exists_activeSupportBlock_of_finite_threshold a b e finite
  obtain ⟨i,s,t,different,first,second⟩ := exists_overlapping_row_of_threshold_at_least_two
    (blockMatrix a B) (blockTarget b B) e exactThreshold atLeast (fun i s => by
      rw [blockMatrix_apply]
      exact unitMatrix _ _) (fun i => by rw [blockTarget_apply]; exact unitTarget _)
  let row := coordinate (blockRows r B) i
  let cols := blockColumns c B
  have rowMem := blockRows_mem.mp (coordinate_present (blockRows r B) i)
  obtain ⟨block,j,jMem,nonzero⟩ := (activeSupportBlocks_mem a b B).mp active
  have connected := (ComponentGraph.together_fold_iff_connected (supportEdges a) (supportVertices r c)
    (supportVertices_nodup r c) (supportEdges_valid a) (rowVertex_mem row c)).mp
      ⟨B,block,rowMem,jMem⟩
  refine ⟨row,j,coordinate cols s,coordinate cols t,?_,?_,?_,nonzero,connected⟩
  · intro same
    have nd : cols.Nodup := (List.nodup_finRange c).filter _
    have eq := congrArg cols.idxOf same
    simp only [coordinate,nd.idxOf_getElem] at eq
    exact different (Fin.ext eq)
  · simpa only [blockMatrix_apply] using first
  · simpa only [blockMatrix_apply] using second

end Jones.Khovanov.TwoPowerCongruence
