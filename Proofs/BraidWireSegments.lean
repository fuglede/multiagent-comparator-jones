import Proofs.BracketWireProjection
import Init.Data.List.Nat.Basic

/-! A braid column is a cyclic row interval cut just before each output
port. The cuts give the wire components directly. -/

namespace Jones.PortBracket

open ComponentGraph ResolutionComponents

private def touches (j : Nat) (c : Jones.Crossing n) : Bool :=
  j == c.index.val || j == c.index.val+1

private def cutRows (w : BraidWord n) (j : Nat) : List Nat :=
  ((w.zipIdx 1).filter (fun (c,_) => touches j c)).map Prod.snd

private theorem mem_cutRows (w : BraidWord n) (j r : Nat) :
    r+1 ∈ cutRows w j ↔ ∃ c, w[r]? = some c ∧ touches j c = true := by
  simp only [cutRows, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨c,k⟩,⟨atRow,hit⟩,rfl⟩
    exact ⟨c,List.mk_add_mem_zipIdx_iff_getElem?.mp (by simpa [Nat.add_comm] using atRow),hit⟩
  · rintro ⟨c,atRow,hit⟩
    exact ⟨(c,r+1),⟨by simpa [Nat.add_comm] using
      (List.mk_add_mem_zipIdx_iff_getElem? (k := 1)).mpr atRow,hit⟩,rfl⟩

private theorem cutRows_bounds (w : BraidWord n) (j : Nat) {r : Nat} (h : r ∈ cutRows w j) :
    0 < r ∧ r ≤ w.length := by
  obtain ⟨⟨c,i⟩,hm,rfl⟩ := List.mem_map.mp h
  have atRow := (List.mem_filter.mp hm).1
  have lo := List.le_snd_of_mem_zipIdx atRow
  have hi := List.snd_lt_add_of_mem_zipIdx atRow
  exact ⟨by omega,by omega⟩

private theorem cutRows_nodup (w : BraidWord n) (j : Nat) : (cutRows w j).Nodup := by
  have sub := (List.filter_sublist (p := fun (c,_) => touches j c) (l := w.zipIdx 1)).map Prod.snd
  apply sub.nodup
  rw [List.zipIdx_map_snd]
  exact List.nodup_range' ..

private def retained (cuts : List Nat) : List Nat :=
  if cuts.isEmpty then [0] else cuts

private def last (cuts : List Nat) : Nat := cuts.max?.getD 0

private def atMost (cuts : List Nat) (r : Nat) : List Nat := cuts.filter (fun k => k ≤ r)

private def representative (cuts : List Nat) (r : Nat) : Nat := (atMost cuts r).max?.getD (last cuts)

private theorem last_retained (cuts : List Nat) : last cuts ∈ retained cuts := by
  cases h : cuts.max? with
  | none => have empty := List.max?_eq_none_iff.mp h; simp [last,retained,empty]
  | some k =>
    have mem := List.max?_mem h
    cases cuts with
    | nil => simp at h
    | cons a rest => simpa [retained,last,h] using mem

private theorem cut_retained {cuts : List Nat} {r : Nat} (h : r ∈ cuts) : r ∈ retained cuts := by
  cases cuts with
  | nil => simp at h
  | cons _ _ => exact h

private theorem max_bound (cuts : List Nat) (m : Nat) (h : ∀ r ∈ cuts, r ≤ m) : last cuts ≤ m := by
  cases found : cuts.max? with
  | none => simp [last,found]
  | some k => simpa [last,found] using h k (List.max?_mem found)

private theorem representative_retained (cuts : List Nat) (r : Nat) : representative cuts r ∈ retained cuts := by
  cases h : (atMost cuts r).max? with
  | none => simpa [representative,h] using last_retained cuts
  | some k =>
    have mem := (List.mem_filter.mp (List.max?_mem h)).1
    simpa [representative,h] using cut_retained mem

private theorem representative_fixed (cuts : List Nat) (r : Nat) (h : r ∈ retained cuts) :
    representative cuts r = r := by
  cases cuts with
  | nil => have eq : r = 0 := List.mem_singleton.mp h; subst r; rfl
  | cons a tail =>
    have eq : (atMost (a::tail) r).max? = some r := List.max?_eq_some_iff.mpr
      ⟨List.mem_filter.mpr ⟨h,by simp⟩,fun k hk => of_decide_eq_true (List.mem_filter.mp hk).2⟩
    simp [representative,eq]

private theorem representative_succ (cuts : List Nat) (r : Nat) (absent : r+1 ∉ cuts) :
    representative cuts (r+1) = representative cuts r := by
  have filt : atMost cuts (r+1) = atMost cuts r := by
    apply List.filter_congr
    intro k hk
    have h : k ≠ r+1 := fun eq => absent (eq ▸ hk)
    have same : k ≤ r+1 ↔ k ≤ r := by omega
    simp [same]
  simp only [representative,filt]

private theorem representative_zero (cuts : List Nat) (positive : ∀ k ∈ cuts, 0 < k) :
    representative cuts 0 = last cuts := by
  have empty : atMost cuts 0 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have h := positive k hk
    simp [show ¬ k ≤ 0 by omega]
  simp [representative,empty]

private theorem representative_final (cuts : List Nat) (m : Nat) (bound : ∀ k ∈ cuts, k ≤ m) :
    representative cuts m = last cuts := by
  have all : atMost cuts m = cuts := List.filter_eq_self.mpr fun k hk => decide_eq_true (bound k hk)
  cases found : cuts.max? <;> simp [representative,all,last,found]

private theorem straightEdge (b : Braid) (i j : Nat) (below : i < b.word.length) (col : j ≤ b.gaps)
    (absent : i+1 ∉ cutRows b.word j) : ((i,j),(i+1,j)) ∈ (braidDiagram b).wires := by
  have atRow := List.getElem?_eq_getElem below
  have neg : touches j b.word[i] = false := by
    cases hit : touches j b.word[i] with
    | false => rfl
    | true => exact (absent ((mem_cutRows ..).mpr ⟨_,atRow,hit⟩)).elim
  have ne : j ≠ b.word[i].index.val ∧ j ≠ b.word[i].index.val+1 := by
    simpa [touches, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using neg
  exact (mem_braidDiagram_wires ..).mpr (.inl ⟨i,j,_,atRow,col,ne.1,ne.2,rfl⟩)

private theorem straightPath (b : Braid) (j : Nat) (col : j ≤ b.gaps) (p q : Nat)
    (le : p ≤ q) (bound : q ≤ b.word.length)
    (uncut : ∀ i, p ≤ i → i < q → i+1 ∉ cutRows b.word j) :
    Connected (braidDiagram b).wires (p,j) (q,j) := by
  induction q with
  | zero =>
    have eq : p = 0 := by omega
    rw [eq]
    exact .refl _
  | succ q ih =>
    by_cases same : p = q+1
    · subst p; exact .refl _
    · have h : p ≤ q := by omega
      exact (ih h (by omega) (fun i a b => uncut i a (by omega))).trans
        (.edge (straightEdge b q j (by omega) col (uncut q h (Nat.lt_succ_self _))))

private theorem representative_path (b : Braid) (r j : Nat) (row : r ≤ b.word.length) (col : j ≤ b.gaps) :
    Connected (braidDiagram b).wires (r,j) (representative (cutRows b.word j) r,j) := by
  let cuts := cutRows b.word j
  unfold representative
  cases found : (atMost cuts r).max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp found
    have head : Connected (braidDiagram b).wires (0,j) (r,j) := by
      apply straightPath b j col 0 r (Nat.zero_le _) row
      intro i _ hi hit
      have mem : i+1 ∈ atMost cuts r := List.mem_filter.mpr ⟨hit,by simp; omega⟩
      simp [empty] at mem
    have tail : Connected (braidDiagram b).wires (last cuts,j) (b.word.length,j) := by
      apply straightPath b j col _ _ (max_bound _ _ (fun k hk => (cutRows_bounds b.word j hk).2)) (Nat.le_refl _)
      intro i lo _ hit
      have bound := List.le_max?_getD_of_mem (k := 0) hit
      change i+1 ≤ last cuts at bound
      change last cuts ≤ i at lo
      omega
    have join : Connected (braidDiagram b).wires (b.word.length,j) (0,j) :=
      .edge ((mem_braidDiagram_wires ..).mpr (.inr ⟨j,col,rfl⟩))
    exact head.symm.trans (join.symm.trans tail.symm)
  | some k =>
    have max := List.max?_eq_some_iff.mp found
    have le : k ≤ r := of_decide_eq_true (List.mem_filter.mp max.1).2
    apply Connected.symm
    apply straightPath b j col k r le row
    intro i lo hi hit
    have bound := max.2 (i+1) (List.mem_filter.mpr ⟨hit,by simp; omega⟩)
    omega

private def segmentVertices (b : Braid) : List Vertex :=
  (List.range (b.gaps+1)).flatMap fun j => (retained (cutRows b.word j)).map fun r => (r,j)

private def segmentLabel (b : Braid) (v : Vertex) : Vertex :=
  (representative (cutRows b.word v.2) v.1,v.2)

/-- Compress each cyclic column at the rows immediately below its crossings. -/
def segmentBraid (b : Braid) : Diagram :=
  ⟨segmentVertices b,[],(braidDiagram b).crossings.map (Crossing.map (segmentLabel b))⟩

private theorem segmentVertices_nodup (b : Braid) : (segmentVertices b).Nodup := by
  unfold segmentVertices
  generalize hs : List.range (b.gaps+1) = cols
  have hd : cols.Nodup := hs ▸ List.nodup_range
  clear hs
  induction cols with
  | nil => simp
  | cons j tail ih =>
    rw [List.nodup_cons] at hd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_,ih hd.2,?_⟩
    · have hn := cutRows_nodup b.word j
      apply List.pairwise_map.mpr
      have hret : (retained (cutRows b.word j)).Nodup := by
        unfold retained
        split <;> simp_all
      exact hret.imp (fun ne eq => ne (congrArg Prod.fst eq))
    · intro a ha z hz same
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j',hj',hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      have eq : j' = j := (congrArg Prod.snd same).symm
      exact hd.1 (eq ▸ hj')

private theorem segmentLabel_mem (b : Braid) (v : Vertex) (j : v.2 ≤ b.gaps) :
    segmentLabel b v ∈ segmentVertices b := by
  exact List.mem_flatMap.mpr ⟨v.2,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨_,representative_retained _ _,rfl⟩⟩

private theorem segment_projection (b : Braid) : WireProjection (braidDiagram b) (segmentBraid b) (segmentLabel b) := by
  refine ⟨(fun v hv => segmentLabel_mem b v (mem_closedVertices.mp hv).2),?_,?_,?_,?_,rfl⟩
  · intro v hv
    obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    have col : j ≤ b.gaps := by have := List.mem_range.mp hj; omega
    have row : r ≤ b.word.length := by
      unfold retained at hr
      split at hr
      · have := List.mem_singleton.mp hr; omega
      · exact (cutRows_bounds b.word j hr).2
    exact ⟨(r,j),mem_closedVertices.mpr ⟨row,col⟩,by simp [segmentLabel, representative_fixed _ _ hr]⟩
  · rintro ⟨r,j⟩ hv ⟨s,k⟩ hw same
    have v := mem_closedVertices.mp hv
    have w := mem_closedVertices.mp hw
    have left := representative_path b r j v.1 v.2
    have right := representative_path b s k w.1 w.2
    change (representative (cutRows b.word j) r,j) = (representative (cutRows b.word k) s,k) at same
    exact left.trans (same.symm ▸ right.symm)
  · intro e he
    rcases (mem_braidDiagram_wires ..).mp he with step | close
    · obtain ⟨i,j,c,atRow,col,ne,ne',rfl⟩ := step
      have absent : i+1 ∉ cutRows b.word j := by
        intro h
        obtain ⟨z,hz,hit⟩ := (mem_cutRows ..).mp h
        rw [atRow] at hz
        cases hz
        simp [touches,ne,ne'] at hit
      rw [show segmentLabel b (i+1,j) = segmentLabel b (i,j) by
        simp [segmentLabel, representative_succ _ _ absent]]
      exact .refl _
    · obtain ⟨j,col,rfl⟩ := close
      have pos : ∀ k ∈ cutRows b.word j, 0 < k := fun k h => (cutRows_bounds b.word j h).1
      have bound : ∀ k ∈ cutRows b.word j, k ≤ b.word.length := fun k h => (cutRows_bounds b.word j h).2
      rw [show segmentLabel b (b.word.length,j) = segmentLabel b (0,j) by
        simp [segmentLabel, representative_zero _ pos, representative_final _ _ bound]]
      exact .refl _
  · intro _ h
    simp [segmentBraid] at h

theorem segmentBraid_valid (b : Braid) : (segmentBraid b).Valid := by
  refine ⟨segmentVertices_nodup b,rfl,?_⟩
  intro c hc v hv
  obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hc
  change v ∈ old.ports.map (segmentLabel b) at hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact (segment_projection b).maps _ ((braidDiagram_valid b).ports old ho hx)

theorem segmentBraid_bracket (b : Braid) : (braidDiagram b).bracket = (segmentBraid b).bracket :=
  (segment_projection b).bracket_eq (braidDiagram_valid b) (segmentBraid_valid b)

private def cutTable (b : Braid) : Array (List Nat) :=
  Array.ofFn (fun j : Fin (b.gaps+1) => cutRows b.word j)

private def tableLabel (table : Array (List Nat)) (v : Vertex) : Vertex :=
  (representative (table[v.2]?.getD []) v.1,v.2)

/-- Compute the column cuts once and reuse them when naming the ports. -/
def segmentBraidCached (b : Braid) : Diagram :=
  let table := cutTable b
  ⟨segmentVertices b,[],(braidDiagram b).crossings.map (Crossing.map (tableLabel table))⟩

theorem segmentBraidCached_eq (b : Braid) : segmentBraidCached b = segmentBraid b := by
  have onPort (v : Vertex) (hv : v ∈ (braidDiagram b).vertices) : tableLabel (cutTable b) v = segmentLabel b v := by
    have col : v.2 < (cutTable b).size := by
      simpa [cutTable] using Nat.lt_succ_of_le (mem_closedVertices.mp hv).2
    unfold tableLabel segmentLabel
    rw [Array.getElem?_eq_getElem col]
    simp only [cutTable, Array.getElem_ofFn, Option.getD_some]
  dsimp only [segmentBraidCached,segmentBraid]
  congr 1
  apply List.map_congr_left
  intro c hc
  have all := (braidDiagram_valid b).ports c hc
  simp [Crossing.map, onPort c.topLeft (all (by simp [Crossing.ports])),
    onPort c.topRight (all (by simp [Crossing.ports])),
    onPort c.bottomLeft (all (by simp [Crossing.ports])),
    onPort c.bottomRight (all (by simp [Crossing.ports]))]

theorem segmentBraidCached_bracket (b : Braid) : (braidDiagram b).bracket = (segmentBraidCached b).bracket := by
  rw [segmentBraidCached_eq]
  exact segmentBraid_bracket b

theorem segmentBraidCached_valid (b : Braid) : (segmentBraidCached b).Valid :=
  segmentBraidCached_eq b ▸ segmentBraid_valid b

end Jones.PortBracket
