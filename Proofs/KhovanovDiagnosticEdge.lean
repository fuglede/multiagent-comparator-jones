import Proofs.KhovanovDiagnosticColor
import Proofs.BraidSaddleGrading

namespace Jones.Khovanov.Diagnostics

open FourTailFaces

/-- Each target index an edge leaves unchanged has exactly one source.
Every index in the correspondence is an unchanged target index. -/
structure CopyCoverage (pairs : Unchanged) (size : Nat) (changed : Nat → Prop) : Prop where
  validPair : ∀ s t, (s,t) ∈ pairs → t < size ∧ ¬changed t
  source : ∀ t, t < size → ¬changed t → ∃ s, (s,t) ∈ pairs ∧
    ∀ k, (k,t) ∈ pairs → k = s

theorem copies_pairwise_iff (pairs : Unchanged) (size : Nat) (changed : Nat → Prop)
    (coverage : CopyCoverage pairs size changed) (input output : Nat)
    (fits : ∀ k, size ≤ k → output.testBit k = false) :
    (∀ k, ¬changed k → output.testBit k = (copyLabels pairs input).testBit k) ↔
      ∀ s t, (s,t) ∈ pairs → input.testBit s = output.testBit t := by
  constructor
  · intro h s t pair
    obtain ⟨bound, kept⟩ := coverage.validPair s t pair
    obtain ⟨owner,_,unique⟩ := coverage.source t bound kept
    have lookup := copied_of_unique pairs input s t pair
      (fun i hi => (unique i hi).trans (unique s pair).symm)
    exact lookup.symm.trans (h t kept).symm
  · intro h t kept
    by_cases bound : t < size
    · obtain ⟨s,hs,unique⟩ := coverage.source t bound kept
      exact (h s t hs).symm.trans (copied_of_unique pairs input s t hs unique).symm
    · have hFalse : (copyLabels pairs input).testBit t = false := by
        apply Bool.eq_false_iff.mpr
        intro hBit
        obtain ⟨s,hs,_⟩ := (copied_from_unchanged pairs input t).mp hBit
        exact bound (coverage.validPair s t hs).1
      rw [fits t (Nat.le_of_not_gt bound), hFalse]

theorem applySaddle_merge_and_keep (pairs : Unchanged) (a b j input output size : Nat)
    (coverage : CopyCoverage pairs size (· = j))
    (fits : ∀ k, size ≤ k → output.testBit k = false) :
    output ∈ applySaddle ⟨pairs,.merge a b j⟩ input ↔
      saddleRule false (input.testBit a) (input.testBit b) (output.testBit j) (output.testBit j) = true ∧
      ∀ s t, (s,t) ∈ pairs → input.testBit s = output.testBit t := by
  have fresh (p : Nat × Nat) (hp : p ∈ pairs) : p.2 ≠ j := by
    obtain ⟨s,t⟩ := p
    exact (coverage.validPair s t hp).2
  rw [applySaddle_merge_rule _ _ _ _ _ _ fresh, copies_pairwise_iff _ _ _ coverage _ _ fits]

theorem applySaddle_split_and_keep (pairs : Unchanged) (i a b input output size : Nat)
    (distinct : a ≠ b) (coverage : CopyCoverage pairs size (fun k => k = a ∨ k = b))
    (fits : ∀ k, size ≤ k → output.testBit k = false) :
    output ∈ applySaddle ⟨pairs,.split i a b⟩ input ↔
      saddleRule true (input.testBit i) (input.testBit i) (output.testBit a) (output.testBit b) = true ∧
      ∀ s t, (s,t) ∈ pairs → input.testBit s = output.testBit t := by
  have freshA (p : Nat × Nat) (hp : p ∈ pairs) : p.2 ≠ a := by
    obtain ⟨s,t⟩ := p
    exact fun h => (coverage.validPair s t hp).2 (.inl h)
  have freshB (p : Nat × Nat) (hp : p ∈ pairs) : p.2 ≠ b := by
    obtain ⟨s,t⟩ := p
    exact fun h => (coverage.validPair s t hp).2 (.inr h)
  rw [applySaddle_split_rule _ _ _ _ _ _ distinct freshA freshB]
  have h : (∀ k, k ≠ a → k ≠ b → output.testBit k = (copyLabels pairs input).testBit k) ↔
      ∀ k, ¬ (k = a ∨ k = b) → output.testBit k = (copyLabels pairs input).testBit k := by
    simp only [not_or, and_imp]
  rw [h, copies_pairwise_iff _ _ _ coverage _ _ fits]

end Jones.Khovanov.Diagnostics


namespace Jones.Khovanov.Diagnostics

open ComponentGraph ResolutionLabelDegree

private theorem indexMem {xs : Array (List Vertex)} {c : List Vertex} (h : c ∈ xs.toList) :
    ∃ i, i < xs.size ∧ xs[i]! = c := by
  obtain ⟨i,hi,e⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp h)
  exact ⟨i,hi,(getElem!_pos xs i hi).trans e⟩

private theorem blockMem (xs : Array (List Vertex)) (i : Nat) (hi : i < xs.size) :
    xs[i]! ∈ xs.toList := by
  rw [getElem!_pos xs i hi]
  exact Array.getElem_mem_toList hi

private theorem blockEqualIndex {xs : Array (List Vertex)} (nd : xs.toList.Nodup)
    {i j : Nat} (hi : i < xs.size) (hj : j < xs.size) (e : xs[i]! = xs[j]!) : i = j := by
  rw [getElem!_pos xs i hi, getElem!_pos xs j hj] at e
  have e' : xs.toList[i]'(by simpa using hi) = xs.toList[j]'(by simpa using hj) := e
  exact nd.getElem_inj.mp e'

private theorem indexEqual_of_vertex {res : Resolution}
    (nd : res.circles.toList.flatten.Nodup) (nonempty : ∀ b ∈ res.circles.toList, b ≠ [])
    {i j : Nat} (hi : i < res.circles.size) (hj : j < res.circles.size)
    {x : Vertex} (hx : x ∈ res.circles[i]!) (hy : x ∈ res.circles[j]!) :
    i = j :=
  blockEqualIndex (blocks_nodup_of_flatten _ nd nonempty) hi hj
    (component_eq_of_mem _ nd (blockMem _ _ hi) (blockMem _ _ hj) hx hy)

namespace CoarseningCertificate

variable {fine coarse : Resolution} {pairs : Unchanged} {i k j : Nat} {a b : Vertex}
variable (cert : CoarseningCertificate fine coarse pairs i k j a b)
include cert

theorem coarse_copyCoverage
    (fineNonempty : ∀ c ∈ fine.circles.toList, c ≠ [])
    (coarseNonempty : ∀ c ∈ coarse.circles.toList, c ≠ [])
    (fineNodup : fine.circles.toList.flatten.Nodup)
    (coarseNodup : coarse.circles.toList.flatten.Nodup)
    (join : Bridge.HasSingleJoin fine.circles.toList coarse.circles.toList a b) :
    CopyCoverage pairs coarse.circles.size (· = j) := by
  refine ⟨fun s t h => ⟨((cert.unchangedPairs s t).mp h).2.1, ((cert.unchangedPairs s t).mp h).2.2.1⟩, ?_⟩
  obtain ⟨fa,hfa,fb,hfb,cj,hcj,ha,hb,distinct,hUnion,hPair,hParent,hUnchanged⟩ := join
  have sameJoined : coarse.circles[j]! = cj := by
    by_cases h : coarse.circles[j]! = cj
    · exact h
    · obtain ⟨f,_,_,one⟩ := hUnchanged _ (blockMem _ _ cert.joinedLt) h
      have ei := one _ (blockMem _ _ cert.leftLt) ((cert.joinedOwners i cert.leftLt).mpr (.inl rfl))
      have ek := one _ (blockMem _ _ cert.rightLt) ((cert.joinedOwners k cert.rightLt).mpr (.inr rfl))
      exact (cert.distinct (blockEqualIndex (blocks_nodup_of_flatten _ fineNodup fineNonempty)
        cert.leftLt cert.rightLt (ei.trans ek.symm))).elim
  intro t ht ne
  have notMerged : coarse.circles[t]! ≠ cj := fun eq =>
    ne (blockEqualIndex (blocks_nodup_of_flatten _ coarseNodup coarseNonempty) ht cert.joinedLt
      (eq.trans sameJoined.symm))
  obtain ⟨f,hf,vertices,unique⟩ := hUnchanged _ (blockMem _ _ ht) notMerged
  obtain ⟨s,hs,sEq⟩ := indexMem hf
  have good : (s,t) ∈ pairs := (cert.unchangedPairs s t).mpr
    ⟨hs,ht,ne, fun x hx => (vertices x).mpr (sEq ▸ hx)⟩
  refine ⟨s,good,?_⟩
  intro m hm
  obtain ⟨hmLt,_,_,hsub⟩ := (cert.unchangedPairs m t).mp hm
  exact blockEqualIndex (blocks_nodup_of_flatten _ fineNodup fineNonempty) hmLt hs
    ((unique _ (blockMem _ _ hmLt) hsub).trans sEq.symm)

theorem fine_copyCoverage
    (fineNonempty : ∀ c ∈ fine.circles.toList, c ≠ [])
    (coarseNonempty : ∀ c ∈ coarse.circles.toList, c ≠ [])
    (coarseNodup : coarse.circles.toList.flatten.Nodup)
    (join : Bridge.HasSingleJoin fine.circles.toList coarse.circles.toList a b) :
    CopyCoverage (pairs.map Prod.swap) fine.circles.size (fun s => s = i ∨ s = k) := by
  constructor
  · intro t s hm
    have hm' : (s,t) ∈ pairs := by
      obtain ⟨⟨u,v⟩,uv,eq⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact uv
    obtain ⟨hs,ht,neq,sub⟩ := (cert.unchangedPairs s t).mp hm'
    refine ⟨hs,fun h => neq ?_⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (fineNonempty _ (blockMem _ _ hs))
    exact indexEqual_of_vertex coarseNodup coarseNonempty ht cert.joinedLt (sub hx)
      (((cert.joinedOwners s hs).mpr h) hx)
  · intro s hs notMerged
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,parent,_⟩ := join
    obtain ⟨c,hc,sub,_⟩ := parent _ (blockMem _ _ hs)
    obtain ⟨t,ht,eq⟩ := indexMem hc
    have sub' : fine.circles[s]! ⊆ coarse.circles[t]! := eq.symm ▸ sub
    have neq : t ≠ j := fun same => notMerged ((cert.joinedOwners s hs).mp (same ▸ sub'))
    have good : (s,t) ∈ pairs := (cert.unchangedPairs s t).mpr ⟨hs,ht,neq,sub'⟩
    refine ⟨t,List.mem_map_of_mem good,?_⟩
    intro m hm
    have hm' : (s,m) ∈ pairs := by
      obtain ⟨⟨u,v⟩,uv,eq⟩ := List.mem_map.mp hm
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact uv
    obtain ⟨_,hmLt,_,hsub⟩ := (cert.unchangedPairs s m).mp hm'
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (fineNonempty _ (blockMem _ _ hs))
    exact indexEqual_of_vertex coarseNodup coarseNonempty hmLt ht (hsub hx) (sub' hx)

end CoarseningCertificate

end Jones.Khovanov.Diagnostics


namespace Jones.Khovanov.Diagnostics

open ComponentGraph ResolutionComponents ResolutionLabelDegree CutPermutation BraidFaceQuotient FourTailFaces

private theorem index_has_block (res : Resolution) {i : Nat} (hi : i < res.circles.size) :
    res.circles[i]! ∈ res.circles.toList := by
  rw [getElem!_pos res.circles i hi]
  exact Array.getElem_mem_toList hi

private theorem exists_index (res : Resolution) {c : List Vertex} (hc : c ∈ res.circles.toList) :
    ∃ i, i < res.circles.size ∧ res.circles[i]! = c := by
  obtain ⟨i,hi,e⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hc)
  exact ⟨i,hi,(getElem!_pos res.circles i hi).trans e⟩

private theorem connected_iff_mem_circle (rows : List (Fin n × Routing)) (res : Resolution)
    (blocks : res.circles.toList = closedComponents rows) {i : Nat} (hi : i < res.circles.size)
    {x : Vertex} (hx : x ∈ res.circles[i]!) (y : Vertex) :
    Connected (closedEdges rows) x y ↔ y ∈ res.circles[i]! := by
  have hblock : res.circles[i]! ∈ closedComponents rows := blocks ▸ index_has_block res hi
  have hflat := closedComponents_flatten_perm rows
  have hgrid := hflat.mem_iff.mp (List.mem_flatten.mpr ⟨res.circles[i]!,hblock,hx⟩)
  constructor
  · intro h
    obtain ⟨d,hd,hxd,hyd⟩ := (closedComponents_connected rows hgrid).mpr h
    have eq := component_eq_of_mem _ (hflat.nodup_iff.mpr (closedVertices_nodup _ _))
      hd hblock hxd hx
    exact eq ▸ hyd
  · intro hy
    exact (closedComponents_connected rows hgrid).mp ⟨_,hblock,hx,hy⟩

section Coarsening

variable {fine coarse : Resolution} {pairs : Unchanged} {i k j : Nat} {a b : Vertex}
variable {fineRows coarseRows : List (Fin n × Routing)}
variable (cert : CoarseningCertificate fine coarse pairs i k j a b)
variable (fBlocks : fine.circles.toList = closedComponents fineRows)
variable (cBlocks : coarse.circles.toList = closedComponents coarseRows)
variable (join : Bridge.HasSingleJoin fine.circles.toList coarse.circles.toList a b)

include cert fBlocks cBlocks join in
theorem agree_off_join_iff_pairs (fMask cMask : Nat) (len : fineRows.length = coarseRows.length) :
    (∀ x, x ∉ coarse.circles[j]! → maskColor fine fMask x = maskColor coarse cMask x) ↔
      ∀ s t, (s,t) ∈ pairs → fMask.testBit s = cMask.testBit t := by
  constructor
  · intro agree s t hp
    obtain ⟨hs,ht,ne,sub⟩ := (cert.unchangedPairs s t).mp hp
    have mem : fine.circles[s]! ∈ closedComponents fineRows := fBlocks ▸ index_has_block _ hs
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (closedComponents_nonempty mem)
    have hxt := sub hx
    have outside : x ∉ coarse.circles[j]! := fun hin =>
      ne ((circle_eq_connected _ coarse cBlocks ht cert.joinedLt hxt hin).mp (.refl _))
    simpa only [maskColor_on_circle _ fine fBlocks fMask hs hx,
      maskColor_on_circle _ coarse cBlocks cMask ht hxt] using agree x outside
  · intro colors x outside
    by_cases inGrid : x ∈ closedVertices n fineRows.length
    · obtain ⟨s,hs,hxs⟩ := circleIndex_of_vertex fineRows fine fBlocks inGrid
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,parent,_⟩ := join
      obtain ⟨c,hc,sub,_⟩ := parent _ (index_has_block _ hs)
      obtain ⟨t,ht,eq⟩ := exists_index _ hc
      have sub' : fine.circles[s]! ⊆ coarse.circles[t]! := eq.symm ▸ sub
      have hxt := sub' hxs
      have ne : t ≠ j := fun h => outside (h ▸ hxt)
      have good := (cert.unchangedPairs s t).mpr ⟨hs,ht,ne,sub'⟩
      rw [maskColor_on_circle _ fine fBlocks fMask hs hxs,
        maskColor_on_circle _ coarse cBlocks cMask ht hxt]
      exact colors s t good
    · rw [maskColor_outside _ fine fBlocks fMask inGrid,
        maskColor_outside _ coarse cBlocks cMask (len ▸ inGrid)]

include cBlocks in
private theorem coarse_nonempty :
    ∀ c ∈ coarse.circles.toList, c ≠ [] :=
  fun _ hc => closedComponents_nonempty (cBlocks ▸ hc)

include fBlocks in
private theorem fine_nonempty :
    ∀ c ∈ fine.circles.toList, c ≠ [] :=
  fun _ hc => closedComponents_nonempty (fBlocks ▸ hc)

include cBlocks in
private theorem coarse_nodup : coarse.circles.toList.flatten.Nodup := by
  rw [cBlocks]
  exact (closedComponents_flatten_perm _).nodup_iff.mpr (closedVertices_nodup _ _)

include fBlocks in
private theorem fine_nodup : fine.circles.toList.flatten.Nodup := by
  rw [fBlocks]
  exact (closedComponents_flatten_perm _).nodup_iff.mpr (closedVertices_nodup _ _)

private theorem saddleRule_merge_comm (x y u v : Bool) :
    saddleRule false x y u v = saddleRule false y x u v := by
  simp [saddleRule, Bool.and_comm, Bool.or_comm]

private theorem saddleRule_split_comm (x y u v : Bool) :
    saddleRule true x y u v = saddleRule true x y v u := by
  cases x <;> cases u <;> cases v <;> rfl

include cert fBlocks cBlocks join in
theorem merge_mask_terms_iff (input output : Nat)
    (len : fineRows.length = coarseRows.length) (fits : MaskFits coarse output) :
    output ∈ applySaddle ⟨pairs,.merge i k j⟩ input ↔
      SaddleAllowed (closedEdges fineRows) a b (maskColor fine input) (maskColor coarse output) := by
  classical
  have coverage := cert.coarse_copyCoverage (fine_nonempty fBlocks) (coarse_nonempty cBlocks)
    (fine_nodup fBlocks) (coarse_nodup cBlocks) join
  rw [applySaddle_merge_and_keep _ _ _ _ _ _ _ coverage fits,
    ← agree_off_join_iff_pairs cert fBlocks cBlocks join input output len]
  have hOut : a ∈ coarse.circles[j]! ∧ b ∈ coarse.circles[j]! := by
    rcases cert.sources with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨(cert.joinedVertices a).mpr (.inl ha),(cert.joinedVertices b).mpr (.inr hb)⟩
    · exact ⟨(cert.joinedVertices a).mpr (.inr ha),(cert.joinedVertices b).mpr (.inl hb)⟩
  have other (x : Vertex) : outsideSaddle (closedEdges fineRows) a b x ↔ x ∉ coarse.circles[j]! := by
    unfold outsideSaddle
    rw [cert.joinedVertices x]
    rcases cert.sources with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [connected_iff_mem_circle _ fine fBlocks cert.leftLt ha,
        connected_iff_mem_circle _ fine fBlocks cert.rightLt hb, not_or]
    · rw [connected_iff_mem_circle _ fine fBlocks cert.rightLt ha,
        connected_iff_mem_circle _ fine fBlocks cert.leftLt hb, not_or, and_comm]
  have splitFalse : ¬ Connected (closedEdges fineRows) a b := by
    rcases cert.sources with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact fun h => cert.distinct ((circle_eq_connected _ fine fBlocks cert.leftLt cert.rightLt ha hb).mp h)
    · exact fun h => cert.distinct ((circle_eq_connected _ fine fBlocks cert.rightLt cert.leftLt ha hb).mp h).symm
  have test : saddleCoefficient (closedEdges fineRows) a b (maskColor fine input) (maskColor coarse output) =
      saddleRule false (input.testBit i) (input.testBit k) (output.testBit j) (output.testBit j) := by
    simp only [saddleCoefficient, splitFalse, decide_false, maskColor_on_circle _ coarse cBlocks output cert.joinedLt hOut.1,
      maskColor_on_circle _ coarse cBlocks output cert.joinedLt hOut.2]
    rcases cert.sources with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [maskColor_on_circle _ fine fBlocks input cert.leftLt ha,
        maskColor_on_circle _ fine fBlocks input cert.rightLt hb]
    · rw [maskColor_on_circle _ fine fBlocks input cert.rightLt ha,
        maskColor_on_circle _ fine fBlocks input cert.leftLt hb, saddleRule_merge_comm]
  simp only [SaddleAllowed, test, other]
  exact and_comm

include cert fBlocks cBlocks join in
theorem split_mask_terms_iff (input output : Nat)
    (len : fineRows.length = coarseRows.length) (fits : MaskFits fine output) :
    output ∈ applySaddle ⟨pairs.map Prod.swap,.split j i k⟩ input ↔
      SaddleAllowed (closedEdges coarseRows) a b (maskColor coarse input) (maskColor fine output) := by
  classical
  have coverage := cert.fine_copyCoverage (fine_nonempty fBlocks) (coarse_nonempty cBlocks)
    (coarse_nodup cBlocks) join
  rw [applySaddle_split_and_keep _ _ _ _ _ _ _ cert.distinct coverage fits]
  have converse :
      (∀ s t, (s,t) ∈ pairs.map Prod.swap → input.testBit s = output.testBit t) ↔
      (∀ s t, (s,t) ∈ pairs → output.testBit s = input.testBit t) := by
    constructor
    · intro h s t ht
      exact (h t s (List.mem_map_of_mem ht)).symm
    · intro h s t ht
      obtain ⟨⟨u,v⟩,hp,eq⟩ := List.mem_map.mp ht
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact (h _ _ hp).symm
  rw [converse, ← agree_off_join_iff_pairs cert fBlocks cBlocks join output input len]
  have hIn : a ∈ coarse.circles[j]! ∧ b ∈ coarse.circles[j]! := by
    rcases cert.sources with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact ⟨(cert.joinedVertices a).mpr (.inl ha),(cert.joinedVertices b).mpr (.inr hb)⟩
    · exact ⟨(cert.joinedVertices a).mpr (.inr ha),(cert.joinedVertices b).mpr (.inl hb)⟩
  have other (x : Vertex) : outsideSaddle (closedEdges coarseRows) a b x ↔ x ∉ coarse.circles[j]! := by
    unfold outsideSaddle
    rw [connected_iff_mem_circle _ coarse cBlocks cert.joinedLt hIn.1,
      connected_iff_mem_circle _ coarse cBlocks cert.joinedLt hIn.2]
    exact ⟨And.left,fun h => ⟨h,h⟩⟩
  have splitTrue : Connected (closedEdges coarseRows) a b :=
    (connected_iff_mem_circle _ coarse cBlocks cert.joinedLt hIn.1 b).mpr hIn.2
  have test : saddleCoefficient (closedEdges coarseRows) a b (maskColor coarse input) (maskColor fine output) =
      saddleRule true (input.testBit j) (input.testBit j) (output.testBit i) (output.testBit k) := by
    simp only [saddleCoefficient, splitTrue, decide_true, maskColor_on_circle _ coarse cBlocks input cert.joinedLt hIn.1,
      maskColor_on_circle _ coarse cBlocks input cert.joinedLt hIn.2]
    rcases cert.sources with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · rw [maskColor_on_circle _ fine fBlocks output cert.leftLt ha,
        maskColor_on_circle _ fine fBlocks output cert.rightLt hb]
    · rw [maskColor_on_circle _ fine fBlocks output cert.rightLt ha,
        maskColor_on_circle _ fine fBlocks output cert.leftLt hb, saddleRule_split_comm]
  simp only [SaddleAllowed, test, other]
  exact ⟨fun ⟨r,h⟩ => ⟨fun x hx => (h x hx).symm,r⟩, fun ⟨h,r⟩ => ⟨r,fun x hx => (h x hx).symm⟩⟩


include cert fBlocks cBlocks join in
theorem merge_mask_outputs_fit (input output : Nat)
    (h : output ∈ applySaddle ⟨pairs,.merge i k j⟩ input) :
    MaskFits coarse output := by
  have coverage := cert.coarse_copyCoverage (fine_nonempty fBlocks) (coarse_nonempty cBlocks)
    (fine_nodup fBlocks) (coarse_nodup cBlocks) join
  have fresh (p : Nat × Nat) (hp : p ∈ pairs) : p.2 ≠ j := by
    obtain ⟨u,v⟩ := p
    exact (coverage.validPair u v hp).2
  have bits := ((applySaddle_merge_rule _ _ _ _ _ _ fresh).mp h).2
  intro t ht
  rw [bits t (Nat.ne_of_gt (Nat.lt_of_lt_of_le cert.joinedLt ht))]
  apply Bool.eq_false_iff.mpr
  intro hCopy
  obtain ⟨s,hs,_⟩ := (copied_from_unchanged pairs input t).mp hCopy
  exact (Nat.not_lt_of_ge ht) (coverage.validPair s t hs).1

include cert fBlocks cBlocks join in
theorem split_mask_outputs_fit (input output : Nat)
    (h : output ∈ applySaddle ⟨pairs.map Prod.swap,.split j i k⟩ input) :
    MaskFits fine output := by
  have coverage := cert.fine_copyCoverage (fine_nonempty fBlocks) (coarse_nonempty cBlocks)
    (coarse_nodup cBlocks) join
  have freshI (p : Nat × Nat) (hp : p ∈ pairs.map Prod.swap) : p.2 ≠ i := by
    obtain ⟨u,v⟩ := p
    exact fun h => (coverage.validPair u v hp).2 (.inl h)
  have freshK (p : Nat × Nat) (hp : p ∈ pairs.map Prod.swap) : p.2 ≠ k := by
    obtain ⟨u,v⟩ := p
    exact fun h => (coverage.validPair u v hp).2 (.inr h)
  have bits := ((applySaddle_split_rule _ _ _ _ _ _ cert.distinct freshI freshK).mp h).2
  intro t ht
  rw [bits t (Nat.ne_of_gt (Nat.lt_of_lt_of_le cert.leftLt ht))
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le cert.rightLt ht))]
  apply Bool.eq_false_iff.mpr
  intro hCopy
  obtain ⟨s,hs,_⟩ := (copied_from_unchanged _ input t).mp hCopy
  exact (Nat.not_lt_of_ge ht) (coverage.validPair s t hs).1

end Coarsening


open SmoothingOrientation

private theorem diagnosticCircle_eq (rows : List (Fin n × Routing)) :
    circleVertices rows = closedComponents rows := by
  simp only [circleVertices, closedComponents, closedEdges, closedVertices, singletons,
    List.map_flatMap, List.map_map, Function.comp_def]

private theorem merge_size {old new : Resolution} {pairs : Unchanged} {i k j : Nat}
    (h : makeSaddle old new = .ok ⟨pairs,.merge i k j⟩) :
    old.circles.size = new.circles.size + 1 := by
  by_cases hm : (old.circles.size == new.circles.size + 1) = true
  · exact beq_iff_eq.mp hm
  · rw [makeSaddle, ite_eq_right hm] at h
    split at h
    · cases hc : coarsening new old <;> rw [hc] at h <;> cases h
    · cases h

private theorem split_size {old new : Resolution} {pairs : Unchanged} {i k j : Nat}
    (h : makeSaddle old new = .ok ⟨pairs,.split j i k⟩) :
    new.circles.size = old.circles.size + 1 := by
  rw [makeSaddle] at h
  split at h
  · cases hc : coarsening old new <;> rw [hc] at h <;> cases h
  · split at h
    · rename_i hs
      exact beq_iff_eq.mp hs
    · cases h

/-- On every actual braid edge, a diagnostic output mask is exactly a
fitting mask whose vertex coloring is a term of the geometric saddle. -/
theorem diagnostic_saddle_terms (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) (before after : Resolution)
    (bCircles : before.circles = (circleVertices (rows.map toRouting)).toArray)
    (aCircles : after.circles = (circleVertices ((rows.set r (i,!p)).map toRouting)).toArray)
    {edge : SaddleMap} (found : makeSaddle before after = .ok edge) (input output : Nat) :
    output ∈ applySaddle edge input ↔ MaskFits after output ∧
      SaddleAllowed (closedEdges (rows.map toRouting)) (source r i.val) (source r (i.val + 1))
        (maskColor before input) (maskColor after output) := by
  have bList : before.circles.toList = closedComponents (rows.map toRouting) := by
    simp [bCircles, diagnosticCircle_eq]
  have aList : after.circles.toList = closedComponents ((rows.set r (i,!p)).map toRouting) := by
    simp [aCircles, diagnosticCircle_eq]
  have hLen : (rows.map toRouting).length = ((rows.set r (i,!p)).map toRouting).length := by simp
  obtain ⟨checked,hChecked,cert⟩ := makeSaddle_matches_braid_edge rows spec before after bCircles aCircles
  have eq : checked = edge := Except.ok.inj (hChecked.symm.trans found)
  subst edge
  have partition := braid_saddle_coarsening rows spec
  dsimp only at partition
  simp only [← bList, ← aList, Array.length_toList] at partition
  cases cert with
  | merge cert =>
    have hSize := merge_size found
    have join : Bridge.HasSingleJoin before.circles.toList after.circles.toList
        (source r i.val) (source r (i.val + 1)) := by
      rcases partition with ⟨_,h⟩ | ⟨other,_⟩
      · exact h
      · omega
    exact ⟨fun h => by
      have fits := merge_mask_outputs_fit cert bList aList join input output h
      exact ⟨fits,(merge_mask_terms_iff cert bList aList join input output hLen fits).mp h⟩,
      fun ⟨fits,h⟩ => (merge_mask_terms_iff cert bList aList join input output hLen fits).mpr h⟩
  | split cert =>
    have hSize := split_size found
    have join : Bridge.HasSingleJoin after.circles.toList before.circles.toList
        (source r i.val) (source r (i.val + 1)) := by
      rcases partition with ⟨other,_⟩ | ⟨_,h⟩
      · omega
      · exact h
    exact ⟨fun h => by
      have fits := split_mask_outputs_fit cert aList bList join input output h
      exact ⟨fits,(split_mask_terms_iff cert aList bList join input output hLen.symm fits).mp h⟩,
      fun ⟨fits,h⟩ => (split_mask_terms_iff cert aList bList join input output hLen.symm fits).mpr h⟩


/-- The mask outputs inherit the weight change and the marked-label
condition of the geometric saddle. -/
theorem diagnostic_saddle_grading (rows : List (SmoothRow n)) {r : Nat} {i : Fin n} {p : Bool}
    (spec : rows[r]? = some (i,p)) (before after : Resolution)
    (bCircles : before.circles = (circleVertices (rows.map toRouting)).toArray)
    (aCircles : after.circles = (circleVertices ((rows.set r (i,!p)).map toRouting)).toArray)
    {edge : SaddleMap} (found : makeSaddle before after = .ok edge) {input output : Nat}
    (term : output ∈ applySaddle edge input) :
    BraidSaddleConnectivity.circleWeight (rows.set r (i,!p)) (maskColor after output) + 1 =
        BraidSaddleConnectivity.circleWeight rows (maskColor before input) ∧
      ∀ mark, maskColor before input mark = true → maskColor after output mark = true := by
  have bList : before.circles.toList = closedComponents (rows.map toRouting) := by
    simp [bCircles, diagnosticCircle_eq]
  have aList : after.circles.toList = closedComponents ((rows.set r (i,!p)).map toRouting) := by
    simp [aCircles, diagnosticCircle_eq]
  have saddle := (diagnostic_saddle_terms rows spec before after bCircles aCircles found input output).mp term
  exact BraidSaddleConnectivity.saddle_degree_and_mark rows spec
    (maskColor_constant _ before bList input) (maskColor_constant _ after aList output) saddle.2

end Jones.Khovanov.Diagnostics
