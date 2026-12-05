import Proofs.BarNatanDegreePairing

namespace Jones.Khovanov.Reduction

open ComponentGraph ResolutionComponents SmoothingOrientation ConcreteCube ChainBasis
open BarNatanColoring BarNatanConjugation Linearization Pivot
open BarNatanBasisChange (changeCube changeCube_involutive)

private theorem canonical_rows (w : BraidWord n) :
    rows w (canonical w).bits = w.map (fun x => (x.index, Routing.vertical)) := by
  apply List.ext_getElem (by simp [rows])
  intro j hj hj'
  have i : j < w.length := by simpa [rows] using hj
  simp only [rows, orientedRows, List.getElem_map, List.getElem_ofFn]
  change toRouting (atCrossing w (canonicalBits w) ⟨j,i⟩) = _
  cases h : w[j]'i |>.sign <;>
    simp [atCrossing, canonicalBits, toRouting, h]

private theorem vert_row (rs : ResolvedRows n)
    (vertical : ∀ a ∈ rs, a.2 = Routing.vertical) {r c : Nat} (hr : r < rs.length) (hc : c ≤ n) :
    ((r,c),(r+1,c)) ∈ closedEdges rs := by
  have atRow : (rs[r],r) ∈ rs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hr)
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨(rs[r],r),atRow,?_⟩
  simp only [vertical _ (List.getElem_mem hr), rowEdges, List.mem_append]
  by_cases a : c = (rs[r]).1.val
  · simp [a]
  by_cases b : c = (rs[r]).1.val + 1
  · simp [b]
  exact .inr (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simp [a,b]⟩,rfl⟩)

private theorem vert_from_top (rs : ResolvedRows n)
    (vertical : ∀ a ∈ rs, a.2 = Routing.vertical) {r c : Nat} (hr : r ≤ rs.length) (hc : c ≤ n) :
    Connected (closedEdges rs) (0,c) (r,c) := by
  induction r with
  | zero => exact .refl _
  | succ r ih => exact (ih (by omega)).trans (.edge (vert_row rs vertical (by omega) hc))

private theorem vert_column (rs : ResolvedRows n)
    (vertical : ∀ a ∈ rs, a.2 = Routing.vertical) {x y : Vertex} (h : Connected (closedEdges rs) x y) :
    x.2 = y.2 := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | edge he =>
    rcases List.mem_append.mp he with h | h
    · obtain ⟨⟨a,r⟩,ha,h⟩ := List.mem_flatMap.mp h
      have hm : a ∈ rs := List.fst_mem_of_mem_zipIdx ha
      change _ ∈ rowEdges r a.1 a.2 at h
      rw [vertical a hm] at h
      simp only [rowEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with (he | he) | other
      · cases he; rfl
      · cases he; rfl
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp other
        cases eq
        rfl
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp h
      cases eq
      rfl

private theorem vert_component_count (rs : ResolvedRows n)
    (vertical : ∀ a ∈ rs, a.2 = Routing.vertical) : componentCount rs = n + 1 := by
  let cs := closedComponents rs
  let head (c : List Vertex) := c.headD (0,0)
  have nd := (closedComponents_flatten_perm rs).nodup_iff.mpr (closedVertices_nodup _ _)
  have hmem {c : List Vertex} (hc : c ∈ cs) : head c ∈ c := by
    have ne := closedComponents_nonempty hc
    cases c <;> simp_all [head]
  have grid {c : List Vertex} (hc : c ∈ cs) {x : Vertex} (hx : x ∈ c) :
      x ∈ closedVertices n rs.length :=
    (closedComponents_flatten_perm rs).mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hx⟩)
  have hsame {c : List Vertex} (hc : c ∈ cs) {x : Vertex} (hx : x ∈ c) : x.2 = (head c).2 :=
    vert_column rs vertical ((closedComponents_connected rs (grid hc hx)).mp ⟨c,hc,hx,hmem hc⟩)
  have injective {c d : List Vertex} (hc : c ∈ cs) (hd : d ∈ cs)
      (same : (head c).2 = (head d).2) : c = d := by
    obtain ⟨rc,cc⟩ := mem_closedVertices.mp (grid hc (hmem hc))
    obtain ⟨rd,cd⟩ := mem_closedVertices.mp (grid hd (hmem hd))
    have left := vert_from_top rs vertical rc cc
    have right := vert_from_top rs vertical rd cd
    have right' : Connected (closedEdges rs) (0,(head c).2) (head d) := by
      rw [same]
      exact right
    have path : Connected (closedEdges rs) (head c) (head d) := left.symm.trans right'
    obtain ⟨e,he,ha,hb⟩ := (closedComponents_connected rs (grid hc (hmem hc))).mpr path
    exact (component_eq_of_mem _ nd hc he (hmem hc) ha).trans
      (component_eq_of_mem _ nd he hd hb (hmem hd))
  have noRepeated : (cs.map fun c => (head c).2).Nodup := by
    apply List.pairwise_map.mpr
    have ndCs := ResolutionLabelDegree.blocks_nodup_of_flatten cs nd
      (fun _ hc => closedComponents_nonempty hc)
    exact List.Pairwise.imp_of_mem (fun {_ _} hc hd ne eq => ne (injective hc hd eq)) ndCs
  have order : (cs.map fun c => (head c).2).Perm (List.range (n+1)) := by
    apply (List.perm_ext_iff_of_nodup noRepeated List.nodup_range).mpr
    intro j
    constructor
    · rintro hj
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hj
      exact List.mem_range.mpr (Nat.lt_succ_of_le (mem_closedVertices.mp (grid hc (hmem hc))).2)
    · intro hj
      have hj' : (0,j) ∈ closedVertices n rs.length := mem_closedVertices.mpr
        ⟨Nat.zero_le _,Nat.le_of_lt_succ (List.mem_range.mp hj)⟩
      obtain ⟨c,hc,hm,_⟩ := closedComponents_unique_block rs hj'
      exact List.mem_map.mpr ⟨c,hc,(hsame hc hm).symm⟩
  have length := order.length_eq
  simpa only [List.length_map, List.length_range, cs, closedComponents_length] using length

private theorem canonical_count (word : BraidWord n) : componentCount (rows word (canonical word).bits) = n + 1 := by
  apply vert_component_count
  intro a ha
  rw [canonical_rows] at ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  rfl

private theorem canonical_resolution_degree {w : BraidWord n} (s : State w)
    (bits : s.bits = (canonical w).bits) :
    writhe w - n ≤ s.bidegree.2 ∧ s.bidegree.2 ≤ writhe w + n := by
  have count : componentCount (rows w s.bits) = n + 1 := by rw [bits, canonical_count]
  have norm : homologicalDegree w s.height = 0 := by
    change homologicalDegree w (codeHeight s.bits) = 0
    rw [bits]
    exact canonical_homological_degree w
  have proj := ((mem_labelings_iff _ _).mp s.valid).1
  have len : s.labels.length = n + 1 := by
    rw [← count, ← closedComponents_length, ← proj, List.length_map]
  have xLower : 0 < s.labels.countP Prod.snd := by
    obtain ⟨c,hc,hm,_⟩ := marked_vertex_unique_block (rows w s.bits)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (proj ▸ hc)
    exact List.countP_pos_iff.mpr ⟨p,hp,((mem_labelings_iff _ _).mp s.valid).2 p hp hm⟩
  have xUpper : s.labels.countP Prod.snd ≤ n + 1 := len ▸ List.countP_le_length
  change writhe w - n ≤ quantumShift w s.height + labelDegree s.labels ∧
    quantumShift w s.height + labelDegree s.labels ≤ writhe w + n
  rw [quantumShift, norm, Int.zero_add, labelDegree_eq_of_resolution _ s.valid, count, Int.natCast_add]
  omega

private theorem conjugated_cycle (b : Braid) (v : (BarNatan.complex b.word).Cycle) :
    (monomialComplex b.word).d (changeCube v.val) = zero := by
  change BarNatanConcreteSaddles.extendWith BarNatanConcreteSaddles.deformedRule (changeCube v.val) = zero
  rw [← conjugates_differential, changeCube_involutive]
  change changeCube ((BarNatan.complex b.word).d v.val) = zero
  rw [v.property]
  funext t
  simp [changeCube_eq_transform, transform, zero]

/-- The oriented smoothing gives a representative of the canonical class
supported at or above writhe minus the number of braid gaps. -/
theorem canonical_above_writhe_sub_gaps (b : Braid) (knot : IsKnot b) :
    canonicalClassAbove b (writhe b.word - b.gaps) := by
  let raw : (BarNatan.complex b.word).Cycle :=
    ⟨BarNatan.project (fun _ => true), BarNatan.project_is_cycle _⟩
  refine ⟨⟨changeCube raw.val, conjugated_cycle b raw⟩, ?_, rfl⟩
  intro t below
  change changeCube raw.val t = false
  rw [changeCube_eq_transform, transform, ← sum_false (fiber b.word t.bits)]
  apply sum_congr
  intro s hs
  have bs := mem_fiber.mp hs
  by_cases isolated : BarNatan.firstFree s = none
  · have eq := eq_canonical_of_knot_of_forced b knot s ((BarNatan.firstFree_none_iff s).mp isolated)
    have bounds := canonical_resolution_degree t (bs.symm.trans (congrArg State.bits eq))
    exact (Int.not_lt_of_ge bounds.1 below).elim
  · have off : raw.val s = false := by simp [raw, BarNatan.project, isolated]
    rw [off, Bool.false_and]

/-- A representative above writhe plus the number of braid gaps cannot
have a nonzero canonical coefficient. -/
theorem canonical_classAbove_le_writhe_add_gaps (b : Braid) {q : Int}
    (high : canonicalClassAbove b q) : q ≤ writhe b.word + b.gaps := by
  obtain ⟨v,hv,rep⟩ := high
  have ev := (congrArg (monomialCoefficient b) rep).trans (monomialCoefficient_class b true)
  change changeCube v.val (canonical b.word) = true at ev
  apply Int.le_of_not_gt
  intro exceeds
  rw [changeCube_eq_transform, transform] at ev
  have off : ∀ s ∈ fiber b.word (canonical b.word).bits,
      (v.val s && BarNatanBasisChange.coefficient s.labels (canonical b.word).labels) = false := by
    intro s hs
    have bound := (canonical_resolution_degree s (mem_fiber.mp hs)).2
    exact by rw [hv s (Int.lt_of_le_of_lt bound exceeds), Bool.false_and]
  rw [sum_congr off, sum_false] at ev
  contradiction

/-- The canonical knot filtration level differs from braid writhe by at
most the number of gaps between strands. -/
theorem canonical_filtration_bounds (b : Braid) (knot : IsKnot b) :
    ∃ (level : Int), writhe b.word - b.gaps ≤ level ∧ level ≤ writhe b.word + b.gaps ∧
      ∀ q, canonicalClassAbove b q ↔ q ≤ level := by
  obtain ⟨level,_,_,support⟩ := homology_degree_pairing b knot
  exact ⟨level, (support _).mp (canonical_above_writhe_sub_gaps b knot),
    canonical_classAbove_le_writhe_add_gaps b ((support _).mpr (Int.le_refl level)), support⟩

private def endState (w : BraidWord n) (filled : Bool) : State w := by
  let bits := (canonical w).bits
  let cs := closedComponents (rows w bits)
  refine ⟨bits, cs.map (fun c => (c, filled || c.contains mark)), ?_⟩
  refine (mem_labelings_iff _ _).mpr ⟨by simp [cs, List.map_map, Function.comp_def], ?_⟩
  intro p hp marked
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
  simp [marked]

private theorem end_homological (w : BraidWord n) (filled : Bool) :
    (endState w filled).bidegree.1 = 0 := canonical_homological_degree w

private theorem full_quantum (w : BraidWord n) :
    (endState w true).bidegree.2 = writhe w - n := by
  let rs := rows w (canonical w).bits
  have count : (endState w true).labels.countP Prod.snd = n + 1 := by
    change ((closedComponents rs).map (fun c => (c, true || c.contains mark))).countP Prod.snd = _
    simp [rs, List.countP_map, Function.comp_def, closedComponents_length, canonical_count]
  change quantumShift w (canonical w).height + labelDegree (endState w true).labels = _
  have ho : homologicalDegree w (canonical w).height = 0 := canonical_homological_degree w
  rw [quantumShift, ho, Int.zero_add,
    labelDegree_eq_of_resolution rs (endState w true).valid, canonical_count, count]
  omega

private theorem free_quantum (w : BraidWord n) :
    (endState w false).bidegree.2 = writhe w + n := by
  let rs := rows w (canonical w).bits
  have count : (endState w false).labels.countP Prod.snd = 1 := by
    change ((closedComponents rs).map (fun c => (c, false || c.contains mark))).countP Prod.snd = _
    simpa [List.countP_map, Function.comp_def] using markedCount_closedComponents rs
  change quantumShift w (canonical w).height + labelDegree (endState w false).labels = _
  have ho : homologicalDegree w (canonical w).height = 0 := canonical_homological_degree w
  rw [quantumShift, ho, Int.zero_add,
    labelDegree_eq_of_resolution rs (endState w false).valid, canonical_count, count]
  omega

private theorem end_color (w : BraidWord n) (filled : Bool)
    {c : List Vertex} (hc : c ∈ closedComponents (rows w (canonical w).bits)) {x : Vertex} (hx : x ∈ c) :
    (endState w filled).color x = (filled || c.contains mark) := by
  exact vertexColor_of_circle _ (endState w filled).valid (List.mem_map_of_mem hc) hx

private theorem full_coefficient (w : BraidWord n) :
    BarNatanBasisChange.coefficient (canonical w).labels (endState w true).labels = true := by
  apply (BarNatanEdgeTensor.coefficient_eq_true_iff _ (canonical w).valid (endState w true).valid).mpr
  intro x
  let rs := rows w (canonical w).bits
  by_cases hx : x ∈ closedVertices n rs.length
  · obtain ⟨c,hc,hm,_⟩ := closedComponents_unique_block rs hx
    change BarNatanLocalAlgebra.changeBasis ((canonical w).color x) ((endState w true).color x) = true
    rw [end_color w true hc hm]
    simp [BarNatanLocalAlgebra.changeBasis]
  · rw [vertexColor_outside rs (canonical w).valid hx, vertexColor_outside rs (endState w true).valid hx]
    rfl

private theorem free_coefficient (w : BraidWord n) :
    BarNatanBasisChange.coefficient (endState w false).labels (canonical w).labels = true := by
  apply (BarNatanEdgeTensor.coefficient_eq_true_iff _ (endState w false).valid (canonical w).valid).mpr
  intro x
  let rs := rows w (canonical w).bits
  by_cases hx : x ∈ closedVertices n rs.length
  · obtain ⟨c,hc,hm,_⟩ := closedComponents_unique_block rs hx
    change BarNatanLocalAlgebra.changeBasis ((endState w false).color x) ((canonical w).color x) = true
    rw [end_color w false hc hm, Bool.false_or]
    by_cases marked : c.contains mark = true
    · have hpath := (closedComponents_connected rs hx).mp ⟨c,hc,hm,List.contains_iff_mem.mp marked⟩
      have color := ((canonical w).colored hpath).trans (canonical w).marked
      simp [BarNatanLocalAlgebra.changeBasis, color]
    · rw [Bool.eq_false_iff.mpr marked]
      rfl
  · rw [vertexColor_outside rs (endState w false).valid hx, vertexColor_outside rs (canonical w).valid hx]
    rfl

private theorem project_is_basis (b : Braid) (knot : IsKnot b) :
    BarNatan.project (fun _ : State b.word => true) = basis (canonical b.word) := by
  funext t
  by_cases isolated : BarNatan.firstFree t = none
  · have eq := eq_canonical_of_knot_of_forced b knot t ((BarNatan.firstFree_none_iff t).mp isolated)
    subst t
    simp [BarNatan.project, basis, isolated]
  · have ne : canonical b.word ≠ t := by
      intro eq
      subst t
      exact isolated ((BarNatan.firstFree_none_iff _).mpr (canonical_forced b.word))
    simp [BarNatan.project, basis, isolated, ne]

private theorem basis_homological {w : BraidWord n} (s : State w) :
    supportedIn (fun t : State w => t.bidegree.1) s.bidegree.1 (basis s) := by
  intro t outside
  have ne : s ≠ t := fun eq => outside (congrArg (fun a : State w => a.bidegree.1) eq.symm)
  simp [basis, ne]

private theorem differential_zero_at_homological_zero {b : Braid}
    (nonnegative : ∀ s : State b.word, 0 ≤ s.bidegree.1) (v : Vector (State b.word))
    (t : State b.word) (degree : t.bidegree.1 = 0) : (monomialComplex b.word).d v t = false := by
  rw [FiniteComplex.differential_columns (states b.word) (states_nodup b.word) mem_states,
    ← sum_false (states b.word)]
  apply sum_congr
  intro s _
  have outside : t.bidegree.1 ≠ s.bidegree.1 + 1 := by have := nonnegative s; omega
  rw [monomial_raises_homological b (basis_homological s) t outside, Bool.and_false]

private theorem positive_homological (b : Braid) (positive : ∀ c ∈ b.word, c.sign = .positive)
    (s : State b.word) : 0 ≤ s.bidegree.1 := by
  have neg : negativeCrossings b.word = 0 := by
    unfold negativeCrossings
    rw [List.filter_eq_nil_iff.mpr (fun c hc => by simp [positive c hc])]
    rfl
  change 0 ≤ homologicalDegree b.word s.height
  unfold homologicalDegree
  omega

private theorem negative_homological (b : Braid) (negative : ∀ c ∈ b.word, c.sign = .negative)
    (s : State b.word) : s.bidegree.1 ≤ 0 := by
  have neg : negativeCrossings b.word = b.word.length := by
    unfold negativeCrossings
    rw [List.filter_eq_self.mpr (fun c hc => by simp [negative c hc])]
  have h : s.height ≤ b.word.length := by
    change (List.ofFn s.bits).countP id ≤ b.word.length
    simpa only [List.length_ofFn] using (List.countP_le_length (l := List.ofFn s.bits) (p := id))
  change homologicalDegree b.word s.height ≤ 0
  unfold homologicalDegree
  omega

/-- For a positive knot braid the canonical level is writhe minus the number of gaps. -/
theorem canonical_positive (b : Braid) (knot : IsKnot b) (positive : ∀ c ∈ b.word, c.sign = .positive)
    (q : Int) : canonicalClassAbove b q ↔ q ≤ writhe b.word - b.gaps := by
  constructor
  · rintro ⟨v,hv,rep⟩
    apply Int.le_of_not_gt
    intro outside
    let raw : (BarNatan.complex b.word).Cycle :=
      ⟨BarNatan.project (fun _ => true), BarNatan.project_is_cycle _⟩
    let target := endState b.word true
    let u : (monomialComplex b.word).Cycle := ⟨changeCube raw.val, conjugated_cycle b raw⟩
    have uRep : Quotient.mk _ u = monomialClass b true := rfl
    have on : u.val target = true := by
      change changeCube (BarNatan.project (fun _ => true)) target = true
      rw [project_is_basis b knot]
      exact (changeCube_basis_at (s := canonical b.word) (t := target) rfl).trans (full_coefficient b.word)
    obtain ⟨z,boundary⟩ := Quotient.exact (rep.trans uRep.symm)
    have eq : (monomialComplex b.word).d z target = (v.val target ^^ u.val target) := congrFun boundary target
    have ht : target.bidegree.2 < q := by
      change (endState b.word true).bidegree.2 < q
      rw [full_quantum]
      exact outside
    rw [differential_zero_at_homological_zero (positive_homological b positive) z target
      (end_homological b.word true), on, hv target ht] at eq
    contradiction
  · intro h
    obtain ⟨v,hv,rep⟩ := canonical_above_writhe_sub_gaps b knot
    exact ⟨v,fun t ht => hv t (Int.lt_of_lt_of_le ht h),rep⟩

/-- For a negative knot braid the canonical level is writhe plus the number of gaps. -/
theorem canonical_negative (b : Braid) (knot : IsKnot b) (negative : ∀ c ∈ b.word, c.sign = .negative)
    (q : Int) : canonicalClassAbove b q ↔ q ≤ writhe b.word + b.gaps := by
  refine ⟨canonical_classAbove_le_writhe_add_gaps b, fun h => ?_⟩
  let s := endState b.word false
  have shift := monomial_raises_homological b (basis_homological s)
  let v : (monomialComplex b.word).Cycle := ⟨basis s, by
    funext t
    apply shift t
    have hs := end_homological b.word false
    have ht := negative_homological b negative t
    change t.bidegree.1 ≠ (endState b.word false).bidegree.1 + 1
    omega⟩
  let cls : (monomialComplex b.word).Homology := Quotient.mk _ v
  have on : monomialCoefficient b cls = true := by
    change changeCube (basis s) (canonical b.word) = true
    exact (changeCube_basis_at (s := s) (t := canonical b.word) rfl).trans (free_coefficient b.word)
  have rep : cls = monomialClass b true :=
    (monomialClass_coefficient b knot cls).symm.trans (congrArg (monomialClass b) on)
  refine ⟨v, ?_, rep⟩
  intro t below
  change t.bidegree.2 < q at below
  have ne : s ≠ t := by
    intro eq
    have hq : s.bidegree.2 = writhe b.word + b.gaps := free_quantum b.word
    have ht : t.bidegree.2 = writhe b.word + b.gaps := eq ▸ hq
    omega
  simp [v, basis, ne]

end Jones.Khovanov.Reduction
