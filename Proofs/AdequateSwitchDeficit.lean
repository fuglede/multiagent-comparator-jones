import Proofs.BarNatanCornerGraph
import Proofs.BarNatanDifferential
import Proofs.BraidSaddleConnectivity

/-!
# Circle loss for switches in distinct adequate edge classes
-/

namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph SmoothingOrientation ResolutionComponents

def toggle {m : Nat} (bits : Fin m → Bool) (i : Fin m) (j : Fin m) : Bool :=
  if j = i then !bits j else bits j

theorem toggle_twice {m : Nat} (bits : Fin m → Bool) (i : Fin m) :
    toggle (toggle bits i) i = bits := by
  funext j
  by_cases eq : j = i <;> simp [toggle,eq]

theorem rows_toggle (word : BraidWord n) (bits : Fin word.length → Bool) (i : Fin word.length) :
    orientedRows word (toggle bits i) =
      (orientedRows word bits).set i.val (word[i.val].index, !(atCrossing word bits i).2) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < word.length
  · let j : Fin word.length := ⟨k, hk⟩
    change (orientedRows word (toggle bits i))[j.val]? = _
    rw [rowAt_spec]
    by_cases same : i = j
    · have hlt : i.val < (orientedRows word bits).length := by simp
      change some (atCrossing word (toggle bits i) j) = ((orientedRows word bits).set i.val _)[j.val]?
      rw [← same, List.getElem?_set_self hlt]
      cases hs : word[i.val].sign <;> simp [atCrossing, toggle, hs]
    · rw [List.getElem?_set_ne (fun h => same (Fin.ext h))]
      change _ = (orientedRows word bits)[j.val]?
      rw [rowAt_spec]
      simp [atCrossing, toggle, Ne.symm same]
  · have off : (orientedRows word (toggle bits i))[k]? = none :=
      List.getElem?_eq_none_iff.mpr (by simpa using Nat.le_of_not_gt hk)
    rw [off]
    symm
    apply List.getElem?_eq_none_iff.mpr
    simpa using Nat.le_of_not_gt hk

theorem toggle_merges_iff (word : BraidWord n) (bits : Fin word.length → Bool) (i : Fin word.length) :
    componentCount (rows word (toggle bits i)) + 1 = componentCount (rows word bits) ↔
      ¬ Connected (closedEdges (rows word bits)) (i.val, word[i.val].index.val)
        (i.val+1, word[i.val].index.val+1) := by
  unfold rows
  rw [rows_toggle]
  exact BraidSaddleConnectivity.switch_merges_iff_separate _ (rowAt_spec word bits i)

theorem toggle_count_cases (word : BraidWord n) (bits : Fin word.length → Bool) (i : Fin word.length) :
    componentCount (rows word (toggle bits i)) + 1 = componentCount (rows word bits) ∨
      componentCount (rows word bits) + 1 = componentCount (rows word (toggle bits i)) := by
  unfold rows
  rw [rows_toggle]
  let rs := orientedRows word bits
  let j := word[i.val].index
  have hlt : i.val < rs.length := by simp [rs]
  cases hp : (atCrossing word bits i).2 with
  | false =>
    have spec : rs[i.val]? = some (j,false) := by
      rw [rowAt_spec]
      exact congrArg some (Prod.ext rfl hp)
    exact (componentCount_switch rs spec).symm
  | true =>
    let updated := rs.set i.val (j,false)
    have spec : updated[i.val]? = some (j,false) := List.getElem?_set_self hlt
    have hs : rs[i.val]? = some (j,true) := by
      rw [rowAt_spec]
      exact congrArg some (Prod.ext rfl hp)
    have restore : updated.set i.val (j,true) = rs := by
      unfold updated
      rw [List.set_set, ← (List.getElem?_eq_some_iff.mp hs).2]
      exact List.set_getElem_self hlt
    have count := componentCount_switch updated spec
    change componentCount (updated.map toRouting) + 1 = componentCount ((updated.set i.val (j,true)).map toRouting) ∨
      componentCount ((updated.set i.val (j,true)).map toRouting) + 1 = componentCount (updated.map toRouting) at count
    rwa [restore] at count

/-- Flip a list of coordinates of an arbitrary smoothing. Repeated
coordinates specify a single flip. -/
def switchedCodeFrom {m : Nat} (base : Fin m → Bool) (chosen : List (Fin m)) (i : Fin m) : Bool :=
  if i ∈ chosen then !(base i) else base i

@[simp] theorem switchedFrom_nil {m : Nat} (base : Fin m → Bool) : switchedCodeFrom base [] = base := by
  funext i
  simp [switchedCodeFrom]

theorem switchedFrom_cons {m : Nat} (base : Fin m → Bool) (chosen : List (Fin m)) (i : Fin m)
    (fresh : i ∉ chosen) : switchedCodeFrom base (i :: chosen) = toggle (switchedCodeFrom base chosen) i := by
  funext j
  by_cases same : j = i
  · subst j
    simp [switchedCodeFrom, toggle, fresh]
  · simp [switchedCodeFrom, toggle, same]

theorem switchedFrom_of_perm {m : Nat} (base : Fin m → Bool) {left right : List (Fin m)}
    (perm : left.Perm right) : switchedCodeFrom base left = switchedCodeFrom base right := by
  funext i
  simp only [switchedCodeFrom, perm.mem_iff (a := i)]

theorem switchedFrom_append {m : Nat} (base : Fin m → Bool) (extra chosen : List (Fin m))
    (nd : (extra ++ chosen).Nodup) :
    switchedCodeFrom base (extra ++ chosen) = switchedCodeFrom (switchedCodeFrom base chosen) extra := by
  have separate := (List.nodup_append.mp nd).2.2
  funext i
  by_cases added : i ∈ extra
  · have notOld : i ∉ chosen := fun h => separate i added i h rfl
    simp [switchedCodeFrom, added, notOld]
  · simp [switchedCodeFrom, added]

/-- Flip the chosen coordinates of a constant smoothing. -/
def switchedCode {m : Nat} (base : Bool) (chosen : List (Fin m)) (i : Fin m) : Bool :=
  if i ∈ chosen then !base else base

theorem switchedCode_cons {m : Nat} (base : Bool) (chosen : List (Fin m)) (i : Fin m)
    (fresh : i ∉ chosen) : switchedCode base (i :: chosen) = toggle (switchedCode base chosen) i := by
  funext j
  by_cases same : j = i
  · subst j
    simp [switchedCode, toggle, fresh]
  · simp [switchedCode, toggle, same]

private theorem switchedCode_pair {m : Nat} (base : Bool) {i j : Fin m} (different : i ≠ j) :
    switchedCode base [i,j] = toggle (toggle (fun _ => base) i) j := by
  funext k
  by_cases atI : k = i <;> by_cases atJ : k = j <;> simp_all [switchedCode, toggle]

private theorem corner_switch_merges (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (i : Fin b.word.length) : componentCount (rows b.word (toggle (fun _ => base) i)) + 1 =
      componentCount (cornerRows b.word base) := by
  have lt := concrete_corner_switch_lt b base adequate i
  change componentCount (rows b.word (toggle (fun _ => base) i)) <
    componentCount (cornerRows b.word base) at lt
  rcases toggle_count_cases b.word (fun _ => base) i with merge | split
  · exact merge
  · change componentCount (cornerRows b.word base) + 1 = _ at split
    omega

theorem single_corner_switch_count (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (i : Fin b.word.length) : componentCount (rows b.word (switchedCode base [i])) + 1 =
      componentCount (cornerRows b.word base) := by
  rw [switchedCode_cons base [] i (by simp)]
  have empty : switchedCode base ([] : List (Fin b.word.length)) = fun _ => base := by
    funext j
    simp [switchedCode]
  rw [empty]
  exact corner_switch_merges b base adequate i

/-- An adequate corner has no loop at any crossing. -/
theorem cornerEdge_ne_of_adequate (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (i : Fin b.word.length) : (cornerEdge b.word base i).1 ≠ (cornerEdge b.word base i).2 := by
  intro same
  have distinct := (toggle_merges_iff b.word (fun _ => base) i).mp (corner_switch_merges b base adequate i)
  exact distinct ((corner_diagonal_connected_iff b.word base i).mpr same)

private theorem distinguish_nonparallel {first second : Edge} (nonloop : second.1 ≠ second.2)
    (distinct : orderEdge first ≠ orderEdge second) :
    ∃ color : Vertex → Bool, color first.1 = color first.2 ∧ color second.1 ≠ color second.2 := by
  by_cases left : second.1 = first.1 ∨ second.1 = first.2
  · have right : second.2 ≠ first.1 ∧ second.2 ≠ first.2 := by
      constructor
      · intro same
        rcases left with eq | eq
        · exact nonloop (eq.trans same.symm)
        · exact distinct (orderEdge_eq_iff.mpr (.inr (Prod.ext same.symm eq.symm)))
      · intro same
        rcases left with eq | eq
        · exact distinct (orderEdge_eq_iff.mpr (.inl (Prod.ext eq.symm same.symm)))
        · exact nonloop (eq.trans same.symm)
    exact ⟨fun x => x == second.2,
      (beq_eq_false_iff_ne.mpr (Ne.symm right.1)).trans (beq_eq_false_iff_ne.mpr (Ne.symm right.2)).symm,
      by simp [nonloop]⟩
  · obtain ⟨firstNe, secondNe⟩ := not_or.mp left
    exact ⟨fun x => x == second.1,
      (beq_eq_false_iff_ne.mpr (Ne.symm firstNe)).trans (beq_eq_false_iff_ne.mpr (Ne.symm secondNe)).symm,
      by simp [Ne.symm nonloop]⟩

/-- Two switches in distinct edge classes merge twice from an
adequate corner, even when the two original pairs share a circle. -/
theorem two_distinct_corner_switches_merge (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (i j : Fin b.word.length) (distinct : orderEdge (cornerEdge b.word base i) ≠ orderEdge (cornerEdge b.word base j)) :
    componentCount (rows b.word (switchedCode base [i,j])) + 2 = componentCount (cornerRows b.word base) := by
  have different : i ≠ j := fun eq => distinct (congrArg (fun k => orderEdge (cornerEdge b.word base k)) eq)
  obtain ⟨color, mergeColor, separateColor⟩ := distinguish_nonparallel (cornerEdge_ne_of_adequate b base adequate j) distinct
  obtain ⟨s, bits, represented⟩ := corner_state_of_colors b.word base color
  have freeFirst := (corner_colored_crossing b.word base color represented i).mpr mergeColor
  let after := BarNatan.setState s i (!base)
  have afterBits : after.bits = toggle (fun _ => base) i := by
    funext k
    by_cases same : k = i
    · subst k
      simpa [toggle, after] using BarNatan.setState_bits_at s i (!base) freeFirst
    · rw [toggle, ite_eq_right same]
      exact (BarNatan.setState_bits_other s (!base) same).trans (bits k)
  let a : Vertex := (j.val, b.word[j.val].index.val)
  let z : Vertex := (j.val+1, b.word[j.val].index.val+1)
  have separate : ¬ Connected (closedEdges (rows b.word (toggle (fun _ => base) i))) a z := by
    rw [← afterBits]
    intro path
    have equal := after.colored path
    change (BarNatan.setState s i (!base)).color a = (BarNatan.setState s i (!base)).color z at equal
    rw [BarNatan.setState_color] at equal
    have accepted := ((BarNatanColoring.coloring_iff_rows b.word s.bits s.color).mp s.colored).2 j
    have freeSecond := (BarNatanColoring.free_iff_all_equal b.word j s.color accepted).mpr equal
    exact separateColor ((corner_colored_crossing b.word base color represented j).mp freeSecond)
  have first := corner_switch_merges b base adequate i
  have second := (toggle_merges_iff b.word (toggle (fun _ => base) i) j).mpr separate
  rw [switchedCode_pair base different]
  omega

/-- Two different switches in a single parallel class merge and then
split, leaving the original number of circles. -/
theorem two_parallel_corner_switches_count (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    {i j : Fin b.word.length} (different : i ≠ j)
    (parallel : orderEdge (cornerEdge b.word base i) = orderEdge (cornerEdge b.word base j)) :
    componentCount (rows b.word (switchedCode base [i,j])) = componentCount (cornerRows b.word base) := by
  let rs := cornerRows b.word base
  let bits := toggle (fun _ => base) i
  let start (k : Fin b.word.length) : Vertex := (k.val, b.word[k.val].index.val)
  let finish (k : Fin b.word.length) : Vertex := (k.val+1, b.word[k.val].index.val+1)
  have starts (k : Fin b.word.length) : start k ∈ closedVertices b.gaps rs.length := by
    rw [show rs.length = b.word.length from cornerRows_length b.word base]
    exact mem_closedVertices.mpr ⟨Nat.le_of_lt k.isLt, Nat.le_of_lt b.word[k.val].index.isLt⟩
  have finishes (k : Fin b.word.length) : finish k ∈ closedVertices b.gaps rs.length := by
    rw [show rs.length = b.word.length from cornerRows_length b.word base]
    exact mem_closedVertices.mpr ⟨k.isLt, b.word[k.val].index.isLt⟩
  have separate := (toggle_merges_iff b.word (fun _ => base) i).mp (corner_switch_merges b base adequate i)
  have after : (∀ x y, Connected (closedEdges rs) x y → Connected (closedEdges (rows b.word bits)) x y) ∧
      Connected (closedEdges (rows b.word bits)) (start i) (finish i) := by
    change (∀ x y, Connected (BraidSaddleConnectivity.graph (orientedRows b.word (fun _ => base))) x y →
      Connected (BraidSaddleConnectivity.graph (orientedRows b.word (toggle (fun _ => base) i))) x y) ∧
      Connected (BraidSaddleConnectivity.graph (orientedRows b.word (toggle (fun _ => base) i))) (start i) (finish i)
    rw [rows_toggle]
    exact BraidSaddleConnectivity.merging_switch_connectivity _ (rowAt_spec b.word (fun _ => base) i) separate
  have lift {x y : Vertex} (hx : x ∈ closedVertices b.gaps rs.length) (hy : y ∈ closedVertices b.gaps rs.length)
      (same : circleRepresentative rs x = circleRepresentative rs y) :
      Connected (closedEdges (rows b.word bits)) x y := after.1 x y ((connected_iff_circleRepresentative_eq rs hx hy).mpr same)
  have together : Connected (closedEdges (rows b.word bits)) (start j) (finish j) := by
    rcases orderEdge_eq_iff.mp parallel with same | swapped
    · have a := lift (starts j) (starts i) (congrArg Prod.fst same).symm
      have z := lift (finishes i) (finishes j) (congrArg Prod.snd same)
      exact a.trans (after.2.trans z)
    · have a := lift (starts j) (finishes i) (congrArg Prod.snd swapped).symm
      have z := lift (starts i) (finishes j) (congrArg Prod.fst swapped)
      exact a.trans (after.2.symm.trans z)
  rw [switchedCode_pair base different]
  have first := corner_switch_merges b base adequate i
  change componentCount (rows b.word bits) + 1 = componentCount rs at first
  change componentCount (rows b.word (toggle bits j)) = componentCount rs
  rcases toggle_count_cases b.word bits j with merge | split
  · exact (((toggle_merges_iff b.word bits j).mp merge) together).elim
  · omega

/-- Each additional toggle can increase the circle count by at most one. -/
theorem extra_switches_bound_from (word : BraidWord n) (base : Fin word.length → Bool)
    (chosen extra : List (Fin word.length)) :
    componentCount (rows word (switchedCodeFrom base (extra ++ chosen))) ≤
      componentCount (rows word (switchedCodeFrom base chosen)) + extra.length := by
  induction extra with
  | nil => simp
  | cons i extra ih =>
    change componentCount (rows word (switchedCodeFrom base (i :: (extra ++ chosen)))) ≤ _
    by_cases repeated : i ∈ extra ++ chosen
    · have eq : switchedCodeFrom base (i :: (extra ++ chosen)) = switchedCodeFrom base (extra ++ chosen) := by
        funext k
        by_cases same : k = i <;> simp_all [switchedCodeFrom]
      rw [eq, List.length_cons]
      omega
    · rw [switchedFrom_cons base _ i repeated, List.length_cons]
      rcases toggle_count_cases word (switchedCodeFrom base (extra ++ chosen)) i with merge | split <;> omega

theorem extra_switches_bound (word : BraidWord n) (base : Bool)
    (chosen extra : List (Fin word.length)) :
    componentCount (rows word (switchedCode base (extra ++ chosen))) ≤
      componentCount (rows word (switchedCode base chosen)) + extra.length :=
  extra_switches_bound_from word (fun _ => base) chosen extra

/-- A state switching crossings in two distinct edge classes loses
four circles relative to the bound obtained by adding one per switch. -/
theorem distinct_corner_switches_bound (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (chosen : List (Fin b.word.length)) {i j : Fin b.word.length} (hi : i ∈ chosen) (hj : j ∈ chosen)
    (distinct : orderEdge (cornerEdge b.word base i) ≠ orderEdge (cornerEdge b.word base j)) :
    componentCount (rows b.word (switchedCode base chosen)) + 4 ≤
      componentCount (cornerRows b.word base) + chosen.length := by
  have different : j ≠ i := fun eq => distinct (congrArg (fun k => orderEdge (cornerEdge b.word base k)) eq.symm)
  have inRest := (List.mem_erase_of_ne different).mpr hj
  let tail := (chosen.erase i).erase j
  have perm : chosen.Perm (i :: j :: tail) :=
    (List.perm_cons_erase hi).trans ((List.perm_cons_erase inRest).cons i)
  have reordered : chosen.Perm (tail ++ [i,j]) := perm.trans (by
    change ([i,j] ++ tail).Perm (tail ++ [i,j])
    exact List.perm_append_comm)
  have code : switchedCode base chosen = switchedCode base (tail ++ [i,j]) := by
    funext k
    simp [switchedCode, reordered.mem_iff (a := k)]
  have size := perm.length_eq
  have keep := two_distinct_corner_switches_merge b base adequate i j distinct
  have extra := extra_switches_bound b.word base [i,j] tail
  rw [code]
  simp only [List.length_cons] at size
  omega

/-- The crossing coordinates at which a cube code differs from its corner. -/
def selectedCrossings {m : Nat} (base : Bool) (bits : Fin m → Bool) : List (Fin m) :=
  (List.finRange m).filter fun i => bits i != base

theorem mem_selectedCrossings {m : Nat} {base : Bool} {bits : Fin m → Bool} {i : Fin m} :
    i ∈ selectedCrossings base bits ↔ bits i ≠ base := by
  simp [selectedCrossings, bne_iff_ne]

theorem switchedCode_selectedCrossings {m : Nat} (base : Bool) (bits : Fin m → Bool) :
    switchedCode base (selectedCrossings base bits) = bits := by
  funext i
  simp only [switchedCode, mem_selectedCrossings]
  cases base <;> cases bits i <;> rfl

theorem selectedCrossings_length {m : Nat} (base : Bool) (bits : Fin m → Bool) :
    (selectedCrossings base bits).length = if base then m - codeHeight bits else codeHeight bits := by
  have mapped : (List.finRange m).map bits = List.ofFn bits := by
    simp only [List.finRange, List.map_ofFn, Function.comp_def]
  have height : codeHeight bits = ((List.finRange m).filter bits).length := by
    unfold codeHeight
    rw [← mapped, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [height]
  cases base with
  | false => simp [selectedCrossings]
  | true =>
    have same : (fun i => bits i != true) = (fun i => !(bits i)) := by funext i; cases bits i <;> rfl
    have length := (List.filter_append_perm bits (List.finRange m)).length_eq
    simp only [List.length_append, List.length_finRange] at length
    simp only [selectedCrossings, same, ite_true]
    omega

theorem componentCount_positive (rs : ResolvedRows n) : 0 < componentCount rs := by
  obtain ⟨_, member, _, _⟩ := marked_vertex_unique_block rs
  rw [← closedComponents_length]
  exact List.length_pos_of_mem member

theorem codeHeight_le {m : Nat} (bits : Fin m → Bool) : codeHeight bits ≤ m := by
  unfold codeHeight
  simpa only [List.length_ofFn] using (List.countP_le_length (l := List.ofFn bits) (p := id))

/-- A state switching crossings in different reduced edge classes
has zero contribution two quantum degrees inward from the adequate corner. -/
theorem labelCoefficient_second_eq_zero_of_distinct_switches (b : Braid) (base : Bool)
    (adequate : IsAdequateAt b base) (bits : Fin b.word.length → Bool) {i j : Fin b.word.length}
    (hi : bits i ≠ base) (hj : bits j ≠ base)
    (distinct : orderEdge (cornerEdge b.word base i) ≠ orderEdge (cornerEdge b.word base j)) :
    labelCoefficient (componentCount (rows b.word bits) - 1)
      ((if base then upperDegree b - 2 else lowerDegree b + 2) - quantumShift b.word (codeHeight bits)) = 0 := by
  have bound := distinct_corner_switches_bound b base adequate (selectedCrossings base bits)
    (mem_selectedCrossings.mpr hi) (mem_selectedCrossings.mpr hj) distinct
  rw [switchedCode_selectedCrossings, selectedCrossings_length] at bound
  have old := componentCount_positive (cornerRows b.word base)
  have switched := componentCount_positive (rows b.word bits)
  apply labelCoefficient_outside
  cases base
  · left
    simp only [Bool.false_eq_true, ite_false, lowerDegree, freeCircles_const_code, quantumShift, homologicalDegree]
    change 0 < componentCount (rows b.word (fun _ => false)) at old
    change componentCount (rows b.word bits) + 4 ≤
      componentCount (rows b.word (fun _ => false)) + codeHeight bits at bound
    omega
  · right
    simp only [ite_true, upperDegree, freeCircles_const_code, quantumShift, homologicalDegree]
    change 0 < componentCount (rows b.word (fun _ => true)) at old
    change componentCount (rows b.word bits) + 4 ≤
      componentCount (rows b.word (fun _ => true)) + (b.word.length - codeHeight bits) at bound
    have height := codeHeight_le bits
    omega

/-- When a nonconstant state's circle count reaches the single-class
bound, its label multiplicity at the second coefficient is one. -/
theorem labelCoefficient_second_eq_one_of_count (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool)
    (count : componentCount (rows b.word bits) + 2 =
      componentCount (cornerRows b.word base) + (selectedCrossings base bits).length) :
    labelCoefficient (componentCount (rows b.word bits) - 1)
      ((if base then upperDegree b - 2 else lowerDegree b + 2) - quantumShift b.word (codeHeight bits)) = 1 := by
  rw [selectedCrossings_length] at count
  have height := codeHeight_le bits
  have old := componentCount_positive (cornerRows b.word base)
  have switched := componentCount_positive (rows b.word bits)
  let free := componentCount (rows b.word bits) - 1
  have degree : (if base then upperDegree b - 2 else lowerDegree b + 2) -
      quantumShift b.word (codeHeight bits) = if base then (free : Int) else -(free : Int) := by
    cases base
    · simp only [Bool.false_eq_true, ite_false, lowerDegree, freeCircles_const_code, quantumShift, homologicalDegree]
      change componentCount (rows b.word bits) + 2 =
        componentCount (rows b.word (fun _ => false)) + codeHeight bits at count
      change 0 < componentCount (rows b.word (fun _ => false)) at old
      dsimp [free]
      omega
    · simp only [ite_true, upperDegree, freeCircles_const_code, quantumShift, homologicalDegree]
      change componentCount (rows b.word bits) + 2 =
        componentCount (rows b.word (fun _ => true)) + (b.word.length - codeHeight bits) at count
      change 0 < componentCount (rows b.word (fun _ => true)) at old
      dsimp [free]
      omega
  rw [degree]
  cases base
  · exact (labelCoefficient_endpoints free).1
  · exact (labelCoefficient_endpoints free).2

end Jones.Khovanov.Adequacy
