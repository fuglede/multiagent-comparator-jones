import Proofs.KhovanovHomogeneousScalarComparison

/-! Read the unreduced bigraded rational table from the reduced binary
normal form when there is no 2-primary torsion. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph ConcreteCube ResolutionComponents BraidSaddleConnectivity
open CutPermutation ResolutionLabelDegree Pivot
open ChainBasis (mark closedComponents_nodup labelDegree labelDegree_eq_of_resolution mem_labelings_iff vertexColor_of_circle_of_projection)

variable {n : Nat} {word : BraidWord n}

/-- The unreduced state has the original signed cube height and includes
all circle labels in its quantum degree. -/
def bidegree (s : State word) : Int × Int := (s.1.bidegree.1, quantumDegree s)

def shiftMarked (markedX : Bool) (degree : Int × Int) : Int × Int :=
  (degree.1, degree.2 + labelWeight markedX)

private theorem totalWeight_change (cs : Components) (nd : cs.Nodup) {c : List Vertex}
    (hc : c ∈ cs) (u v : Vertex → Bool)
    (off : ∀ a ∈ cs, a ≠ c → blockWeight v a = blockWeight u a) :
    totalWeight cs v + blockWeight u c = totalWeight cs u + blockWeight v c := by
  induction cs with
  | nil => simp at hc
  | cons a rest ih =>
    have nd' := List.nodup_cons.mp nd
    simp only [totalWeight, List.map_cons, List.sum_cons]
    change blockWeight v a + totalWeight rest v + blockWeight u c =
      blockWeight u a + totalWeight rest u + blockWeight v c
    by_cases same : a = c
    · subst a
      have tail : totalWeight rest v = totalWeight rest u := by
        unfold totalWeight
        congr 1
        apply List.map_congr_left
        intro a ha
        exact off a (List.mem_cons_of_mem _ ha) (fun h => nd'.1 (h ▸ ha))
      omega
    · have he := off a List.mem_cons_self same
      have tail := ih nd'.2 ((List.mem_cons.mp hc).resolve_left (Ne.symm same))
        (fun a ha => off a (List.mem_cons_of_mem _ ha))
      omega

private theorem color_at (s : State word) (x : Vertex) :
    color s x = if SaddleEnumeration.sameCircle (rows word s.1.bits) mark x then s.2 else s.1.color x := rfl

private theorem reduced_label_totalWeight (s : ConcreteCube.State word) :
    labelDegree s.labels = totalWeight (closedComponents (rows word s.bits)) s.color + 1 := by
  classical
  have degree := labelDegree_eq_of_resolution (rows word s.bits) s.valid
  obtain ⟨projection, _⟩ := (mem_labelings_iff _ _).mp s.valid
  have count : (closedComponents (rows word s.bits)).countP (fun c => s.color (c.headD (0, 0))) =
      s.labels.countP Prod.snd := by
    rw [← projection, List.countP_map]
    apply List.countP_congr
    intro p hp
    have on : p.1 ∈ closedComponents (rows word s.bits) := projection ▸ List.mem_map_of_mem hp
    rw [Function.comp_apply]
    rw [show s.color (p.1.headD (0, 0)) = p.2 from
      vertexColor_of_circle_of_projection _ projection hp (block_head_mem (closedComponents_nonempty on))]
  rw [degree, totalWeight_eq_count, count, closedComponents_length]
  omega

/-- The marked-X inclusion shifts quantum degree down one, and the
marked-1 quotient shifts it up one. -/
theorem bidegree_eq_shiftMarked (s : State word) : bidegree s = shiftMarked s.2 s.1.bidegree := by
  classical
  let r := rows word s.1.bits
  let cs := closedComponents r
  have markGrid : mark ∈ closedVertices n r.length := by simp [r, rows, mark, mem_closedVertices]
  obtain ⟨c, hc, hmark, unique⟩ := closedComponents_unique_block r markGrid
  have weight := totalWeight_change cs (closedComponents_nodup r) hc s.1.color (color s) (by
    intro a ha away
    have head := block_head_mem (closedComponents_nonempty ha)
    have notMark : ¬ SaddleEnumeration.sameCircle r mark (a.headD (0, 0)) = true := by
      intro test
      have path := (SaddleEnumeration.sameCircle_iff_connected r markGrid).mp test
      have inA := (mem_component_iff_connected ha head).mpr path.symm
      exact away (unique a ha inA)
    rw [blockWeight, blockWeight, color_at]
    change labelWeight (if SaddleEnumeration.sameCircle r mark (a.headD (0, 0)) then s.2
      else s.1.color (a.headD (0, 0))) = _
    rw [ite_eq_right notMark])
  have markHead := block_head_mem (closedComponents_nonempty hc)
  have path := (mem_component_iff_connected hc hmark).mp markHead
  have source : blockWeight s.1.color c = -1 := by
    rw [blockWeight, ← s.1.colored path, s.1.marked]
    rfl
  have target : blockWeight (color s) c = labelWeight s.2 := by
    rw [blockWeight, ← (colored s) path, color_mark]
  rw [source, target] at weight
  refine Prod.ext rfl ?_
  change quantumShift word s.1.height + totalWeight cs (color s) =
    quantumShift word s.1.height + labelDegree s.1.labels + labelWeight s.2
  rw [reduced_label_totalWeight]
  dsimp only [cs, r] at weight ⊢
  omega

private theorem shiftMarked_injective (label : Bool) : Function.Injective (shiftMarked label) := by
  rintro ⟨i, q⟩ ⟨j, p⟩ equal
  have first := congrArg Prod.fst equal
  have second := congrArg Prod.snd equal
  exact Prod.ext first (by simpa [shiftMarked] using second)

/-- Changing one label from X to 1 raises quantum degree by two in the
same resolution. -/
theorem raisingCircle_bidegree {s t : State word} {c : List Vertex} (hc : c ∈ raisingCircles s t) :
    bidegree t = ((bidegree s).1, (bidegree s).2 + 2) := by
  obtain ⟨bits, circle, on, off⟩ := (mem_raisingCircles_iff_labels s t c).mp hc
  let r := rows word s.1.bits
  let cs := closedComponents r
  have weight := totalWeight_change cs (closedComponents_nodup r) circle (color s) (color t) (by
    intro a ha away
    have head := block_head_mem (closedComponents_nonempty ha)
    have disjoint : a.headD (0, 0) ∉ c := by
      intro both
      have grid := component_grid ha head
      have headGrid : a.headD (0, 0) ∈ closedVertices n r.length := by simpa [r, rows] using grid
      obtain ⟨_, _, _, unique⟩ := closedComponents_unique_block r headGrid
      exact away ((unique a ha head).trans (unique c circle both).symm)
    rw [blockWeight, blockWeight, off _ disjoint])
  have head := block_head_mem (closedComponents_nonempty circle)
  have value := on _ head
  rw [blockWeight, blockWeight, value.1, value.2] at weight
  change totalWeight cs (color t) + -1 = totalWeight cs (color s) + 1 at weight
  have height : t.1.height = s.1.height := congrArg codeHeight bits.symm
  apply Prod.ext
  · change homologicalDegree word t.1.height = homologicalDegree word s.1.height
    rw [height]
  · change quantumShift word t.1.height + totalWeight (closedComponents (rows word t.1.bits)) (color t) =
      quantumShift word s.1.height + totalWeight cs (color s) + 2
    rw [← bits, height]
    change quantumShift word s.1.height + totalWeight cs (color t) = _
    omega

private theorem include_supported {degree : Int × Int} {v : Vector (ConcreteCube.State word)}
    (support : supportedIn ConcreteCube.State.bidegree degree v) :
    supportedIn bidegree (shiftMarked true degree) (includeVector v) := by
  rintro ⟨s, label⟩ away
  cases label with
  | false => rfl
  | true =>
    change v s = false
    apply support s
    intro same
    exact away ((bidegree_eq_shiftMarked (s, true)).trans (congrArg (shiftMarked true) same))

private theorem lift_supported {degree : Int × Int} {v : Vector (ConcreteCube.State word)}
    (support : supportedIn ConcreteCube.State.bidegree degree v) :
    supportedIn bidegree (shiftMarked false degree) (liftVector v) := by
  rintro ⟨s, label⟩ away
  cases label with
  | true => rfl
  | false =>
    change v s = false
    apply support s
    intro same
    exact away ((bidegree_eq_shiftMarked (s, false)).trans (congrArg (shiftMarked false) same))

private theorem raiseLabels_supported {degree : Int × Int} {v : Vector (State word)}
    (support : supportedIn bidegree degree v) :
    supportedIn bidegree (degree.1, degree.2 + 2) (raiseLabels v) := by
  intro t away
  unfold raiseLabels
  rw [← Linearization.sum_false (states word)]
  apply Linearization.sum_congr
  intro s _
  by_cases absent : raisingCircles s t = []
  · simp [absent]
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ absent
    have different : bidegree s ≠ degree := fun same => away (by rw [raisingCircle_bidegree hc, same])
    simp [support s different]

private theorem markedSection_supported {degree : Int × Int} {v : Vector (ConcreteCube.State word)}
    (support : supportedIn ConcreteCube.State.bidegree degree v) :
    supportedIn bidegree (shiftMarked false degree) (markedSection v) := by
  have lifted := lift_supported support
  apply lifted.add
  have raised := raiseLabels_supported lifted
  have markShift : shiftMarked true (degree.1, degree.2 + 2) = shiftMarked false degree := by
    refine Prod.ext rfl ?_
    change degree.2 + 2 + -1 = degree.2 + 1
    omega
  rw [← markShift]
  apply include_supported
  intro t away
  apply raised (t, false)
  rw [bidegree_eq_shiftMarked]
  intro equality
  apply away
  apply shiftMarked_injective false
  apply Prod.ext
  · have i := congrArg (fun p : Int × Int => p.1) equality
    exact i
  · have q := congrArg Prod.snd equality
    change t.bidegree.2 + 1 = degree.2 + 1 + 2 at q
    change t.bidegree.2 + 1 = degree.2 + 2 + 1
    omega

private theorem map_zero_of_add {α β : Type} (f : Vector α → Vector β)
    (mapAdd : ∀ u v, f (add u v) = add (f u) (f v)) : f zero = zero := by
  have h := mapAdd zero zero
  rwa [add_self, add_self] at h

open IntegralRank

/-- The two marked summands send independent reduced binary classes to
independent unreduced binary classes, with their respective shifts. -/
theorem doubled_homogeneous_binary_cycles {k : Nat} {degree : Fin k → Int × Int}
    {family : Fin k → Vector (ConcreteCube.State word)}
    (support : ∀ i, supportedIn ConcreteCube.State.bidegree (degree i) (family i))
    (classes : IndependentBinaryCycles (LinearizedCube.complex word) family) :
    let degrees : Fin (k+k) → Int × Int := Fin.addCases (fun i => shiftMarked true (degree i)) (fun i => shiftMarked false (degree i))
    ∃ cycles : Fin (k+k) → Vector (State word),
      (∀ i, supportedIn bidegree (degrees i) (cycles i)) ∧ IndependentBinaryCycles (complex word) cycles := by
  let left (i : Fin k) := includeVector (family i)
  let right (i : Fin k) := markedSection (family i)
  have includeZero : includeVector (zero : Vector (ConcreteCube.State word)) = zero := by
    funext t
    exact Bool.and_false t.2
  have sectionZero := map_zero_of_add _ (markedSection_add (word := word))
  have addInclude (u v : Vector (ConcreteCube.State word)) :
      includeVector (add u v) = add (includeVector u) (includeVector v) := by
    funext t
    exact Bool.and_xor_distrib_left t.2 (u t.1) (v t.1)
  refine ⟨Fin.addCases left right, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using include_supported (support j)
    · simpa only [Fin.addCases_right] using markedSection_supported (support j)
  constructor
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left, left, include_chain, classes.1, includeZero]
    · simp only [Fin.addCases_right, right, markedSection_chain, classes.1, sectionZero]
  · intro coeff w rel
    change (complex word).d w = binaryCombination (Fin.addCases (fun i => includeVector (family i))
      (fun i => markedSection (family i))) coeff at rel
    rw [binaryCombination_addCases, binaryCombination_map _ includeZero addInclude,
      binaryCombination_map _ sectionZero markedSection_add] at rel
    have leftBoundary := congrArg markedRetraction rel
    rw [markedRetraction_chain, markedRetraction_add, markedRetraction_include,
      markedRetraction_section, add_zero] at leftBoundary
    have rightBoundary := congrArg quotientVector rel
    rw [quotient_chain] at rightBoundary
    change _ = add (quotientVector (includeVector _)) (quotientVector (markedSection _)) at rightBoundary
    rw [quotient_include, quotient_markedSection, zero_add] at rightBoundary
    have l := classes.2 _ _ leftBoundary
    have r := classes.2 _ _ rightBoundary
    funext i
    exact Fin.addCases (fun j => congrFun l j) (fun j => congrFun r j) i

private def nextDegree (q : Int × Int) : Int × Int := (q.1 + 1, q.2)

private theorem nextDegree_injective : Function.Injective nextDegree := by
  rintro ⟨i, q⟩ ⟨j, p⟩ same
  have h := congrArg (fun t : Int × Int => t.1) same
  change i + 1 = j + 1 at h
  have second := congrArg (fun t : Int × Int => t.2) same
  exact Prod.ext (by omega) second

/-- The nonzero signed matrix entries preserve quantum degree and raise
homological degree by one. -/
theorem edge_bidegree (i : Fin word.length) {s t : State word} (member : t ∈ edge i s) :
    bidegree t = ((bidegree s).1 + 1, (bidegree s).2) := by
  obtain ⟨enabled, bits, _⟩ := (mem_edge_iff i s t).mp member
  have height : t.1.height = s.1.height + 1 := by
    change codeHeight t.1.bits = codeHeight s.1.bits + 1
    rw [bits, codeHeight_raise _ _ enabled]
  refine Prod.ext ?_ (edge_preserves_quantum i member)
  change homologicalDegree word t.1.height = homologicalDegree word s.1.height + 1
  rw [height]
  simp only [homologicalDegree, Int.natCast_succ]
  omega

private theorem coefficient_bidegree_eq_zero (s t : State word)
    (wrong : bidegree t ≠ nextDegree (bidegree s)) : signedCoefficient s t = 0 :=
  signedCoefficient_zero_of_no_edge s t (fun i member => wrong (edge_bidegree i member))

open RationalFiltration (degreePart)

local notation "part" => degreePart bidegree

private theorem part_product [OfNat α 0] (mul : α → Int → α)
    (zeroLeft : ∀ a, mul 0 a = 0) (zeroRight : ∀ a, mul a 0 = 0)
    (q : Int × Int) (v : State word → α) (s t : State word) :
    mul (part q v s) (signedCoefficient s t) =
      if bidegree t = nextDegree q then mul (v s) (signedCoefficient s t) else 0 := by
  by_cases wrong : bidegree t ≠ nextDegree (bidegree s)
  · simp [coefficient_bidegree_eq_zero s t wrong, zeroRight]
  · have rightDegree := Classical.not_not.mp wrong
    rw [rightDegree]
    have same : nextDegree (bidegree s) = nextDegree q ↔ bidegree s = q :=
      ⟨fun h => nextDegree_injective h, congrArg nextDegree⟩
    by_cases source : bidegree s = q <;> simp [same, degreePart, source, zeroLeft]

private theorem part_map [OfNat α 0] (mul : α → Int → α)
    (zeroLeft : ∀ a, mul 0 a = 0) (zeroRight : ∀ a, mul a 0 = 0)
    (q : Int × Int) (v : State word → α) (t : State word) :
    (states word).map (fun s => mul (part q v s) (signedCoefficient s t)) =
      if bidegree t = nextDegree q then (states word).map (fun s => mul (v s) (signedCoefficient s t))
      else (states word).map (fun _ => 0) := by
  by_cases same : bidegree t = nextDegree q
  · rw [ite_eq_left same]
    apply List.map_congr_left
    intro s _
    simpa only [ite_eq_left same] using part_product mul zeroLeft zeroRight q v s t
  · rw [ite_eq_right same]
    apply List.map_congr_left
    intro s _
    simpa only [ite_eq_right same] using part_product mul zeroLeft zeroRight q v s t

private theorem signedDifferential_part (q : Int × Int) (v : State word → Int) :
    signedDifferential (part q v) = part (nextDegree q) (signedDifferential v) := by
  funext t
  unfold signedDifferential
  rw [part_map (· * ·) Int.zero_mul Int.mul_zero]
  by_cases same : bidegree t = nextDegree q <;> simp only [degreePart, same, ↓reduceIte, sum_const_zero]

/-- Every homogeneous unreduced binary cocycle lifts to an integral
cocycle in its bidegree when the boundary lattice is saturated at two. -/
theorem homogeneous_integral_cycle_lift (saturated : SaturatedAtTwo (signedDifferential (word := word)))
    (degree : Int × Int) (v : Vector (State word)) (closed : (complex word).d v = zero)
    (support : supportedIn bidegree degree v) :
    ∃ z, signedDifferential z = (fun _ => 0) ∧ modTwo z = v ∧ ∀ t, bidegree t ≠ degree → z t = 0 := by
  obtain ⟨w, wClosed, reduced⟩ := integral_cycle_lift_of_saturated saturated v closed
  refine ⟨part degree w, ?_, ?_, fun t away => ite_eq_right away⟩
  · rw [signedDifferential_part, wClosed]
    funext t
    simp [degreePart]
  · funext t
    by_cases same : bidegree t = degree
    · simpa only [modTwo, degreePart, ite_eq_left same] using congrFun reduced t
    · rw [support t same]
      change parity (part degree w t) = false
      rw [show part degree w t = 0 from ite_eq_right same]
      decide

private theorem rationalDifferential_part (q : Int × Int) (v : State word → Rat) :
    rationalDifferential (part q v) = part (nextDegree q) (rationalDifferential v) := by
  have zeroSum (l : List (State word)) : (l.map (fun _ => (0 : Rat))).sum = 0 := by
    induction l <;> simp_all [Rat.zero_add]
  funext t
  unfold rationalDifferential
  rw [part_map (fun (x : Rat) (z : Int) => x * (z : Rat)) (fun _ => Rat.zero_mul _)
    (fun x => by simp [Rat.mul_zero])]
  by_cases same : bidegree t = nextDegree q <;> simp only [degreePart, same, ↓reduceIte, zeroSum]

/-- In a homogeneous span relation the coefficients and the boundary
preimage may both be restricted to the indicated bidegrees. -/
theorem homogeneous_span_relation {r : Nat} {degree : Int × Int} {degrees : Fin r → Int × Int}
    {cycles : Fin r → State word → Rat} {v : State word → Rat}
    (homogeneous : ∀ i t, bidegree t ≠ degrees i → cycles i t = 0)
    (support : ∀ t, bidegree t ≠ degree → v t = 0)
    {c : Fin r → Rat} {w : State word → Rat}
    (relation : rationalDifferential w = RationalFiltration.sub v (rationalCombination cycles c)) :
    ∃ c' w', (∀ i, degrees i ≠ degree → c' i = 0) ∧
      (∀ t, bidegree t ≠ (degree.1 - 1, degree.2) → w' t = 0) ∧
      rationalDifferential w' = RationalFiltration.sub v (rationalCombination cycles c') :=
  RationalFiltration.homogeneous_span_relation bidegree (rationalLinear word) rationalDifferential_part
    homogeneous support relation

end Jones.Khovanov.UnreducedCube

namespace Jones.Khovanov.Reduction

open IntegralRank
open RationalFiltration (sub)

/-- The basis slots are the marked-X copy and the marked-1 copy of the
terminal reduced normal form, in that order. -/
def unreducedBasisDegree (b : Braid) :
    let k := (braidNormalForm b).terminal.nodes.length
    Fin (k+k) → Int × Int :=
  let terminal := (braidNormalForm b).terminal
  let degree (i : Fin terminal.nodes.length) := terminal.degree (terminal.nodes.get i)
  Fin.addCases (fun i => UnreducedCube.shiftMarked true (degree i))
    (fun i => UnreducedCube.shiftMarked false (degree i))

/-- The unreduced mod-two bidegree table, with multiplicities. -/
def unreducedHomologyDegrees (b : Braid) : BigradedBasis :=
  List.ofFn (unreducedBasisDegree b)

theorem unreducedHomologyDegrees_eq (b : Braid) : unreducedHomologyDegrees b =
    (homologyDegrees b).map (UnreducedCube.shiftMarked true) ++
      (homologyDegrees b).map (UnreducedCube.shiftMarked false) := by
  let terminal := (braidNormalForm b).terminal
  have roster : homologyDegrees b = List.ofFn (fun (i : Fin terminal.nodes.length) => terminal.degree (terminal.nodes.get i)) := by
    change terminal.nodes.map terminal.degree = _
    conv => lhs; rw [← List.ofFn_getElem (xs := terminal.nodes), List.map_ofFn]
    rfl
  rw [unreducedHomologyDegrees, List.ofFn_add, roster, List.map_ofFn, List.map_ofFn]
  have cast (i : Fin terminal.nodes.length) :
      Fin.castLE (Nat.le_add_right terminal.nodes.length terminal.nodes.length) i =
        Fin.castAdd terminal.nodes.length i := rfl
  simp only [unreducedBasisDegree, cast, Fin.addCases_right]
  dsimp only [terminal, Function.comp_apply]
  simp only [Fin.addCases_left]
  rfl

/-- The unreduced rational homology has a basis in the two marked
copies of the computed table, and it spans in each bidegree. -/
def HasUnreducedRationalBasisInComputedDegrees (b : Braid) : Prop :=
  let k := (braidNormalForm b).terminal.nodes.length
  ∃ cycles : Fin (k+k) → UnreducedCube.State b.word → Rat,
    UnreducedCube.IndependentRationalCycles b.word cycles ∧
    (∀ i t, UnreducedCube.bidegree t ≠ unreducedBasisDegree b i → cycles i t = 0) ∧
    ∀ q v, UnreducedCube.rationalDifferential v = (fun _ => 0) →
      (∀ t, UnreducedCube.bidegree t ≠ q → v t = 0) →
      ∃ c w, (∀ i, unreducedBasisDegree b i ≠ q → c i = 0) ∧
        (∀ t, UnreducedCube.bidegree t ≠ (q.1 - 1, q.2) → w t = 0) ∧
        UnreducedCube.rationalDifferential w = sub v (rationalCombination cycles c)

theorem hasUnreducedRationalBasisInComputedDegrees_of_saturated (b : Braid)
    (saturated : SaturatedAtTwo (UnreducedCube.signedDifferential (word := b.word))) :
    HasUnreducedRationalBasisInComputedDegrees b := by
  classical
  let r := braidNormalForm b
  let k := r.terminal.nodes.length
  obtain ⟨red, redSupport, redClasses⟩ := r.homogeneous_binary_basis
  obtain ⟨binary, support, classes⟩ := UnreducedCube.doubled_homogeneous_binary_cycles redSupport redClasses
  have lift (i : Fin (k+k)) := UnreducedCube.homogeneous_integral_cycle_lift saturated _ (binary i)
    (classes.1 i) (support i)
  let z (i : Fin (k+k)) := (lift i).choose
  have reduction (i : Fin (k+k)) : UnreducedCube.modTwo (z i) = binary i := (lift i).choose_spec.2.1
  have closed (i : Fin (k+k)) : UnreducedCube.signedDifferential (z i) = fun _ => 0 := (lift i).choose_spec.1
  have binaryClasses : IndependentBinaryCycles (UnreducedCube.complex b.word) (fun i => UnreducedCube.modTwo (z i)) := by
    rwa [funext reduction]
  have integral := saturated.independentCycles_of_modTwo (UnreducedCube.complex b.word)
    UnreducedCube.modTwo_signedDifferential z closed binaryClasses
  have independent := integral.rationalize (UnreducedCube.states b.word) UnreducedCube.mem_states
    (UnreducedCube.rationalLinear b.word) UnreducedCube.rationalize_signedDifferential
  let cycles (i : Fin (k+k)) (t : UnreducedCube.State b.word) : Rat := z i t
  have homogeneous (i : Fin (k+k)) (t : UnreducedCube.State b.word)
      (away : UnreducedCube.bidegree t ≠ unreducedBasisDegree b i) : cycles i t = 0 := by
    have vanishes : z i t = 0 := (lift i).choose_spec.2.2 t away
    simp [cycles, vanishes]
  refine ⟨cycles, independent, homogeneous, ?_⟩
  intro q v cocycle supported
  have count : (homologyDegrees b).length = k := by
    simp [homologyDegrees, r, k, FiniteComplex.degreeTable]
  have capacity (extended : Fin ((k+k)+1) → UnreducedCube.State b.word → Rat)
      (extendedClasses : UnreducedCube.IndependentRationalCycles b.word extended) : False := by
    have bound := unreduced_rational_rank_le_modTwo b extended extendedClasses
    omega
  obtain ⟨c, w, relation⟩ := IndependentRationalCycles.spans_of_rank_bound (d := UnreducedCube.rationalLinear b.word)
    independent capacity v cocycle
  exact UnreducedCube.homogeneous_span_relation homogeneous supported relation

/-- Reaching the mod-two total rank forces agreement in every
unreduced rational bidegree. -/
theorem hasUnreducedRationalBasisInComputedDegrees_of_rational_rank (b : Braid) {r : Nat}
    (cycles : Fin r → UnreducedCube.State b.word → Rat)
    (classes : UnreducedCube.IndependentRationalCycles b.word cycles)
    (large : 2 * (homologyDegrees b).length ≤ r) : HasUnreducedRationalBasisInComputedDegrees b :=
  hasUnreducedRationalBasisInComputedDegrees_of_saturated b (unreduced_saturated_at_two_of_rational_rank b cycles classes large)

end Jones.Khovanov.Reduction
