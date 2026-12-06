import Proofs.KhovanovMirrorTrace

/-! Sum over the one or two incident circle labels of a saddle,
with the passive circles fixed by the opposite resolution. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube ComponentGraph ChainBasis ResolutionComponents SaddleEnumeration
open BraidSaddleConnectivity SmoothingOrientation BraidFaceQuotient CutPermutation
open BraidCubeDifferential (leftSource rightSource)
open BarNatanConcreteSaddles (splitAt splitAt_iff)
open IntegralIdempotents (keepsPassive)
open BasepointSaddle (circleLabels twoCircleLabels)

def incidentChoices (rs : ResolvedRows n) (a b : Vertex) : List (Bool × Bool) :=
  twoCircleLabels.filter fun p =>
    (!sameCircle rs a b || p.1 == p.2) &&
      (!sameCircle rs a mark || p.1) && (!sameCircle rs b mark || p.2)

private def fillIncident (rs : ResolvedRows n) (a b : Vertex) (background : Vertex → Bool)
    (p : Bool × Bool) (x : Vertex) : Bool :=
  if sameCircle rs a x then p.1 else if sameCircle rs b x then p.2 else background x

/-- On unchanged circles a passive assignment comes from a coloring
of the other resolution. -/
structure PassiveColor (rs : ResolvedRows n) (a b : Vertex) (background : Vertex → Bool) : Prop where
  leftGrid : a ∈ closedVertices n rs.length
  rightGrid : b ∈ closedVertices n rs.length
  marked : background mark = true
  padding : ∀ x ∉ closedVertices n rs.length, background x = false
  constant : ∀ {x y}, Connected (closedEdges rs) x y →
    sameCircle rs a x = false → sameCircle rs b x = false → background x = background y

private theorem grid_of_sameCircle (rs : ResolvedRows n) {a x : Vertex}
    (aGrid : a ∈ closedVertices n rs.length) (same : sameCircle rs a x = true) :
    x ∈ closedVertices n rs.length := by
  obtain ⟨c,hc,_,hx⟩ := (closedComponents_connected rs aGrid).mpr ((sameCircle_iff_connected rs aGrid).mp same)
  exact (closedComponents_flatten_perm rs).mem_iff.mp (List.mem_flatten.mpr ⟨c,hc,hx⟩)

private theorem fill_colors {rs : ResolvedRows n} {a b : Vertex} {background : Vertex → Bool}
    (frame : PassiveColor rs a b background) (p : Bool × Bool) :
    Coloring (closedEdges rs) (fillIncident rs a b background p) := by
  intro x y path
  have invariant (c : Vertex) (inside : c ∈ closedVertices n rs.length) :
      sameCircle rs c x = sameCircle rs c y := by
    apply Bool.eq_iff_iff.mpr
    rw [sameCircle_iff_connected rs inside, sameCircle_iff_connected rs inside]
    exact ⟨fun h => h.trans path, fun h => h.trans path.symm⟩
  unfold fillIncident
  rw [← invariant a frame.leftGrid, ← invariant b frame.rightGrid]
  cases ha : sameCircle rs a x
  · cases hb : sameCircle rs b x
    · exact frame.constant path ha hb
    · rfl
  · rfl

private theorem fill_padding {rs : ResolvedRows n} {a b : Vertex} {background : Vertex → Bool}
    (frame : PassiveColor rs a b background) (p : Bool × Bool) (x : Vertex)
    (outside : x ∉ closedVertices n rs.length) : fillIncident rs a b background p x = false := by
  have noA := Bool.eq_false_iff.mpr (fun h => outside (grid_of_sameCircle rs frame.leftGrid h))
  have noB := Bool.eq_false_iff.mpr (fun h => outside (grid_of_sameCircle rs frame.rightGrid h))
  simp [fillIncident, noA, noB, frame.padding x outside]

private theorem choice_marked {rs : ResolvedRows n} {a b : Vertex} {background : Vertex → Bool}
    (frame : PassiveColor rs a b background) {p : Bool × Bool} (choice : p ∈ incidentChoices rs a b) :
    fillIncident rs a b background p mark = true := by
  have allowed := (List.mem_filter.mp choice).2
  simp only [Bool.and_eq_true, Bool.or_eq_true] at allowed
  unfold fillIncident
  split
  · exact allowed.1.2.resolve_left (by simp_all)
  · split
    · exact allowed.2.resolve_left (by simp_all)
    · exact frame.marked

private theorem fill_at_sources {rs : ResolvedRows n} {a b : Vertex} {background : Vertex → Bool}
    (frame : PassiveColor rs a b background) {p : Bool × Bool} (choice : p ∈ incidentChoices rs a b) :
    fillIncident rs a b background p a = p.1 ∧ fillIncident rs a b background p b = p.2 := by
  have selfA := (sameCircle_iff_connected rs frame.leftGrid).mpr (.refl a)
  have selfB := (sameCircle_iff_connected rs frame.rightGrid).mpr (.refl b)
  have allowed := (List.mem_filter.mp choice).2
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at allowed
  exact ⟨by simp [fillIncident,selfA], by
    simp only [fillIncident,selfB,ite_true]
    split
    · exact allowed.1.1.resolve_left (by simp_all)
    · rfl⟩

private theorem fill_keeps_passive (rs : ResolvedRows n) (a b : Vertex) (background : Vertex → Bool)
    (p : Bool × Bool) : keepsPassive rs a b background (fillIncident rs a b background p) = true := by
  apply List.all_eq_true.mpr
  intro x _
  cases ha : sameCircle rs a x <;> cases hb : sameCircle rs b x <;> simp [fillIncident,ha,hb]

private theorem choice_of_labels {rs : ResolvedRows n} {a b : Vertex} {background : Vertex → Bool}
    (frame : PassiveColor rs a b background) {l : Labeling} (valid : l ∈ labelings (closedComponents rs)) :
    (vertexColor l a, vertexColor l b) ∈ incidentChoices rs a b := by
  have colors {x y : Vertex} (h : Connected (closedEdges rs) x y) :
      vertexColor l x = vertexColor l y := vertexColor_constant rs valid h
  refine List.mem_filter.mpr ⟨?_,?_⟩
  · cases vertexColor l a <;> cases vertexColor l b <;> decide
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have propagate (x : Vertex) (hx : x ∈ closedVertices n rs.length) :
        (!sameCircle rs x mark) = true ∨ vertexColor l x = true := by
      cases near : sameCircle rs x mark
      · exact .inl rfl
      · exact .inr ((colors ((sameCircle_iff_connected rs hx).mp near)).trans (vertexColor_mark rs valid))
    refine ⟨⟨?_,propagate a frame.leftGrid⟩,propagate b frame.rightGrid⟩
    cases joined : sameCircle rs a b
    · exact .inl rfl
    · exact .inr (colors ((sameCircle_iff_connected rs frame.leftGrid).mp joined))

private theorem fill_labels {rs : ResolvedRows n} {a b : Vertex} {background : Vertex → Bool}
    (frame : PassiveColor rs a b background) {l : Labeling} (valid : l ∈ labelings (closedComponents rs))
    (passive : keepsPassive rs a b background (vertexColor l) = true) :
    fillIncident rs a b background (vertexColor l a,vertexColor l b) = vertexColor l := by
  funext x
  unfold fillIncident
  split
  · rename_i h
    exact vertexColor_constant rs valid ((sameCircle_iff_connected rs frame.leftGrid).mp h)
  · rename_i notA
    split
    · rename_i h
      exact vertexColor_constant rs valid ((sameCircle_iff_connected rs frame.rightGrid).mp h)
    · rename_i notB
      by_cases inside : x ∈ closedVertices n rs.length
      · have test := List.all_eq_true.mp passive x inside
        simpa [notA,notB] using test
      · exact (frame.padding x inside).trans (vertexColor_outside rs valid inside).symm

private theorem sum_filter_indicator {α : Type} (ls : List α) (test : α → Bool) (f : α → Int) :
    ((ls.filter test).map f).sum = (ls.map fun x => if test x then f x else 0).sum := by
  induction ls with
  | nil => rfl
  | cons x ls ih => cases h : test x <;> simp [h,ih]

/-- Summing over the entire resolution with its passive labels fixed
is exactly summing the incident choices with multiplicity one. -/
theorem sum_for_incident_choices {rs : ResolvedRows n} {a b : Vertex} {background : Vertex → Bool}
    (frame : PassiveColor rs a b background) (f : Bool → Bool → Int) :
    ((labelings (closedComponents rs)).map fun l => if keepsPassive rs a b background (vertexColor l)
      then f (vertexColor l a) (vertexColor l b) else 0).sum =
      ((incidentChoices rs a b).map fun p => f p.1 p.2).sum := by
  let color := fillIncident rs a b background
  let build (p : Bool × Bool) := readColor (closedComponents rs) (color p)
  let fixed (l : Labeling) := keepsPassive rs a b background (vertexColor l)
  have choicesNodup : (incidentChoices rs a b).Nodup := (by decide : twoCircleLabels.Nodup).filter _
  have valid (p : Bool × Bool) (hp : p ∈ incidentChoices rs a b) :
      build p ∈ labelings (closedComponents rs) :=
    readColor_mem rs (fun {_ _} h => fill_colors frame p h) (choice_marked frame hp)
  have read (p : Bool × Bool) (hp : p ∈ incidentChoices rs a b) : vertexColor (build p) = color p :=
    vertexColor_readColor rs (fun {_ _} h => fill_colors frame p h) (choice_marked frame hp) (fill_padding frame p)
  have nodup : ((incidentChoices rs a b).map build).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ choicesNodup
    intro p q hp hq ne eq
    apply ne
    have same := (read p hp).symm.trans ((congrArg vertexColor eq).trans (read q hq))
    have pAt := fill_at_sources frame hp
    have qAt := fill_at_sources frame hq
    exact Prod.ext (pAt.1.symm.trans ((congrFun same a).trans qAt.1))
      (pAt.2.symm.trans ((congrFun same b).trans qAt.2))
  have permutation : ((incidentChoices rs a b).map build).Perm ((labelings (closedComponents rs)).filter fixed) := by
    apply (List.perm_ext_iff_of_nodup nodup ((labelings_nodup _).filter _)).mpr
    intro l
    constructor
    · rintro member
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
      exact List.mem_filter.mpr ⟨valid p hp, by
        change keepsPassive rs a b background (vertexColor (build p)) = true
        rw [read p hp]
        exact fill_keeps_passive rs a b background p⟩
    · intro member
      obtain ⟨validLabel, passive⟩ := List.mem_filter.mp member
      exact List.mem_map.mpr ⟨_, choice_of_labels frame validLabel,
        (congrArg (readColor (closedComponents rs)) (fill_labels frame validLabel passive)).trans
          (readColor_vertexColor rs validLabel)⟩
  rw [← sum_filter_indicator (labelings _) fixed, ← UnreducedCube.int_sum_perm _ permutation]
  apply congrArg List.sum
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p hp
  have readPair := fill_at_sources frame hp
  rw [read p hp]
  change f (fillIncident rs a b background p a) (fillIncident rs a b background p b) = f p.1 p.2
  rw [readPair.1, readPair.2]

/-- The trace contribution from the passive circle labels. -/
def passiveTraceTest (rs : ResolvedRows n) (a b : Vertex) (u v : Vertex → Bool) : Bool :=
  (closedVertices n rs.length).all (fun x => sameCircle rs a x || sameCircle rs b x || u x || v x)

theorem passiveTraceTest_symm (rs : ResolvedRows n) (a b : Vertex) (u v : Vertex → Bool) :
    passiveTraceTest rs a b u v = passiveTraceTest rs a b v u := by
  simp only [passiveTraceTest, Bool.or_assoc, Bool.or_comm (u _) (v _)]

theorem trace_factor {rs : ResolvedRows n} {a b : Vertex} {background u v : Vertex → Bool}
    (aGrid : a ∈ closedVertices n rs.length) (bGrid : b ∈ closedVertices n rs.length)
    (uColor : Coloring (closedEdges rs) u) (vColor : Coloring (closedEdges rs) v)
    (passive : keepsPassive rs a b background u = true) :
    (if ((closedVertices n rs.length).all fun x => u x || v x) then (1 : Int) else 0) =
      (if passiveTraceTest rs a b background v then 1 else 0) *
        tracePair (u a) (v a) * (if sameCircle rs a b then 1 else tracePair (u b) (v b)) := by
  have off (x : Vertex) (hx : x ∈ closedVertices n rs.length)
      (na : sameCircle rs a x = false) (nb : sameCircle rs b x = false) : background x = u x := by
    have test := List.all_eq_true.mp passive x hx
    simpa [na,nb] using test
  have read :
      ((closedVertices n rs.length).all fun x => u x || v x) =
        (passiveTraceTest rs a b background v && (u a || v a) &&
          (sameCircle rs a b || u b || v b)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.all_eq_true, passiveTraceTest]
    constructor
    · intro test
      refine ⟨⟨?_,test a aGrid⟩,?_⟩
      · intro x hx
        cases na : sameCircle rs a x <;> cases nb : sameCircle rs b x <;>
          simp [na,nb,off x hx, test x hx]
      · simp only [Bool.or_assoc]
        exact Bool.or_eq_true_iff.mpr (.inr (test b bGrid))
    · rintro ⟨⟨test,atA⟩,atB⟩ x hx
      cases nearA : sameCircle rs a x with
      | true =>
        have path := (sameCircle_iff_connected rs aGrid).mp nearA
        rw [← uColor path, ← vColor path]
        exact atA
      | false =>
        cases nearB : sameCircle rs b x with
        | true =>
          have path := (sameCircle_iff_connected rs bGrid).mp nearB
          rw [← uColor path, ← vColor path]
          cases joined : sameCircle rs a b
          · simpa [joined] using atB
          · have ab := (sameCircle_iff_connected rs aGrid).mp joined
            rw [← uColor ab, ← vColor ab]
            exact atA
        | false =>
          have applies := test x hx
          rw [nearA, nearB, Bool.false_or, off x hx nearA nearB] at applies
          exact applies
  rw [read]
  unfold tracePair
  simp only [Bool.or_assoc]
  generalize passiveTraceTest rs a b background v = x
  generalize (u a || v a) = y
  generalize sameCircle rs a b = z
  generalize (u b || v b) = h
  cases x <;> cases y <;> cases z <;> cases h <;> decide

theorem incidentChoices_separate (rs : ResolvedRows n) (a b : Vertex) (separate : sameCircle rs a b = false) :
    incidentChoices rs a b = fineChoices (sameCircle rs a mark) (sameCircle rs b mark) := by
  simp [incidentChoices, fineChoices, separate]

theorem incidentChoices_joined (rs : ResolvedRows n) (a b : Vertex)
    (joined : sameCircle rs a b = true) (marked : sameCircle rs a mark = sameCircle rs b mark) :
    incidentChoices rs a b = (markedChoices (sameCircle rs a mark)).map (fun z => (z,z)) := by
  unfold incidentChoices
  rw [joined, ← marked]
  cases sameCircle rs a mark <;> decide

end Jones.Khovanov.MirrorCube
