import Proofs.KhovanovUnreducedCube
import Proofs.BarNatanGeometricSaddles

/-! The passive circles are the same in both resolutions of an
unreduced saddle. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph ConcreteCube BraidSaddleConnectivity SmoothingOrientation ResolutionComponents
open BraidFaceQuotient ResolutionLabelDegree ChainBasis SaddleEnumeration
open BraidCubeDifferential (leftSource rightSource)

private theorem Bridge.cut_of_joined_of_unaffected (b : Bridge) {x y : Vertex}
    (path : Connected b.joined x y) (outside : ¬ b.Affected x) :
    Connected b.edges x y := by
  induction path with
  | refl => exact .refl _
  | edge h =>
    rcases List.mem_append.mp h with old | added
    · exact .edge old
    · cases List.mem_singleton.mp added
      exact (outside (.inl (.refl _))).elim
  | symm p ih => exact (ih (fun h => outside ((b.affected_join p).mp h))).symm
  | trans p q ih₁ ih₂ =>
    exact (ih₁ outside).trans (ih₂ (fun h => outside ((b.affected_join p).mpr h)))

private theorem Bridge.outside_cut (b : Bridge) (x : Vertex) :
    outsideSaddle b.edges b.a b.b x ↔ ¬ b.Affected x := by
  simp [outsideSaddle, Bridge.Affected, not_or]

private theorem Bridge.outside_join (b : Bridge) (x : Vertex) :
    outsideSaddle b.joined b.a b.b x ↔ ¬ b.Affected x := by
  constructor
  · rintro ⟨avoidA, avoidB⟩ (ha | hb)
    · exact avoidA (b.lift ha)
    · exact avoidB (b.lift hb)
  · intro outside
    exact ⟨fun h => outside ((b.affected_join h).mp (.inl (.refl _))),
      fun h => outside ((b.affected_join h).mp (.inr (.refl _)))⟩

/-- A saddle leaves every passive circle unchanged, including the
component containing a passive marked vertex. -/
theorem passive_circles_of_edge {n : Nat} {word : BraidWord n} (bits : Fin word.length → Bool)
    (i : Fin word.length) (enabled : bits i = false) :
    let old := graph (orientedRows word bits)
    let next := graph (orientedRows word (raise bits i))
    let u := leftSource word i
    let v := rightSource word i
    (∀ x, outsideSaddle old u v x ↔ outsideSaddle next u v x) ∧
      ∀ x y, outsideSaddle old u v x → (Connected old x y ↔ Connected next x y) := by
  let r := orientedRows word bits
  let row := atCrossing word bits i
  let b := switchBridge r (rowAt_spec word bits i)
  let changed := r.set i.val (row.1, !row.2)
  have nextRows : orientedRows word (raise bits i) = changed := BraidCubeDifferential.rows_raise word bits i enabled
  change (∀ x, outsideSaddle (graph r) b.a b.b x ↔
      outsideSaddle (graph (orientedRows word (raise bits i))) b.a b.b x) ∧
    ∀ x y, outsideSaddle (graph r) b.a b.b x →
      (Connected (graph r) x y ↔ Connected (graph (orientedRows word (raise bits i))) x y)
  rw [nextRows]
  have changeOutside (edges other : List Edge) (rel : ∀ x y, Connected edges x y ↔ Connected other x y)
      (x : Vertex) : outsideSaddle edges b.a b.b x ↔ outsideSaddle other b.a b.b x := by
    simp only [outsideSaddle, rel]
  have passives (x y : Vertex) (outside : ¬ b.Affected x) :
      Connected b.edges x y ↔ Connected b.joined x y :=
    ⟨b.lift, fun h => Bridge.cut_of_joined_of_unaffected b h outside⟩
  rcases switch_connectivity r (rowAt_spec word bits i) with ⟨old, next⟩ | ⟨old, next⟩
  · constructor
    · intro x
      exact (changeOutside _ _ old x).trans ((Bridge.outside_cut b x).trans
        ((Bridge.outside_join b x).symm.trans (changeOutside _ _ next x).symm))
    · intro x y outside
      have away := (changeOutside _ _ old x).mp outside
      exact (old x y).trans ((passives x y ((Bridge.outside_cut b x).mp away)).trans (next x y).symm)
  · constructor
    · intro x
      exact (changeOutside _ _ old x).trans ((Bridge.outside_join b x).trans
        ((Bridge.outside_cut b x).symm.trans (changeOutside _ _ next x).symm))
    · intro x y outside
      have away := (changeOutside _ _ old x).mp outside
      exact (old x y).trans ((passives x y ((Bridge.outside_join b x).mp away)).symm.trans (next x y).symm)

private theorem mark_in_incident (edges : List Edge) (u v : Vertex)
    (incident : ¬ outsideSaddle edges u v mark) :
    Connected edges mark u ∨ Connected edges mark v := by
  by_cases left : Connected edges mark u
  · exact Or.inl left
  · apply Or.inr
    apply Classical.byContradiction
    intro right
    exact incident ⟨fun path => left path.symm, fun path => right path.symm⟩

private theorem mark_in_joined (edges : List Edge) (u v : Vertex)
    (incident : ¬ outsideSaddle edges u v mark) (joined : Connected edges u v) :
    Connected edges mark u ∧ Connected edges mark v := by
  rcases mark_in_incident edges u v incident with left | right
  · exact ⟨left, left.trans joined⟩
  · exact ⟨right.trans joined.symm, right⟩

private theorem mark_in_one (edges : List Edge) (u v : Vertex)
    (incident : ¬ outsideSaddle edges u v mark) (separate : ¬ Connected edges u v) :
    (Connected edges mark u ∧ ¬ Connected edges mark v) ∨
      (¬ Connected edges mark u ∧ Connected edges mark v) := by
  rcases mark_in_incident edges u v incident with left | right
  · exact Or.inl ⟨left, fun other => separate (left.symm.trans other)⟩
  · exact Or.inr ⟨fun other => separate (other.symm.trans right), right⟩

private theorem same_mark_iff {n : Nat} (rows : ResolvedRows n) (x : Vertex) :
    sameCircle rows mark x = true ↔ Connected (closedEdges rows) mark x :=
  sameCircle_iff_connected rows (by simp [mem_closedVertices, mark])

private theorem mark_one_on_marked_circle {n : Nat} {word : BraidWord n} (s : ConcreteCube.State word)
    {x : Vertex} (onMark : Connected (closedEdges (rows word s.bits)) mark x) :
    color (s, false) x = false ∧ s.color x = true := by
  constructor
  · change (if sameCircle (rows word s.bits) mark x then false else s.color x) = false
    rw [ite_eq_left ((same_mark_iff _ _).mpr onMark)]
  · exact (s.colored onMark).symm.trans s.marked

private theorem mark_one_off_marked_circle {n : Nat} {word : BraidWord n} (s : ConcreteCube.State word)
    {x : Vertex} (notOnMark : ¬ Connected (closedEdges (rows word s.bits)) mark x) :
    color (s, false) x = s.color x := by
  change (if sameCircle (rows word s.bits) mark x then false else s.color x) = s.color x
  rw [ite_eq_right (fun test => notOnMark ((same_mark_iff _ _).mp test))]

open FourTailFaces (saddleRule)

private theorem ordinary_mark_one_rule {n : Nat} {word : BraidWord n}
    (s t : ConcreteCube.State word) (i : Fin word.length)
    (enabled : s.bits i = false) (bits : t.bits = raise s.bits i) :
    let u := leftSource word i
    let v := rightSource word i
    let isSplit := sameCircle (rows word s.bits) u v
    saddleRule isSplit (color (s, false) u) (color (s, false) v) (color (t, false) u) (color (t, false) v) =
      saddleRule isSplit (s.color u) (s.color v) (t.color u) (t.color v) := by
  let u := leftSource word i
  let v := rightSource word i
  let old := closedEdges (rows word s.bits)
  let next := closedEdges (rows word t.bits)
  let isSplit := sameCircle (rows word s.bits) u v
  change saddleRule isSplit (color (s, false) u) (color (s, false) v) (color (t, false) u) (color (t, false) v) =
      saddleRule isSplit (s.color u) (s.color v) (t.color u) (t.color v)
  have passive : outsideSaddle old u v mark ↔ outsideSaddle next u v mark := by
    change outsideSaddle old u v mark ↔ outsideSaddle (closedEdges (rows word t.bits)) u v mark
    rw [bits]
    exact (passive_circles_of_edge s.bits i enabled).1 mark
  by_cases away : outsideSaddle old u v mark
  · have awayNext := passive.mp away
    rw [mark_one_off_marked_circle s (fun h => away.1 h.symm),
      mark_one_off_marked_circle s (fun h => away.2 h.symm),
      mark_one_off_marked_circle t (fun h => awayNext.1 h.symm),
      mark_one_off_marked_circle t (fun h => awayNext.2 h.symm)]
  · have atNext : ¬ outsideSaddle next u v mark := fun h => away (passive.mpr h)
    have splitTest : isSplit = true ↔ Connected old u v := sameCircle_iff_connected _ (leftSource_mem word s.bits i)
    have switched : Connected next u v ↔ ¬ Connected old u v := by
      change Connected (graph (BraidCubeDifferential.rows word t.bits)) u v ↔ ¬Connected old u v
      rw [bits]
      change Connected (graph (BraidCubeDifferential.rows word (CubeSigns.raise s.bits i))) u v ↔ ¬Connected old u v
      rw [BraidCubeDifferential.rows_raise word s.bits i enabled]
      exact BarNatanGeometricSaddles.connected_sources_after_switch _ (rowAt_spec word s.bits i)
    by_cases split : Connected old u v
    · have input := mark_in_joined old u v away split
      have atU := mark_one_on_marked_circle s input.1
      have atV := mark_one_on_marked_circle s input.2
      rw [splitTest.mpr split, atU.1, atU.2, atV.1, atV.2]
      rcases mark_in_one next u v atNext (fun h => (switched.mp h) split) with left | right
      · have out := mark_one_on_marked_circle t left.1
        rw [out.1, out.2, mark_one_off_marked_circle t left.2]
        cases t.color v <;> decide
      · have out := mark_one_on_marked_circle t right.2
        rw [out.1, out.2, mark_one_off_marked_circle t right.1]
        cases t.color u <;> decide
    · have merge : isSplit = false := Bool.eq_false_iff.mpr (fun h => split (splitTest.mp h))
      have output := mark_in_joined next u v atNext (switched.mpr split)
      have atU := mark_one_on_marked_circle t output.1
      have atV := mark_one_on_marked_circle t output.2
      rw [merge, atU.1, atU.2, atV.1, atV.2]
      rcases mark_in_one old u v away split with left | right
      · have input := mark_one_on_marked_circle s left.1
        rw [input.1, input.2, mark_one_off_marked_circle s left.2]
        cases s.color v <;> decide
      · have input := mark_one_on_marked_circle s right.2
        rw [input.1, input.2, mark_one_off_marked_circle s right.1]
        cases s.color u <;> decide

private theorem ordinary_mark_one_allowed {n : Nat} {word : BraidWord n}
    (s t : ConcreteCube.State word) (i : Fin word.length)
    (enabled : s.bits i = false) (bits : t.bits = raise s.bits i) :
    allowed (rows word s.bits) (leftSource word i) (rightSource word i) (color (s, false)) (color (t, false)) =
      allowed (rows word s.bits) (leftSource word i) (rightSource word i) s.color t.color := by
  let r := rows word s.bits
  let next := rows word t.bits
  let u := leftSource word i
  let v := rightSource word i
  have passive (x : Vertex) (outside : outsideSaddle (closedEdges r) u v x) :
      Connected (closedEdges r) mark x ↔ Connected (closedEdges next) mark x := by
    change Connected (closedEdges r) mark x ↔ Connected (closedEdges (rows word t.bits)) mark x
    rw [bits]
    have same := (passive_circles_of_edge s.bits i enabled).2 x mark outside
    exact ⟨fun h => ((same.mp h.symm)).symm, fun h => ((same.mpr h.symm)).symm⟩
  have sameOnPassive :
      (∀ x, outsideSaddle (closedEdges r) u v x → color (s, false) x = color (t, false) x) ↔
      (∀ x, outsideSaddle (closedEdges r) u v x → s.color x = t.color x) := by
    have compare (x : Vertex) (outside : outsideSaddle (closedEdges r) u v x) :
        color (s, false) x = color (t, false) x ↔ s.color x = t.color x := by
      by_cases marked : Connected (closedEdges r) mark x
      · rcases mark_one_on_marked_circle s marked with ⟨old, old'⟩
        rcases mark_one_on_marked_circle t ((passive x outside).mp marked) with ⟨new, new'⟩
        rw [old, old', new, new']
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rw [mark_one_off_marked_circle s marked,
          mark_one_off_marked_circle t (fun h => marked ((passive x outside).mpr h))]
    exact ⟨fun h x outside => (compare x outside).mp (h x outside),
      fun h x outside => (compare x outside).mpr (h x outside)⟩
  apply Bool.eq_iff_iff.mpr
  unfold allowed
  rw [allowedWith_iff saddleRule r (leftSource_mem word s.bits i) (rightSource_mem word s.bits i)
        (fun x hx => (padded (s, false) x (by simpa [r, rows] using hx)).trans
          (padded (t, false) x (by simpa [r, rows] using hx)).symm),
      allowedWith_iff saddleRule r (leftSource_mem word s.bits i) (rightSource_mem word s.bits i)
        (fun x hx => (s.padding x (by simpa [r, rows] using hx)).trans
          (t.padding x (by simpa [r, rows] using hx)).symm),
      sameOnPassive, ordinary_mark_one_rule s t i enabled bits]

/-- In the quotient by the marked-X subcomplex, the marked-1 diagonal
has the same edges as the ordinary reduced cube. -/
theorem edge_mark_one_iff {n : Nat} {word : BraidWord n} (s t : ConcreteCube.State word)
    (i : Fin word.length) : (t, false) ∈ edge i (s, false) ↔ t ∈ ConcreteCube.edge i s := by
  constructor
  · intro member
    obtain ⟨enabled, bits, allowed⟩ := (mem_edge_iff i (s, false) (t, false)).mp member
    have ordinary := (ordinary_mark_one_allowed s t i enabled bits).symm.trans allowed
    apply (ConcreteCube.mem_edge_iff i s t).mpr
    exact ⟨enabled, bits, ordinary⟩
  · intro member
    obtain ⟨enabled, bits, allowed⟩ := (ConcreteCube.mem_edge_iff i s t).mp member
    have ordinary := (ordinary_mark_one_allowed s t i enabled bits).trans allowed
    exact (mem_edge_iff i (s, false) (t, false)).mpr ⟨enabled, bits, ordinary⟩

theorem mark_one_edge {n : Nat} {word : BraidWord n} (s : ConcreteCube.State word) (i : Fin word.length) :
    ((edge i (s, false)).filter fun t => !t.2).Perm
      ((ConcreteCube.edge i s).map fun t => (t, false)) := by
  have mapped : ((ConcreteCube.edge i s).map fun t => (t, false)).Nodup :=
    List.pairwise_map.mpr ((ConcreteCube.edge_nodup i s).imp (fun ne eq => ne (congrArg Prod.fst eq)))
  apply (List.perm_ext_iff_of_nodup ((edge_nodup i (s, false)).filter _) mapped).mpr
  rintro ⟨t, label⟩
  cases label with
  | false => simp [edge_mark_one_iff]
  | true => simp

/-- A connecting edge can change the marked label only at an incident
circle. In that case the coefficient is the ordinary local saddle
coefficient for a marked-1 input and marked-X output. -/
theorem connecting_edge_iff {n : Nat} {word : BraidWord n} (s t : ConcreteCube.State word)
    (i : Fin word.length) (enabled : s.bits i = false) (bits : t.bits = raise s.bits i) :
    let r := rows word s.bits
    let u := leftSource word i
    let v := rightSource word i
    (t, true) ∈ edge i (s, false) ↔
      ¬ outsideSaddle (closedEdges r) u v mark ∧
      (∀ x, outsideSaddle (closedEdges r) u v x → s.color x = t.color x) ∧
      saddleRule (sameCircle r u v) (color (s, false) u) (color (s, false) v) (t.color u) (t.color v) = true := by
  let r := rows word s.bits
  let u := leftSource word i
  let v := rightSource word i
  let outside := outsideSaddle (closedEdges r) u v
  change (t, true) ∈ edge i (s, false) ↔
    ¬ outside mark ∧ (∀ x, outside x → s.color x = t.color x) ∧
      saddleRule (sameCircle r u v) (color (s, false) u) (color (s, false) v) (t.color u) (t.color v) = true
  rw [mem_edge_iff]
  change (s.bits i = false ∧ t.bits = raise s.bits i ∧
    allowed r u v (color (s, false)) (color (t, true)) = true) ↔ _
  simp only [enabled, bits, true_and, color_marked, allowed]
  rw [allowedWith_iff saddleRule r (leftSource_mem word s.bits i) (rightSource_mem word s.bits i)
    (fun x hx => (padded (s, false) x (by simpa [r, rows] using hx)).trans
      (t.padding x (by simpa [r, rows] using hx)).symm)]
  have passiveColors (incident : ¬ outside mark) (x : Vertex) (away : outside x) :
      color (s, false) x = s.color x :=
    mark_one_off_marked_circle s (fun h => incident
      ⟨fun path => away.1 (path.trans h), fun path => away.2 (path.trans h)⟩)
  constructor
  · rintro ⟨keep, coefficient⟩
    have incident : ¬ outside mark := by
      intro away
      exact Bool.false_ne_true ((color_mark (s, false)).symm.trans ((keep mark away).trans t.marked))
    exact ⟨incident, fun x away => (passiveColors incident x away).symm.trans (keep x away), coefficient⟩
  · rintro ⟨incident, keep, coefficient⟩
    exact ⟨fun x away => (passiveColors incident x away).trans (keep x away), coefficient⟩

end Jones.Khovanov.UnreducedCube
