import Proofs.KhovanovPassiveRaising
import Proofs.KhovanovUnreducedCorrection

/-! Represent incident circles by saddle endpoints, with one
representative for the joined circle. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph ConcreteCube ResolutionComponents BraidFaceQuotient SaddleEnumeration
open BraidSaddleConnectivity SmoothingOrientation
open BraidCubeDifferential (leftSource rightSource)
open FourTailFaces (saddleRule)
open BarNatanConcreteSaddles (correctionRule)

variable {n : Nat} {word : BraidWord n}

theorem endpoints_joined_after_raise (bits : Fin word.length → Bool) (i : Fin word.length)
    (enabled : bits i = false) :
    sameCircle (rows word (raise bits i)) (leftSource word i) (rightSource word i) =
      !sameCircle (rows word bits) (leftSource word i) (rightSource word i) := by
  let u := leftSource word i
  let v := rightSource word i
  have switched : Connected (closedEdges (rows word (raise bits i))) u v ↔
      ¬ Connected (closedEdges (rows word bits)) u v := by
    change Connected (graph (BraidCubeDifferential.rows word (CubeSigns.raise bits i))) u v ↔
      ¬ Connected (graph (BraidCubeDifferential.rows word bits)) u v
    rw [BraidCubeDifferential.rows_raise word bits i enabled]
    exact BarNatanGeometricSaddles.connected_sources_after_switch _ (rowAt_spec word bits i)
  apply Bool.eq_iff_iff.mpr
  rw [sameCircle_iff_connected _ (leftSource_mem word (raise bits i) i), switched]
  change (¬ Connected (closedEdges (rows word bits)) u v) ↔ (!sameCircle (rows word bits) u v) = true
  rw [← sameCircle_iff_connected _ (leftSource_mem word bits i)]
  cases sameCircle (rows word bits) u v <;> decide

/-- Use the left endpoint for a joined circle, and both endpoints for
the two separated circles. The list depends only on the resolution. -/
def incidentRepresentatives (bits : Fin word.length → Bool) (i : Fin word.length) : List Vertex :=
  if sameCircle (rows word bits) (leftSource word i) (rightSource word i) then
    [leftSource word i]
  else [leftSource word i, rightSource word i]

private theorem representative_eq_endpoint (bits : Fin word.length → Bool) (i : Fin word.length)
    {x : Vertex} (hx : x ∈ incidentRepresentatives bits i) :
    x = leftSource word i ∨ x = rightSource word i := by
  unfold incidentRepresentatives at hx
  split at hx <;> simp_all

private theorem representative_grid (bits : Fin word.length → Bool) (i : Fin word.length)
    {x : Vertex} (hx : x ∈ incidentRepresentatives bits i) :
    x ∈ closedVertices n (rows word bits).length := by
  rcases representative_eq_endpoint bits i hx with rfl | rfl
  · exact leftSource_mem word bits i
  · exact rightSource_mem word bits i

private theorem representative_not_outside (bits : Fin word.length → Bool) (i : Fin word.length)
    {x : Vertex} (hx : x ∈ incidentRepresentatives bits i) : ¬ outsideEdge bits i x := by
  intro away
  rcases representative_eq_endpoint bits i hx with rfl | rfl
  · exact away.1 (.refl _)
  · exact away.2 (.refl _)

private theorem incidentRepresentatives_nodup (bits : Fin word.length → Bool) (i : Fin word.length) :
    (incidentRepresentatives bits i).Nodup := by
  unfold incidentRepresentatives
  split
  · simp
  · rename_i separated
    have distinct : leftSource word i ≠ rightSource word i := by
      intro eq
      apply separated
      apply (sameCircle_iff_connected _ (leftSource_mem word bits i)).mpr
      rw [← eq]
      exact .refl _
    simp [distinct]

/-- A circle is incident precisely when it contains a representative.
It then contains exactly one representative. -/
theorem incident_component_iff (bits : Fin word.length → Bool) (i : Fin word.length)
    {circle : List Vertex} (hc : circle ∈ closedComponents (rows word bits)) :
    (¬ ∀ x ∈ circle, outsideEdge bits i x) ↔
      ∃ z ∈ incidentRepresentatives bits i, z ∈ circle ∧
        ∀ y ∈ incidentRepresentatives bits i, y ∈ circle → y = z := by
  classical
  let u := leftSource word i
  let v := rightSource word i
  let r := rows word bits
  have source : sameCircle r u v = true ↔ Connected (closedEdges r) u v :=
    sameCircle_iff_connected _ (leftSource_mem word bits i)
  have witness : (¬ ∀ x ∈ circle, outsideEdge bits i x) ↔ u ∈ circle ∨ v ∈ circle := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro noEndpoint
      apply h
      intro x hx
      exact ⟨fun p => noEndpoint (.inl ((mem_component_iff_connected hc hx).mpr p.symm)),
        fun p => noEndpoint (.inr ((mem_component_iff_connected hc hx).mpr p.symm))⟩
    · intro h outside
      rcases h with hu | hv
      · exact (outside u hu).1 (.refl _)
      · exact (outside v hv).2 (.refl _)
  rw [witness]
  change u ∈ circle ∨ v ∈ circle ↔ ∃ z ∈ incidentRepresentatives bits i, z ∈ circle ∧
    ∀ y ∈ incidentRepresentatives bits i, y ∈ circle → y = z
  unfold incidentRepresentatives
  change (u ∈ circle ∨ v ∈ circle) ↔ ∃ z ∈ (if sameCircle r u v then [u] else [u, v]), z ∈ circle ∧
    ∀ y ∈ (if sameCircle r u v then [u] else [u, v]), y ∈ circle → y = z
  split
  · rename_i joined
    have same : v ∈ circle → u ∈ circle := fun hv =>
      (mem_component_iff_connected hc hv).mpr (source.mp joined).symm
    simpa using (or_iff_left_of_imp same)
  · rename_i separated
    have distinct (hu : u ∈ circle) (hv : v ∈ circle) : False :=
      separated (source.mpr ((mem_component_iff_connected hc hu).mp hv))
    constructor
    · rintro (hu | hv)
      · refine ⟨u, by simp, hu, ?_⟩
        intro y hy hc'
        rcases (by simpa using hy : y = u ∨ y = v) with rfl | rfl
        · rfl
        · exact (distinct hu hc').elim
      · refine ⟨v, by simp, hv, ?_⟩
        intro y hy hc'
        rcases (by simpa using hy : y = u ∨ y = v) with rfl | rfl
        · exact (distinct hc' hv).elim
        · rfl
    · rintro ⟨z, hz, hzCircle, _⟩
      rcases (by simpa using hz : z = u ∨ z = v) with rfl | rfl
      · exact .inl hzCircle
      · exact .inr hzCircle

/-- Within an incident circle the representative determines membership
and therefore the effect of replacing its label. -/
theorem representative_circle_test (bits : Fin word.length → Bool) (i : Fin word.length)
    {circle : List Vertex} (hc : circle ∈ closedComponents (rows word bits))
    {z : Vertex} (hz : z ∈ incidentRepresentatives bits i) (hzCircle : z ∈ circle) (x : Vertex) :
    sameCircle (rows word bits) z x = true ↔ x ∈ circle :=
  (sameCircle_iff_connected _ (representative_grid bits i hz)).trans
    (mem_component_iff_connected hc hzCircle).symm

private def replaceLabel (bits : Fin word.length → Bool) (z : Vertex) (label : Bool)
    (c : Vertex → Bool) : Vertex → Bool :=
  fun x => if sameCircle (rows word bits) z x then label else c x

private theorem raising_at_representative (i : Fin word.length) {s t : State word} {circle : List Vertex}
    (raising : circle ∈ raisingCircles s t) {z : Vertex}
    (hz : z ∈ incidentRepresentatives s.1.bits i) (hzCircle : z ∈ circle) :
    color s z = true ∧ color t z = false ∧
      color t = replaceLabel s.1.bits z false (color s) ∧
      color s = replaceLabel t.1.bits z true (color t) := by
  obtain ⟨bits, hc, on, off⟩ := (mem_raisingCircles_iff_labels s t circle).mp raising
  refine ⟨(on z hzCircle).1, (on z hzCircle).2, funext ?_, funext ?_⟩
  · intro x
    by_cases hx : x ∈ circle
    · rw [replaceLabel, ite_eq_left ((representative_circle_test s.1.bits i hc hz hzCircle x).mpr hx)]
      exact (on x hx).2
    · rw [replaceLabel, ite_eq_right (fun test => hx ((representative_circle_test s.1.bits i hc hz hzCircle x).mp test))]
      exact (off x hx).symm
  · intro x
    rw [← bits]
    by_cases hx : x ∈ circle
    · rw [replaceLabel, ite_eq_left ((representative_circle_test s.1.bits i hc hz hzCircle x).mpr hx)]
      exact (on x hx).1
    · rw [replaceLabel, ite_eq_right (fun test => hx ((representative_circle_test s.1.bits i hc hz hzCircle x).mp test))]
      exact off x hx

private theorem replaceLabel_eq_on_passive (bits : Fin word.length → Bool) (i : Fin word.length)
    {z : Vertex} (hz : z ∈ incidentRepresentatives bits i) (label : Bool) (c : Vertex → Bool)
    {x : Vertex} (hx : outsideEdge bits i x) : replaceLabel bits z label c x = c x := by
  rw [replaceLabel]
  apply ite_eq_right
  intro test
  have conn := (sameCircle_iff_connected _ (representative_grid bits i hz)).mp test
  rcases representative_eq_endpoint bits i hz with rfl | rfl
  · exact hx.1 conn
  · exact hx.2 conn

private def localOrdinary (bits : Fin word.length → Bool) (i : Fin word.length)
    (input output : Vertex → Bool) : Bool :=
  let u := leftSource word i
  let v := rightSource word i
  saddleRule (sameCircle (rows word bits) u v) (input u) (input v) (output u) (output v)

/-- The incident contribution before the saddle is entirely determined
by testing the ordinary coefficient with the chosen input label raised. -/
theorem incident_before_exists_iff (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    {z : Vertex} (hz : z ∈ incidentRepresentatives s.1.bits i) :
    (∃ p ∈ raiseBeforeSaddle i s t, z ∈ p.2) ↔
      color s z = true ∧ (∀ x, outsideEdge s.1.bits i x → color s x = color t x) ∧
      localOrdinary s.1.bits i (replaceLabel s.1.bits z false (color s)) (color t) = true := by
  constructor
  · rintro ⟨⟨r, c⟩, path, hzCircle⟩
    obtain ⟨edge', raising⟩ := (mem_raiseBeforeSaddle i s t r c).mp path
    have same := ((mem_raisingCircles_iff s r c).mp raising).1
    obtain ⟨label, _, paint, _⟩ := raising_at_representative i raising hz hzCircle
    obtain ⟨_, _, keep, coeff⟩ := (ordinary_edge_iff_labels i r t).mp edge'
    rw [← same, paint] at keep coeff
    exact ⟨label, fun x hx => (replaceLabel_eq_on_passive s.1.bits i hz false (color s) hx).symm.trans
      (keep x hx), coeff⟩
  · rintro ⟨label, keep, coeff⟩
    obtain ⟨c, hc, hzCircle, _⟩ := closedComponents_unique_block (rows word s.1.bits) (representative_grid s.1.bits i hz)
    obtain ⟨r, raising, _⟩ := existsUnique_raiseOn s c hc
      (fun x hx => (colored s ((mem_component_iff_connected hc hzCircle).mp hx)).symm.trans label)
    have same := ((mem_raisingCircles_iff s r c).mp raising).1
    have paint := (raising_at_representative i raising hz hzCircle).2.2.1
    refine ⟨(r, c), (mem_raiseBeforeSaddle i s t r c).mpr ⟨?_, raising⟩, hzCircle⟩
    apply (ordinary_edge_iff_labels i r t).mpr
    rw [← same, paint]
    exact ⟨enabled, bits, fun x hx => (replaceLabel_eq_on_passive s.1.bits i hz false (color s) hx).trans
      (keep x hx), coeff⟩

/-- In the other composition, test the ordinary coefficient with the
unique predecessor of the raised output label. -/
theorem incident_after_exists_iff (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    {z : Vertex} (hz : z ∈ incidentRepresentatives t.1.bits i) :
    (∃ p ∈ raiseAfterSaddle i s t, z ∈ p.2) ↔
      color t z = false ∧ (∀ x, outsideEdge s.1.bits i x → color s x = color t x) ∧
      localOrdinary s.1.bits i (color s) (replaceLabel t.1.bits z true (color t)) = true := by
  have passiveOnTarget {x : Vertex} (hx : outsideEdge s.1.bits i x) : outsideEdge t.1.bits i x := by
    rw [bits]
    exact (passive_circles_of_edge s.1.bits i enabled).1 x |>.mp hx
  constructor
  · rintro ⟨⟨r, c⟩, path, hzCircle⟩
    obtain ⟨edge', raising⟩ := (mem_raiseAfterSaddle i s t r c).mp path
    have same := ((mem_raisingCircles_iff r t c).mp raising).1
    obtain ⟨_, label, _, paint⟩ := raising_at_representative i raising (by rwa [same]) hzCircle
    obtain ⟨_, _, keep, coeff⟩ := (ordinary_edge_iff_labels i s r).mp edge'
    rw [paint] at keep coeff
    exact ⟨label, fun x hx => (keep x hx).trans
      (replaceLabel_eq_on_passive t.1.bits i hz true (color t) (passiveOnTarget hx)), coeff⟩
  · rintro ⟨label, keep, coeff⟩
    obtain ⟨c, hc, hzCircle, _⟩ := closedComponents_unique_block (rows word t.1.bits) (representative_grid t.1.bits i hz)
    obtain ⟨r, raising, _⟩ := existsUnique_beforeRaise t c hc
      (fun x hx => (colored t ((mem_component_iff_connected hc hzCircle).mp hx)).symm.trans label)
    have same := ((mem_raisingCircles_iff r t c).mp raising).1
    have paint := (raising_at_representative i raising (by rwa [same]) hzCircle).2.2.2
    refine ⟨(r, c), (mem_raiseAfterSaddle i s t r c).mpr ⟨?_, raising⟩, hzCircle⟩
    apply (ordinary_edge_iff_labels i s r).mpr
    rw [same, paint]
    exact ⟨enabled, bits, fun x hx => (keep x hx).trans
      (replaceLabel_eq_on_passive t.1.bits i hz true (color t) (passiveOnTarget hx)).symm, coeff⟩

private theorem unique_before_path (i : Fin word.length) (s t : State word) (z : Vertex)
    {a b : State word × List Vertex} (ha : a ∈ raiseBeforeSaddle i s t) (hb : b ∈ raiseBeforeSaddle i s t)
    (az : z ∈ a.2) (bz : z ∈ b.2) : a = b := by
  obtain ⟨r, c⟩ := a
  obtain ⟨r', c'⟩ := b
  have aRaise := ((mem_raiseBeforeSaddle i s t r c).mp ha).2
  have bRaise := ((mem_raiseBeforeSaddle i s t r' c').mp hb).2
  obtain ⟨_, ac, on, _⟩ := (mem_raisingCircles_iff s r c).mp aRaise
  have bc := ((mem_raisingCircles_iff s r' c').mp bRaise).2.1
  have grid : z ∈ closedVertices n (rows word s.1.bits).length := by simpa [rows] using component_grid ac az
  obtain ⟨_, _, _, unique⟩ := closedComponents_unique_block (rows word s.1.bits) grid
  have same := (unique c ac az).trans (unique c' bc bz).symm
  subst c'
  obtain ⟨_, _, uniqueRaise⟩ := existsUnique_raiseOn s c ac on
  exact Prod.ext ((uniqueRaise r aRaise).trans (uniqueRaise r' bRaise).symm) rfl

private theorem unique_after_path (i : Fin word.length) (s t : State word) (z : Vertex)
    {a b : State word × List Vertex} (ha : a ∈ raiseAfterSaddle i s t) (hb : b ∈ raiseAfterSaddle i s t)
    (az : z ∈ a.2) (bz : z ∈ b.2) : a = b := by
  obtain ⟨r, c⟩ := a
  obtain ⟨r', c'⟩ := b
  have aRaise := ((mem_raiseAfterSaddle i s t r c).mp ha).2
  have bRaise := ((mem_raiseAfterSaddle i s t r' c').mp hb).2
  obtain ⟨ab, ac, on, _⟩ := (mem_raisingCircles_iff_labels r t c).mp aRaise
  obtain ⟨bb, bc, _, _⟩ := (mem_raisingCircles_iff_labels r' t c').mp bRaise
  rw [ab] at ac
  rw [bb] at bc
  have grid : z ∈ closedVertices n (rows word t.1.bits).length := by simpa [rows] using component_grid ac az
  obtain ⟨_, _, _, unique⟩ := closedComponents_unique_block (rows word t.1.bits) grid
  have same := (unique c ac az).trans (unique c' bc bz).symm
  subst c'
  obtain ⟨_, _, uniqueRaise⟩ := existsUnique_beforeRaise t c ac (fun x hx => (on x hx).2)
  exact Prod.ext ((uniqueRaise r aRaise).trans (uniqueRaise r' bRaise).symm) rfl

/-- Restrict a composition to its incident-circle contributions. -/
noncomputable def incidentPaths (bits : Fin word.length → Bool) (i : Fin word.length)
    (paths : List (State word × List Vertex)) : List (State word × List Vertex) := by
  classical
  exact paths.filter fun p => decide (¬ ∀ x ∈ p.2, outsideEdge bits i x)

private theorem mem_incidentPaths (bits : Fin word.length → Bool) (i : Fin word.length)
    (paths : List (State word × List Vertex)) (p : State word × List Vertex) :
    p ∈ incidentPaths bits i paths ↔ p ∈ paths ∧ ¬ ∀ x ∈ p.2, outsideEdge bits i x := by
  classical
  simp [incidentPaths]

private theorem incident_count (bits : Fin word.length → Bool) (i : Fin word.length)
    (paths : List (State word × List Vertex)) (nd : paths.Nodup)
    (component : ∀ p ∈ paths, p.2 ∈ closedComponents (rows word bits))
    (uniquePath : ∀ z a b, a ∈ paths → b ∈ paths → z ∈ a.2 → z ∈ b.2 → a = b)
    (keep : Vertex → Bool)
    (criterion : ∀ z ∈ incidentRepresentatives bits i, (∃ p ∈ paths, z ∈ p.2) ↔ keep z = true) :
    (incidentPaths bits i paths).length = ((incidentRepresentatives bits i).filter keep).length := by
  classical
  let reps := (incidentRepresentatives bits i).filter keep
  have witness (z : {z // z ∈ reps}) : ∃ p ∈ paths, z.val ∈ p.2 := by
    have hz := List.mem_filter.mp z.property
    exact (criterion z.val hz.1).mpr hz.2
  let chosen (z : {z // z ∈ reps}) := (witness z).choose
  have chosen_spec (z : {z // z ∈ reps}) : chosen z ∈ paths ∧ z.val ∈ (chosen z).2 := (witness z).choose_spec
  let selected := reps.attach.map chosen
  have selectedNodup : selected.Nodup := by
    apply List.pairwise_map.mpr
    have base := (incidentRepresentatives_nodup bits i).filter keep
    have attached : reps.attach.Pairwise (fun a b => a.val ≠ b.val) := by
      apply (List.pairwise_map (f := Subtype.val)).mp
      rw [show (reps.attach.map Subtype.val) = reps from by
        simpa [List.map_id_fun] using (List.attach_map_val (l := reps) (f := id))]
      exact base
    apply attached.imp
    intro a b ne eq
    have h := chosen_spec a
    have h' := chosen_spec b
    rw [← eq] at h'
    obtain ⟨z, _, _, unique⟩ := (incident_component_iff bits i (component (chosen a) h.1)).mp
      (fun away => representative_not_outside bits i (List.mem_filter.mp a.property).1 (away _ h.2))
    exact ne ((unique a.val (List.mem_filter.mp a.property).1 h.2).trans
      (unique b.val (List.mem_filter.mp b.property).1 h'.2).symm)
  have incidentNodup : (incidentPaths bits i paths).Nodup := List.Nodup.sublist List.filter_sublist nd
  have perm : (incidentPaths bits i paths).Perm selected := by
    apply (List.perm_ext_iff_of_nodup incidentNodup selectedNodup).mpr
    intro p
    rw [mem_incidentPaths]
    constructor
    · rintro ⟨pIn, affected⟩
      obtain ⟨z, hz, zp, _⟩ := (incident_component_iff bits i (component p pIn)).mp affected
      let a : {z // z ∈ reps} := ⟨z, List.mem_filter.mpr ⟨hz, (criterion z hz).mp ⟨p, pIn, zp⟩⟩⟩
      exact List.mem_map.mpr ⟨a, List.mem_attach _ _,
        uniquePath z (chosen a) p (chosen_spec a).1 pIn (chosen_spec a).2 zp⟩
    · intro pIn
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp pIn
      obtain ⟨path, atCircle⟩ := chosen_spec a
      exact ⟨path, fun away => representative_not_outside bits i (List.mem_filter.mp a.property).1
        (away _ atCircle)⟩
  simpa only [selected, List.length_map, List.length_attach] using perm.length_eq

/-- The incident matrix coefficient before the saddle is counted by
evaluating the Boolean Frobenius rule on its input representatives. -/
theorem incident_before_count (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    (keep : ∀ x, outsideEdge s.1.bits i x → color s x = color t x) :
    (incidentPaths s.1.bits i (raiseBeforeSaddle i s t)).length =
      ((incidentRepresentatives s.1.bits i).filter fun z => color s z &&
        localOrdinary s.1.bits i (replaceLabel s.1.bits z false (color s)) (color t)).length := by
  apply incident_count _ _ _ (raiseBeforeSaddle_nodup i s t)
  · rintro ⟨r, c⟩ h
    exact ((mem_raisingCircles_iff s r c).mp ((mem_raiseBeforeSaddle i s t r c).mp h).2).2.1
  · exact fun z _ _ => unique_before_path i s t z
  · intro z hz
    rw [incident_before_exists_iff i s t enabled bits hz]
    rw [Bool.and_eq_true]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, keep, h.2⟩⟩

/-- The incident matrix coefficient after the saddle is counted by
evaluating the Boolean Frobenius rule on its output representatives. -/
theorem incident_after_count (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    (keep : ∀ x, outsideEdge s.1.bits i x → color s x = color t x) :
    (incidentPaths t.1.bits i (raiseAfterSaddle i s t)).length =
      ((incidentRepresentatives t.1.bits i).filter fun z => !color t z &&
        localOrdinary s.1.bits i (color s) (replaceLabel t.1.bits z true (color t))).length := by
  apply incident_count _ _ _ (raiseAfterSaddle_nodup i s t)
  · rintro ⟨r, c⟩ h
    obtain ⟨same, hc, _⟩ := (mem_raisingCircles_iff r t c).mp ((mem_raiseAfterSaddle i s t r c).mp h).2
    simpa only [← same] using hc
  · exact fun z _ _ => unique_after_path i s t z
  · intro z hz
    rw [incident_after_exists_iff i s t enabled bits hz]
    rw [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, keep, h.2⟩⟩

private theorem split_passive_incident (i : Fin word.length) (s : State word)
    (paths : List (State word × List Vertex)) :
    (passivePaths i s paths).length + (incidentPaths s.1.bits i paths).length = paths.length := by
  classical
  unfold passivePaths incidentPaths
  induction paths with
  | nil => simp
  | cons p rest ih =>
    rw [List.filter_cons, List.filter_cons]
    by_cases h : ∀ x ∈ p.2, outsideEdge s.1.bits i x
    · rw [ite_eq_left (decide_eq_true h), ite_eq_right (fun test => (of_decide_eq_true test) h),
        List.length_cons, List.length_cons]
      omega
    · rw [ite_eq_right (fun test => h (of_decide_eq_true test)), ite_eq_left (decide_eq_true h),
        List.length_cons, List.length_cons]
      omega

private theorem incidentPaths_after (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    (paths : List (State word × List Vertex)) :
    incidentPaths s.1.bits i paths = incidentPaths t.1.bits i paths := by
  classical
  rw [bits]
  unfold incidentPaths
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  apply not_congr
  exact ⟨fun h x hx => (passive_circles_of_edge s.1.bits i enabled).1 x |>.mp (h x hx),
    fun h x hx => (passive_circles_of_edge s.1.bits i enabled).1 x |>.mpr (h x hx)⟩

/-- The first correction has the sign of a merge and the opposite sign
at a split, before the edge's cube orientation sign is applied. -/
def localSignedCorrection (i : Fin word.length) (s t : State word) : Int :=
  if correctionCoefficient i s t then
    if sameCircle (rows word s.1.bits) (leftSource word i) (rightSource word i) then -1 else 1
  else 0

private theorem local_correction_of_keep (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    (keep : ∀ x, outsideEdge s.1.bits i x → color s x = color t x) :
    correctionCoefficient i s t =
      correctionRule (sameCircle (rows word s.1.bits) (leftSource word i) (rightSource word i))
        (color s (leftSource word i)) (color s (rightSource word i))
        (color t (leftSource word i)) (color t (rightSource word i)) := by
  apply Bool.eq_iff_iff.mpr
  rw [correctionCoefficient_iff, allowedWith_iff _ _
    (leftSource_mem word s.1.bits i) (rightSource_mem word s.1.bits i)]
  · exact ⟨fun h => h.2.2.2, fun h => ⟨enabled, bits, keep, h⟩⟩
  · intro x hx
    exact (padded s x (by simpa [rows] using hx)).trans
      (padded t x (by simpa [rows] using hx)).symm

private theorem sameCircle_at_self (r : ResolvedRows n) {x : Vertex}
    (hx : x ∈ closedVertices n r.length) : sameCircle r x x = true :=
  (sameCircle_iff_connected r hx).mpr (.refl _)

private theorem sameCircle_at_symm (r : ResolvedRows n) {u v : Vertex}
    (hu : u ∈ closedVertices n r.length) (hv : v ∈ closedVertices n r.length) :
    sameCircle r v u = sameCircle r u v := by
  apply Bool.eq_iff_iff.mpr
  rw [sameCircle_iff_connected r hv, sameCircle_iff_connected r hu]
  exact ⟨Connected.symm, Connected.symm⟩

private theorem length_filter_single (a : Vertex) (p : Vertex → Bool) :
    ([a].filter p).length = if p a then 1 else 0 := by
  cases h : p a <;> simp [h]

private theorem length_filter_pair (a b : Vertex) (p : Vertex → Bool) :
    ([a, b].filter p).length = (if p a then 1 else 0) + (if p b then 1 else 0) := by
  cases h : p a <;> cases h' : p b <;> simp [h, h']

private theorem incident_difference_of_keep (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    (keep : ∀ x, outsideEdge s.1.bits i x → color s x = color t x) :
    ((incidentPaths s.1.bits i (raiseBeforeSaddle i s t)).length : Int) =
      ((incidentPaths t.1.bits i (raiseAfterSaddle i s t)).length : Int) +
        2 * localSignedCorrection i s t := by
  let u := leftSource word i
  let v := rightSource word i
  let r := rows word s.1.bits
  let r' := rows word t.1.bits
  have swap : sameCircle r' u v = !sameCircle r u v := by
    dsimp [r', r, u, v]
    rw [bits, endpoints_joined_after_raise s.1.bits i enabled]
  have hu : sameCircle r u u = true := sameCircle_at_self r (leftSource_mem word s.1.bits i)
  have hu' : sameCircle r' u u = true := sameCircle_at_self r' (leftSource_mem word t.1.bits i)
  have hv : sameCircle r v v = true := sameCircle_at_self r (rightSource_mem word s.1.bits i)
  have hv' : sameCircle r' v v = true := sameCircle_at_self r' (rightSource_mem word t.1.bits i)
  have huv : sameCircle r v u = sameCircle r u v :=
    sameCircle_at_symm r (leftSource_mem word s.1.bits i) (rightSource_mem word s.1.bits i)
  have huv' : sameCircle r' v u = sameCircle r' u v :=
    sameCircle_at_symm r' (leftSource_mem word t.1.bits i) (rightSource_mem word t.1.bits i)
  rw [incident_before_count i s t enabled bits keep, incident_after_count i s t enabled bits keep,
    localSignedCorrection, local_correction_of_keep i s t enabled bits keep]
  change (((if sameCircle r u v then [u] else [u, v]).filter fun z =>
    color s z && saddleRule (sameCircle r u v)
      (if sameCircle r z u then false else color s u) (if sameCircle r z v then false else color s v)
      (color t u) (color t v)).length : Int) =
    (((if sameCircle r' u v then [u] else [u, v]).filter fun z =>
    !color t z && saddleRule (sameCircle r u v) (color s u) (color s v)
      (if sameCircle r' z u then true else color t u) (if sameCircle r' z v then true else color t v)).length : Int) +
      2 * (if correctionRule (sameCircle r u v) (color s u) (color s v) (color t u) (color t v) then
        if sameCircle r u v then -1 else 1 else 0)
  cases h : sameCircle r u v with
  | false =>
    have nextJoined : sameCircle r' u v = true := swap.trans (by rw [h]; rfl)
    have same : color t u = color t v := colored t
      ((sameCircle_iff_connected r' (leftSource_mem word t.1.bits i)).mp nextJoined)
    simp only [h, nextJoined, Bool.false_eq_true, ite_false, ite_true, length_filter_single, length_filter_pair]
    simp [hu, hu', hv, huv, h, same]
    cases color s u <;> cases color s v <;> cases color t v <;> decide
  | true =>
    have same : color s u = color s v := colored s
      ((sameCircle_iff_connected r (leftSource_mem word s.1.bits i)).mp h)
    have nextSeparate : sameCircle r' u v = false := swap.trans (by rw [h]; rfl)
    simp only [h, nextSeparate, Bool.false_eq_true, ite_false, ite_true, length_filter_single, length_filter_pair]
    simp [hu, hu', hv', huv', nextSeparate, same]
    cases color s v <;> cases color t u <;> cases color t v <;> decide

private theorem incident_zero_of_mismatch (i : Fin word.length) (s t : State word)
    (enabled : s.1.bits i = false) (bits : t.1.bits = raise s.1.bits i)
    (mismatch : ¬ ∀ x, outsideEdge s.1.bits i x → color s x = color t x) :
    incidentPaths s.1.bits i (raiseBeforeSaddle i s t) = [] ∧
      incidentPaths t.1.bits i (raiseAfterSaddle i s t) = [] ∧
      localSignedCorrection i s t = 0 := by
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_, List.eq_nil_iff_forall_not_mem.mpr ?_, ?_⟩
  · rintro ⟨r, c⟩ h
    obtain ⟨path, affected⟩ := (mem_incidentPaths _ i _ _).mp h
    have raising := ((mem_raiseBeforeSaddle i s t r c).mp path).2
    have hc := ((mem_raisingCircles_iff s r c).mp raising).2.1
    obtain ⟨z, hz, on, _⟩ := (incident_component_iff _ i hc).mp affected
    exact mismatch ((incident_before_exists_iff i s t enabled bits hz).mp ⟨(r, c), path, on⟩).2.1
  · rintro ⟨r, c⟩ h
    obtain ⟨path, affected⟩ := (mem_incidentPaths _ i _ _).mp h
    have raising := ((mem_raiseAfterSaddle i s t r c).mp path).2
    obtain ⟨same, hc, _, _⟩ := (mem_raisingCircles_iff r t c).mp raising
    rw [same] at hc
    obtain ⟨z, hz, on, _⟩ := (incident_component_iff _ i hc).mp affected
    exact mismatch ((incident_after_exists_iff i s t enabled bits hz).mp ⟨(r, c), path, on⟩).2.1
  · have zero : correctionCoefficient i s t = false := Bool.eq_false_iff.mpr (fun h => by
      have allowed := ((correctionCoefficient_iff i s t).mp h).2.2
      have keep := (allowedWith_iff correctionRule _ (leftSource_mem word s.1.bits i)
        (rightSource_mem word s.1.bits i) (fun x hx => (padded s x (by simpa [rows] using hx)).trans
          (padded t x (by simpa [rows] using hx)).symm)).mp allowed
      exact mismatch keep.1)
    simp [localSignedCorrection, zero]

/-- The two compositions with one saddle differ by twice its signed
local correction, for every pair of actual braid enhancements. -/
theorem saddle_raising_counts (i : Fin word.length) (s t : State word) :
    ((raiseBeforeSaddle i s t).length : Int) =
      ((raiseAfterSaddle i s t).length : Int) + 2 * localSignedCorrection i s t := by
  by_cases valid : s.1.bits i = false ∧ t.1.bits = raise s.1.bits i
  · have pre := split_passive_incident i s (raiseBeforeSaddle i s t)
    have post := split_passive_incident i s (raiseAfterSaddle i s t)
    rw [incidentPaths_after i s t valid.1 valid.2] at post
    have passive := passive_contributions_equal i s t
    have incident : ((incidentPaths s.1.bits i (raiseBeforeSaddle i s t)).length : Int) =
        ((incidentPaths t.1.bits i (raiseAfterSaddle i s t)).length : Int) + 2 * localSignedCorrection i s t := by
      by_cases keep : ∀ x, outsideEdge s.1.bits i x → color s x = color t x
      · exact incident_difference_of_keep i s t valid.1 valid.2 keep
      · obtain ⟨preZero, postZero, correctionZero⟩ := incident_zero_of_mismatch i s t valid.1 valid.2 keep
        simp [preZero, postZero, correctionZero]
    omega
  · have pre : raiseBeforeSaddle i s t = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      rintro ⟨r, c⟩ h
      obtain ⟨step, raising⟩ := (mem_raiseBeforeSaddle i s t r c).mp h
      have same := ((mem_raisingCircles_iff s r c).mp raising).1
      obtain ⟨enabled, bits, _⟩ := (mem_edge_iff i r t).mp step
      rw [← same] at enabled bits
      exact valid ⟨enabled, bits⟩)
    have post : raiseAfterSaddle i s t = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      rintro ⟨r, c⟩ h
      obtain ⟨step, raising⟩ := (mem_raiseAfterSaddle i s t r c).mp h
      have same := ((mem_raisingCircles_iff r t c).mp raising).1
      obtain ⟨enabled, bits, _⟩ := (mem_edge_iff i s r).mp step
      exact valid ⟨enabled, same.symm.trans bits⟩)
    have zero : correctionCoefficient i s t = false := Bool.eq_false_iff.mpr (fun h => by
      obtain ⟨enabled, bits, _⟩ := (correctionCoefficient_iff i s t).mp h
      exact valid ⟨enabled, bits⟩)
    simp [pre, post, localSignedCorrection, zero]

end Jones.Khovanov.UnreducedCube
