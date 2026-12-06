import Proofs.KhovanovMirrorTraceSaddle

/-! The trace matrix interchanges the unsigned specialized saddle
with the reverse saddle. The cube sign is inserted afterwards. -/

namespace Jones.Khovanov.MirrorCube

open ConcreteCube ComponentGraph ChainBasis ResolutionComponents SaddleEnumeration
open BraidSaddleConnectivity SmoothingOrientation BraidFaceQuotient CutPermutation
open BraidCubeDifferential (leftSource rightSource)
open BarNatanConcreteSaddles (splitAt splitAt_iff)
open IntegralIdempotents (keepsPassive preservesPassive localRule signedEdge)

variable {n : Nat} {w : BraidWord n}

private structure SaddleTraceFrame (i : Fin w.length) (fine coarse : State w) : Prop where
  separate : splitAt i fine = false
  joined : splitAt i coarse = true
  incidence : ∀ x,
    (sameCircle (rows w fine.bits) (leftSource w i) x || sameCircle (rows w fine.bits) (rightSource w i) x) =
      (sameCircle (rows w coarse.bits) (leftSource w i) x || sameCircle (rows w coarse.bits) (rightSource w i) x)
  passive : ∀ x y, sameCircle (rows w fine.bits) (leftSource w i) x = false →
    sameCircle (rows w fine.bits) (rightSource w i) x = false →
    (Connected (closedEdges (rows w fine.bits)) x y ↔ Connected (closedEdges (rows w coarse.bits)) x y)

private theorem saddle_frame (i : Fin w.length) (s t : State w) (enabled : s.bits i = false)
    (raised : t.bits = raise s.bits i) : SaddleTraceFrame i s t ∨ SaddleTraceFrame i t s := by
  let a := leftSource w i
  let b := rightSource w i
  let r := rows w s.bits
  let p := rows w t.bits
  have sources := UnreducedCube.passive_circles_of_edge s.bits i enabled
  change ((∀ x, outsideSaddle (closedEdges r) a b x ↔ outsideSaddle (closedEdges (rows w (raise s.bits i))) a b x) ∧
    ∀ x y, outsideSaddle (closedEdges r) a b x →
      (Connected (closedEdges r) x y ↔ Connected (closedEdges (rows w (raise s.bits i))) x y)) at sources
  rw [← raised] at sources
  have outside (rs : ResolvedRows n) (ha : a ∈ closedVertices n rs.length) (hb : b ∈ closedVertices n rs.length)
      (x : Vertex) : (sameCircle rs a x || sameCircle rs b x) = false ↔ outsideSaddle (closedEdges rs) a b x := by
    simp only [Bool.or_eq_false_iff, outsideSaddle, ← sameCircle_iff_connected rs ha, ← sameCircle_iff_connected rs hb]
    exact ⟨fun h => ⟨Bool.eq_false_iff.mp h.1, Bool.eq_false_iff.mp h.2⟩,
      fun h => ⟨Bool.eq_false_iff.mpr h.1, Bool.eq_false_iff.mpr h.2⟩⟩
  have gridR := outside r (leftSource_mem w s.bits i) (rightSource_mem w s.bits i)
  have gridP := outside p (leftSource_mem w t.bits i) (rightSource_mem w t.bits i)
  have incidence (x : Vertex) : (sameCircle r a x || sameCircle r b x) = (sameCircle p a x || sameCircle p b x) := by
    have same := (gridR x).trans ((sources.1 x).trans (gridP x).symm)
    generalize (sameCircle r a x || sameCircle r b x) = left at same ⊢
    generalize (sameCircle p a x || sameCircle p b x) = right at same ⊢
    cases left <;> cases right <;> simp_all
  have passive (x y : Vertex) (off : (sameCircle r a x || sameCircle r b x) = false) :=
    sources.2 x y ((gridR x).mp off)
  have switch : splitAt i t = true ↔ ¬splitAt i s = true := by
    rw [splitAt_iff, splitAt_iff, BarNatanConcreteSaddles.orientedRows_raised i s t enabled raised]
    exact BarNatanGeometricSaddles.connected_sources_after_switch _ (rowAt_spec w s.bits i)
  cases separate : splitAt i s with
  | false =>
    exact .inl ⟨separate, switch.mpr (fun h => Bool.false_ne_true (separate.symm.trans h)), incidence,
      fun x y ha hb => passive x y (Bool.or_eq_false_iff.mpr ⟨ha,hb⟩)⟩
  | true =>
    have off : splitAt i t = false := Bool.eq_false_iff.mpr (fun h => (switch.mp h) separate)
    exact .inr ⟨off,separate,fun x => (incidence x).symm,fun x y ha hb => by
      have offR : (sameCircle r a x || sameCircle r b x) = false :=
        (incidence x).trans (Bool.or_eq_false_iff.mpr ⟨ha,hb⟩)
      exact (passive x y offR).symm⟩

private theorem SaddleTraceFrame.fine_background {i : Fin w.length} {fine coarse : State w}
    (frame : SaddleTraceFrame i fine coarse) :
    PassiveColor (rows w fine.bits) (leftSource w i) (rightSource w i) coarse.color := by
  refine ⟨leftSource_mem _ _ _,rightSource_mem _ _ _,coarse.marked,?_,?_⟩
  · intro x outside
    exact coarse.padding x (by simpa only [rows,List.length_map,orientedRows_length] using outside)
  · intro x y path ha hb
    exact coarse.colored ((frame.passive x y ha hb).mp path)

private theorem SaddleTraceFrame.coarse_background {i : Fin w.length} {fine coarse : State w}
    (frame : SaddleTraceFrame i fine coarse) :
    PassiveColor (rows w coarse.bits) (leftSource w i) (rightSource w i) fine.color := by
  refine ⟨leftSource_mem _ _ _,rightSource_mem _ _ _,fine.marked,?_,?_⟩
  · intro x outside
    exact fine.padding x (by simpa only [rows,List.length_map,orientedRows_length] using outside)
  · intro x y path ha hb
    have outside := (frame.incidence x).trans (Bool.or_eq_false_iff.mpr ⟨ha,hb⟩)
    exact fine.colored ((frame.passive x y (Bool.or_eq_false_iff.mp outside).1
      (Bool.or_eq_false_iff.mp outside).2).mpr path)

private theorem SaddleTraceFrame.keepsPassive {i : Fin w.length} {fine coarse : State w}
    (frame : SaddleTraceFrame i fine coarse) (u v : Vertex → Bool) :
    keepsPassive (rows w fine.bits) (leftSource w i) (rightSource w i) u v =
      keepsPassive (rows w coarse.bits) (leftSource w i) (rightSource w i) u v := by
  unfold IntegralIdempotents.keepsPassive
  have len (s : State w) : (rows w s.bits).length = w.length := by
    simp only [rows,List.length_map,orientedRows_length]
  rw [len fine, len coarse]
  apply congrArg (List.all _)
  funext x
  rw [← frame.incidence x]

private theorem SaddleTraceFrame.passiveTrace {i : Fin w.length} {fine coarse : State w}
    (frame : SaddleTraceFrame i fine coarse) (u v : Vertex → Bool) :
    passiveTraceTest (rows w fine.bits) (leftSource w i) (rightSource w i) u v =
      passiveTraceTest (rows w coarse.bits) (leftSource w i) (rightSource w i) u v := by
  unfold passiveTraceTest
  have len (s : State w) : (rows w s.bits).length = w.length := by
    simp only [rows,List.length_map,orientedRows_length]
  rw [len fine, len coarse]
  apply congrArg (List.all _)
  funext x
  rw [← frame.incidence x]

private def stateFromLabels (bits : Fin w.length → Bool)
    (l : {l : Labeling // l ∈ labelings (closedComponents (rows w bits))}) : State w :=
  ⟨bits,l.val,l.property⟩

private def unsignedSaddle (i : Fin w.length) (s t : State w) : Int :=
  if preservesPassive i s t then
    localRule (splitAt i s) (s.color (leftSource w i)) (s.color (rightSource w i))
      (t.color (leftSource w i)) (t.color (rightSource w i))
  else 0

private theorem signedEdge_eq_unsigned (i : Fin w.length) (s t : State w)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    signedEdge i s t = CubeSigns.edgeSign s.bits i * unsignedSaddle i s t := by
  rw [IntegralIdempotents.signedEdge_on i s t enabled raised]
  unfold unsignedSaddle
  split <;> simp_all

open IntegralIdempotents (merge split)
open BasepointSaddle (sum_map_mul mul_sum_map)

private theorem trace_saddle_merge_split (i : Fin w.length) (fine coarse : State w)
    (frame : SaddleTraceFrame i fine coarse) :
    (((labelings (closedComponents (rows w coarse.bits))).attach).map fun l =>
      unsignedSaddle i fine (stateFromLabels coarse.bits l) *
        resolutionTrace (stateFromLabels coarse.bits l) coarse).sum =
      (((labelings (closedComponents (rows w fine.bits))).attach).map fun l =>
        resolutionTrace fine (stateFromLabels fine.bits l) *
          unsignedSaddle i coarse (stateFromLabels fine.bits l)).sum := by
  let a := leftSource w i
  let b := rightSource w i
  let r := rows w fine.bits
  let p := rows w coarse.bits
  let ma := sameCircle r a mark
  let mb := sameCircle r b mark
  let mc := sameCircle p a mark
  let weight : Int := if passiveTraceTest r a b fine.color coarse.color then 1 else 0
  have decR : sameCircle r a b = false := frame.separate
  have decP : sameCircle p a b = true := frame.joined
  have aP := leftSource_mem w coarse.bits i
  have bP := rightSource_mem w coarse.bits i
  have aR := leftSource_mem w fine.bits i
  have bR := rightSource_mem w fine.bits i
  have sameMark : mc = sameCircle p b mark := by
    apply Bool.eq_iff_iff.mpr
    rw [sameCircle_iff_connected p aP, sameCircle_iff_connected p bP]
    have connect := (sameCircle_iff_connected p aP).mp decP
    exact ⟨connect.symm.trans, connect.trans⟩
  have markCoarse : mc = (ma || mb) := by
    have eq := frame.incidence mark
    change (ma || mb) = (mc || sameCircle p b mark) at eq
    rw [← sameMark, Bool.or_self] at eq
    exact eq.symm
  have separate : (ma && mb) = false := Bool.eq_false_iff.mpr fun yes =>
    Bool.false_ne_true (decR.symm.trans ((sameCircle_iff_connected r aR).mpr
      (((sameCircle_iff_connected r aR).mp (Bool.and_eq_true_iff.mp yes).1).trans
        ((sameCircle_iff_connected r bR).mp (Bool.and_eq_true_iff.mp yes).2).symm)))
  have readMark {rs : ResolvedRows n} {l : Labeling} (valid : l ∈ labelings (closedComponents rs))
      {x : Vertex} (grid : x ∈ closedVertices n rs.length) (yes : sameCircle rs x mark = true) :
      vertexColor l x = true :=
    (vertexColor_constant rs valid ((sameCircle_iff_connected rs grid).mp yes)).trans (vertexColor_mark rs valid)
  have localAdjoint := trace_merge_split ma mb (fine.color a) (fine.color b) (coarse.color a) separate
    (readMark fine.valid aR) (readMark fine.valid bR) (fun h => readMark coarse.valid aP (markCoarse.trans h))
  have lhs (l : {l // l ∈ labelings (closedComponents p)}) :
      unsignedSaddle i fine (stateFromLabels coarse.bits l) *
          resolutionTrace (stateFromLabels coarse.bits l) coarse =
        if keepsPassive p a b fine.color (vertexColor l.val) then
          weight * (merge (fine.color a) (fine.color b) (vertexColor l.val a) *
            tracePair (vertexColor l.val a) (coarse.color a)) else 0 := by
    unfold unsignedSaddle
    change (if keepsPassive r a b fine.color (vertexColor l.val) then
      localRule (splitAt i fine) (fine.color a) (fine.color b) (vertexColor l.val a) (vertexColor l.val b)
      else 0) * resolutionTrace (stateFromLabels coarse.bits l) coarse = _
    rw [frame.keepsPassive]
    split
    · rename_i keep
      have trace := trace_factor (rs := p) (a := a) (b := b) (background := fine.color)
        (u := vertexColor l.val) (v := coarse.color) aP bP
        (fun {_ _} path => vertexColor_constant p l.property path) (fun {_ _} path => coarse.colored path) keep
      have passEq : passiveTraceTest p a b fine.color coarse.color = passiveTraceTest r a b fine.color coarse.color :=
        (frame.passiveTrace fine.color coarse.color).symm
      simp only [decP, ite_true, Int.mul_one, passEq] at trace
      have eq : resolutionTrace (stateFromLabels coarse.bits l) coarse =
          weight * tracePair (vertexColor l.val a) (coarse.color a) := by
        change (if ((closedVertices n w.length).all fun x => vertexColor l.val x || coarse.color x) then 1 else 0) = _
        have len : p.length = w.length := by simp only [p,rows,List.length_map,orientedRows_length]
        rw [len] at trace
        exact trace
      rw [eq,frame.separate]
      simp only [localRule,Bool.false_eq_true,ite_false]
      ac_rfl
    · simp
  have rhs (l : {l // l ∈ labelings (closedComponents r)}) :
      resolutionTrace fine (stateFromLabels fine.bits l) *
          unsignedSaddle i coarse (stateFromLabels fine.bits l) =
        if keepsPassive r a b coarse.color (vertexColor l.val) then
          weight * (tracePair (fine.color a) (vertexColor l.val a) *
            tracePair (fine.color b) (vertexColor l.val b) *
              split (coarse.color a) (vertexColor l.val a) (vertexColor l.val b)) else 0 := by
    unfold unsignedSaddle
    change resolutionTrace fine (stateFromLabels fine.bits l) *
      (if keepsPassive p a b coarse.color (vertexColor l.val) then
        localRule (splitAt i coarse) (coarse.color a) (coarse.color b) (vertexColor l.val a) (vertexColor l.val b)
      else 0) = _
    rw [← frame.keepsPassive]
    split
    · rename_i keep
      have trace := trace_factor (rs := r) (a := a) (b := b) (background := coarse.color)
        (u := vertexColor l.val) (v := fine.color) aR bR
        (fun {_ _} path => vertexColor_constant r l.property path) (fun {_ _} path => fine.colored path) keep
      simp only [decR, Bool.false_eq_true, ite_false, passiveTraceTest_symm r a b coarse.color fine.color,
        tracePair_symm (vertexColor l.val a), tracePair_symm (vertexColor l.val b)] at trace
      have eq : resolutionTrace fine (stateFromLabels fine.bits l) =
          weight * tracePair (fine.color a) (vertexColor l.val a) *
            tracePair (fine.color b) (vertexColor l.val b) := by
        change (if ((closedVertices n w.length).all fun x => fine.color x || vertexColor l.val x) then 1 else 0) = _
        have len : r.length = w.length := by simp only [r,rows,List.length_map,orientedRows_length]
        rw [len] at trace
        simpa only [Bool.or_comm (vertexColor l.val _) (fine.color _)] using trace
      simp only [eq,frame.joined,localRule,ite_true, Int.mul_assoc]
    · simp
  rw [List.map_congr_left (fun l _ => lhs l), List.map_congr_left (fun l _ => rhs l)]
  rw [List.attach_map_val (f := fun l => if keepsPassive p a b fine.color (vertexColor l) then
      weight * (merge (fine.color a) (fine.color b) (vertexColor l a) * tracePair (vertexColor l a) (coarse.color a)) else 0),
    List.attach_map_val (f := fun l => if keepsPassive r a b coarse.color (vertexColor l) then
      weight * (tracePair (fine.color a) (vertexColor l a) * tracePair (fine.color b) (vertexColor l b) *
        split (coarse.color a) (vertexColor l a) (vertexColor l b)) else 0)]
  rw [sum_for_incident_choices frame.coarse_background (fun x _ =>
      weight * (merge (fine.color a) (fine.color b) x * tracePair x (coarse.color a))),
    sum_for_incident_choices frame.fine_background (fun x y =>
      weight * (tracePair (fine.color a) x * tracePair (fine.color b) y * split (coarse.color a) x y)),
    incidentChoices_joined _ _ _ decP sameMark, incidentChoices_separate _ _ _ decR,
    show sameCircle p a mark = (ma || mb) from markCoarse]
  simp only [List.map_map, Function.comp_def, ← mul_sum_map]
  rw [localAdjoint]

open BarNatanConjugation (fiber mem_fiber)

private theorem resolutionTrace_symm (s t : State w) : resolutionTrace s t = resolutionTrace t s := by
  simp only [resolutionTrace, Bool.or_comm (s.color _) (t.color _)]

private theorem trace_saddle (i : Fin w.length) (s t : State w)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    ((fiber w t.bits).map fun m => unsignedSaddle i s m * resolutionTrace m t).sum =
      ((fiber w s.bits).map fun m => resolutionTrace s m * unsignedSaddle i t m).sum := by
  rcases saddle_frame i s t enabled raised with mergeFrame | splitFrame
  · simpa only [fiber,List.map_map,Function.comp_def,stateFromLabels] using trace_saddle_merge_split i s t mergeFrame
  · have eq := (trace_saddle_merge_split i t s splitFrame).symm
    simp only [fiber,List.map_map,Function.comp_def] at ⊢
    calc
      _ = (((labelings (closedComponents (rows w t.bits))).attach).map fun l =>
        resolutionTrace t (stateFromLabels t.bits l) * unsignedSaddle i s (stateFromLabels t.bits l)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro l _
          rw [Int.mul_comm, resolutionTrace_symm t]
          rfl
      _ = _ := by
        rw [eq]
        apply congrArg List.sum
        apply List.map_congr_left
        intro l _
        rw [Int.mul_comm, resolutionTrace_symm s]
        rfl

private theorem unsignedSaddle_mirror (i : Fin w.length) (s t : State w) :
    unsignedSaddle (mirrorIndex w i) (mirrorState s) (mirrorState t) = unsignedSaddle i s t := by
  simp only [unsignedSaddle, preservesPassive, splitAt, mirrorState_bits, mirrorState_color, rows_mirror,
    mirror_left_source, mirror_right_source]
  split <;> simp_all

/-- The state pairing of the deformed mirror retains the smoothing
and uses the trace on each circle and the cube orientation sign. -/
noncomputable def signedTraceMatrix (s t : State w) : Int := by
  classical
  exact if s.bits = t.bits then orientationGauge s.bits * resolutionTrace s t else 0

/-- Each signed specialized saddle is adjoint to its reverse in the mirror. -/
theorem signedEdge_trace_adjoint (i : Fin w.length) (s t : State w) :
    ((states w).map fun m => signedEdge i s m * signedTraceMatrix m t).sum =
      ((states w).map fun m => signedTraceMatrix s m * signedEdge (mirrorIndex w i) (mirrorState t) (mirrorState m)).sum := by
  have restrictLeft :
      ((states w).map fun m => signedEdge i s m * signedTraceMatrix m t).sum =
        ((fiber w t.bits).map fun m => signedEdge i s m * signedTraceMatrix m t).sum :=
    IntegralIdempotents.sum_states_supported t.bits _ (fun m different => by simp [signedTraceMatrix,different])
  have restrictRight :
      ((states w).map fun m => signedTraceMatrix s m * signedEdge (mirrorIndex w i) (mirrorState t) (mirrorState m)).sum =
        ((fiber w s.bits).map fun m => signedTraceMatrix s m * signedEdge (mirrorIndex w i) (mirrorState t) (mirrorState m)).sum :=
    IntegralIdempotents.sum_states_supported s.bits _ (fun m different => by simp [signedTraceMatrix,Ne.symm different])
  rw [restrictLeft,restrictRight]
  have revStep (m : State w) (hm : m ∈ fiber w s.bits) :
      ((mirrorState t).bits (mirrorIndex w i) = false ∧
        (mirrorState m).bits = raise (mirrorState t).bits (mirrorIndex w i)) ↔
        (s.bits i = false ∧ t.bits = raise s.bits i) := by
    rw [← mirror_uphill_iff i m t, mem_fiber.mp hm]
  by_cases edge : s.bits i = false ∧ t.bits = raise s.bits i
  · let scale := orientationGauge t.bits * CubeSigns.edgeSign s.bits i
    have readScale : scale =
        orientationGauge s.bits * CubeSigns.edgeSign (mirrorState t).bits (mirrorIndex w i) := by
      unfold scale
      simp only [mirrorState_bits, edge.2]
      exact signed_mirror_orientation s.bits i edge.1
    have left (m : State w) (hm : m ∈ fiber w t.bits) :
        signedEdge i s m * signedTraceMatrix m t = scale * (unsignedSaddle i s m * resolutionTrace m t) := by
      have bits := mem_fiber.mp hm
      rw [signedTraceMatrix, ite_eq_left bits, signedEdge_eq_unsigned i s m edge.1 (bits.trans edge.2), bits]
      unfold scale
      ac_rfl
    have right (m : State w) (hm : m ∈ fiber w s.bits) :
        signedTraceMatrix s m * signedEdge (mirrorIndex w i) (mirrorState t) (mirrorState m) =
          scale * (resolutionTrace s m * unsignedSaddle i t m) := by
      obtain ⟨on,after⟩ := (revStep m hm).mpr edge
      rw [signedTraceMatrix, ite_eq_left (mem_fiber.mp hm).symm, signedEdge_eq_unsigned _ _ _ on after,
        unsignedSaddle_mirror,readScale]
      ac_rfl
    rw [List.map_congr_left left, List.map_congr_left right, ← mul_sum_map, ← mul_sum_map, trace_saddle i s t edge.1 edge.2]
  · have left (m : State w) (hm : m ∈ fiber w t.bits) :
        signedEdge i s m * signedTraceMatrix m t = 0 := by
      rw [IntegralIdempotents.signedEdge_off i s m (fun h => edge ⟨h.1,(mem_fiber.mp hm).symm.trans h.2⟩), Int.zero_mul]
    have right (m : State w) (hm : m ∈ fiber w s.bits) :
        signedTraceMatrix s m * signedEdge (mirrorIndex w i) (mirrorState t) (mirrorState m) = 0 := by
      rw [IntegralIdempotents.signedEdge_off _ _ _ (fun h => edge ((revStep m hm).mp h)), Int.mul_zero]
    rw [List.map_congr_left left, List.map_congr_left right, UnreducedCube.sum_const_zero, UnreducedCube.sum_const_zero]

end Jones.Khovanov.MirrorCube
