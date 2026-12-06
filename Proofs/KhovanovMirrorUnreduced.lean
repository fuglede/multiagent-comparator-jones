import Proofs.KhovanovMirrorSigns
import Proofs.KhovanovUnreducedHomogeneous

/-! The ordinary unreduced cube pairs complementary resolutions after
exchanging the labels on every circle, including the marked circle. -/

namespace Jones.Khovanov.MirrorCube

open ComponentGraph ConcreteCube ResolutionComponents SmoothingOrientation
open BraidSaddleConnectivity SaddleEnumeration BraidFaceQuotient
open BraidCubeDifferential (leftSource rightSource)
open FourTailFaces (saddleRule)

variable {n : Nat} {w : BraidWord n}

def unreducedMirrorState (s : UnreducedCube.State w) : UnreducedCube.State (mirrorWord w) :=
  (ordinaryMirrorState s.1, !s.2)

def unreducedUnmirrorState (s : UnreducedCube.State (mirrorWord w)) : UnreducedCube.State w :=
  (ordinaryUnmirrorState s.1, !s.2)

@[simp] theorem unreducedUnmirror_mirror (s : UnreducedCube.State w) :
    unreducedUnmirrorState (unreducedMirrorState s) = s := by
  simp [unreducedUnmirrorState,unreducedMirrorState]

@[simp] theorem unreducedMirror_unmirror (s : UnreducedCube.State (mirrorWord w)) :
    unreducedMirrorState (unreducedUnmirrorState s) = s := by
  simp [unreducedUnmirrorState,unreducedMirrorState]

@[simp] theorem unreducedMirror_bits (s : UnreducedCube.State w) :
    (unreducedMirrorState s).1.bits = mirrorBits w s.1.bits := rfl

theorem unreducedMirror_color (s : UnreducedCube.State w) {x : Vertex}
    (onGrid : x ∈ closedVertices n w.length) :
    UnreducedCube.color (unreducedMirrorState s) x = !UnreducedCube.color s x := by
  have mirrorRows : rows (mirrorWord w) (unreducedMirrorState s).1.bits = rows w s.1.bits := rows_mirror _ _
  by_cases marked : Connected (closedEdges (rows w s.1.bits)) x ChainBasis.mark
  · have mirrored : Connected (closedEdges (rows (mirrorWord w) (unreducedMirrorState s).1.bits))
        x ChainBasis.mark := mirrorRows.symm ▸ marked
    rw [UnreducedCube.colored _ mirrored, UnreducedCube.colored _ marked,
      UnreducedCube.color_mark, UnreducedCube.color_mark]
    rfl
  · have unmarkedMirror :
        ¬ Connected (closedEdges (rows (mirrorWord w) (unreducedMirrorState s).1.bits)) x ChainBasis.mark := by
      rwa [mirrorRows]
    rw [UnreducedCube.color_of_unmarked _ unmarkedMirror, UnreducedCube.color_of_unmarked _ marked]
    exact dualState_color_of_unmarked s.1 onGrid marked

theorem unreducedMirrorStates_perm (w : BraidWord n) :
    ((UnreducedCube.states w).map unreducedMirrorState).Perm (UnreducedCube.states (mirrorWord w)) := by
  have injective : Function.Injective (unreducedMirrorState (w := w)) := fun _ _ h => by
    simpa only [unreducedUnmirror_mirror] using congrArg unreducedUnmirrorState h
  apply (List.perm_ext_iff_of_nodup
    ((UnreducedCube.states_nodup w).map _ (fun _ _ h eq => h (injective eq)))
    (UnreducedCube.states_nodup (mirrorWord w))).mpr
  intro t
  exact ⟨fun _ => UnreducedCube.mem_states _, fun _ => List.mem_map.mpr
    ⟨unreducedUnmirrorState t, UnreducedCube.mem_states _, unreducedMirror_unmirror t⟩⟩

theorem unreducedMirror_bidegree (s : UnreducedCube.State w) :
    UnreducedCube.bidegree (unreducedMirrorState s) =
      (-(UnreducedCube.bidegree s).1, -(UnreducedCube.bidegree s).2) := by
  simp only [UnreducedCube.bidegree_eq_shiftMarked]
  change UnreducedCube.shiftMarked (!s.2) (ordinaryMirrorState s.1).bidegree =
    (-(UnreducedCube.shiftMarked s.2 s.1.bidegree).1, -(UnreducedCube.shiftMarked s.2 s.1.bidegree).2)
  rw [ordinaryMirror_bidegree]
  cases s.2 <;> simp [UnreducedCube.shiftMarked,ResolutionLabelDegree.labelWeight] <;> omega

private theorem saddleRule_dual_reverse (split a b c d : Bool) :
    saddleRule (!split) (!c) (!d) (!a) (!b) = saddleRule split a b c d := by
  cases split <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem unreducedMirror_saddle (i : Fin w.length) (s t : UnreducedCube.State w)
    (enabled : s.1.bits i = false) (raised : t.1.bits = raise s.1.bits i) :
    SaddleAllowed (closedEdges (rows w t.1.bits)) (leftSource w i) (rightSource w i)
        (UnreducedCube.color (unreducedMirrorState t)) (UnreducedCube.color (unreducedMirrorState s)) ↔
      SaddleAllowed (closedEdges (rows w s.1.bits)) (leftSource w i) (rightSource w i)
        (UnreducedCube.color s) (UnreducedCube.color t) := by
  classical
  let a := leftSource w i
  let b := rightSource w i
  have aGrid : a ∈ closedVertices n w.length := by simpa [a,rows] using leftSource_mem w s.1.bits i
  have bGrid : b ∈ closedVertices n w.length := by simpa [b,rows] using rightSource_mem w s.1.bits i
  let rs := orientedRows w s.1.bits
  let spec := rowAt_spec w s.1.bits i
  let bridge := switchBridge rs spec
  have changed : rs.set i.val ((atCrossing w s.1.bits i).1, !(atCrossing w s.1.bits i).2) =
      orientedRows w t.1.bits := (BarNatanConcreteSaddles.orientedRows_raised i s.1 t.1 enabled raised).symm
  have conn := switch_connectivity rs spec
  change ((∀ x y, Connected (graph rs) x y ↔ Connected bridge.edges x y) ∧
      (∀ x y, Connected (graph (rs.set i.val ((atCrossing w s.1.bits i).1, !(atCrossing w s.1.bits i).2))) x y ↔
        Connected bridge.joined x y)) ∨
    ((∀ x y, Connected (graph rs) x y ↔ Connected bridge.joined x y) ∧
      (∀ x y, Connected (graph (rs.set i.val ((atCrossing w s.1.bits i).1, !(atCrossing w s.1.bits i).2))) x y ↔
        Connected bridge.edges x y)) at conn
  rw [changed] at conn
  have outside (x : Vertex) :
      outsideSaddle (closedEdges (rows w t.1.bits)) a b x ↔
        outsideSaddle (closedEdges (rows w s.1.bits)) a b x := by
    change outsideSaddle (graph (orientedRows w t.1.bits)) bridge.a bridge.b x ↔
      outsideSaddle (graph rs) bridge.a bridge.b x
    rcases conn with ⟨cut,joined⟩ | ⟨joined,cut⟩
    · exact (BarNatanGeometricSaddles.outside_cut_iff bridge (.inr joined) x).trans
        (BarNatanGeometricSaddles.outside_cut_iff bridge (.inl cut) x).symm
    · exact (BarNatanGeometricSaddles.outside_cut_iff bridge (.inl cut) x).trans
        (BarNatanGeometricSaddles.outside_cut_iff bridge (.inr joined) x).symm
  have split : Connected (closedEdges (rows w t.1.bits)) a b ↔
      ¬ Connected (closedEdges (rows w s.1.bits)) a b := by
    change Connected (graph (orientedRows w t.1.bits)) bridge.a bridge.b ↔
      ¬Connected (graph rs) bridge.a bridge.b
    rw [← changed]
    exact BarNatanGeometricSaddles.connected_sources_after_switch rs spec
  have oppositeSplit : decide (Connected (closedEdges (rows w t.1.bits)) a b) =
      !decide (Connected (closedEdges (rows w s.1.bits)) a b) := by
    by_cases h : Connected (closedEdges (rows w s.1.bits)) a b <;> simp [split,h]
  have passive (x : Vertex) :
      UnreducedCube.color (unreducedMirrorState t) x = UnreducedCube.color (unreducedMirrorState s) x ↔
        UnreducedCube.color s x = UnreducedCube.color t x := by
    by_cases grid : x ∈ closedVertices n w.length
    · rw [unreducedMirror_color t grid,unreducedMirror_color s grid]
      exact ⟨fun h => by simpa only [Bool.not_not] using congrArg Bool.not h.symm,
        fun h => congrArg Bool.not h.symm⟩
    · have offMirror : x ∉ closedVertices n (mirrorWord w).length := by simpa using grid
      rw [UnreducedCube.padded _ _ offMirror, UnreducedCube.padded _ _ offMirror,
        UnreducedCube.padded _ _ grid, UnreducedCube.padded _ _ grid]
  unfold SaddleAllowed
  change ((∀ x, outsideSaddle (closedEdges (rows w t.1.bits)) a b x → _) ∧
    saddleCoefficient (closedEdges (rows w t.1.bits)) a b _ _ = true) ↔
    ((∀ x, outsideSaddle (closedEdges (rows w s.1.bits)) a b x → _) ∧
      saddleCoefficient (closedEdges (rows w s.1.bits)) a b _ _ = true)
  unfold saddleCoefficient
  rw [oppositeSplit, unreducedMirror_color t aGrid, unreducedMirror_color t bGrid,
    unreducedMirror_color s aGrid, unreducedMirror_color s bGrid, saddleRule_dual_reverse]
  exact and_congr_left (fun _ => ⟨fun h x off => (passive x).mp (h x ((outside x).mpr off)),
    fun h x off => (passive x).mpr (h x ((outside x).mp off))⟩)

private theorem unreduced_edge_iff (i : Fin w.length) (s t : UnreducedCube.State w) :
    t ∈ UnreducedCube.edge i s ↔ s.1.bits i = false ∧ t.1.bits = raise s.1.bits i ∧
      SaddleAllowed (closedEdges (rows w s.1.bits)) (leftSource w i) (rightSource w i)
        (UnreducedCube.color s) (UnreducedCube.color t) := by
  rw [UnreducedCube.mem_edge_iff, allowed_iff _ (leftSource_mem w s.1.bits i) (rightSource_mem w s.1.bits i)]
  intro x off
  have outside : x ∉ closedVertices n w.length := by simpa [rows] using off
  exact (UnreducedCube.padded s x outside).trans (UnreducedCube.padded t x outside).symm

/-- Each ordinary unreduced edge is transposed by complementing the
resolution and dualizing the colors. -/
theorem unreducedMirror_edge (i : Fin w.length) (s t : UnreducedCube.State w) :
    unreducedMirrorState s ∈ UnreducedCube.edge (mirrorIndex w i) (unreducedMirrorState t) ↔
      t ∈ UnreducedCube.edge i s := by
  rw [unreduced_edge_iff, unreduced_edge_iff]
  simp only [← and_assoc,unreducedMirror_bits,rows_mirror,mirror_left_source,mirror_right_source]
  change (((mirrorState t.1).bits (mirrorIndex w i) = false ∧
    (mirrorState s.1).bits = raise (mirrorState t.1).bits (mirrorIndex w i)) ∧ _) ↔ _
  rw [← mirror_uphill_iff]
  exact and_congr_right (fun h => unreducedMirror_saddle i s t h.1 h.2)

open CubeSigns (edgeSign)
open BasepointSaddle (mul_sum_map sum_map_mul sum_swap)

theorem signedUnreduced_edge_transpose (i : Fin w.length) (s t : UnreducedCube.State w) :
    orientationGauge t.1.bits *
        (edgeSign s.1.bits i * ((UnreducedCube.edge i s).count t : Int)) =
      orientationGauge s.1.bits *
        (edgeSign (unreducedMirrorState t).1.bits (mirrorIndex w i) *
          ((UnreducedCube.edge (mirrorIndex w i) (unreducedMirrorState t)).count (unreducedMirrorState s) : Int)) := by
  by_cases on : t ∈ UnreducedCube.edge i s
  · have reflected := (unreducedMirror_edge i s t).mpr on
    have ⟨enabled,raised,_⟩ := (UnreducedCube.mem_edge_iff i s t).mp on
    rw [(UnreducedCube.edge_nodup _ _).count_of_mem on,
      (UnreducedCube.edge_nodup _ _).count_of_mem reflected]
    simp only [Int.natCast_one,Int.mul_one,unreducedMirror_bits,raised]
    exact signed_mirror_orientation s.1.bits i enabled
  · rw [List.count_eq_zero_of_not_mem on,
      List.count_eq_zero_of_not_mem (fun h => on ((unreducedMirror_edge i s t).mp h))]
    simp

/-- The orientation gauge makes the signed unreduced matrices transpose. -/
theorem signedUnreduced_matrix_transpose (s t : UnreducedCube.State w) :
    orientationGauge t.1.bits * UnreducedCube.signedCoefficient s t =
      orientationGauge s.1.bits *
        UnreducedCube.signedCoefficient (unreducedMirrorState t) (unreducedMirrorState s) := by
  unfold UnreducedCube.signedCoefficient
  rw [mul_sum_map, mul_sum_map, ← UnreducedCube.int_sum_perm _ (mirrorIndices_perm w)]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  exact List.map_congr_left (fun i _ => signedUnreduced_edge_transpose i s t)

/-- The integral pairing between unreduced cochains and their mirror cochains. -/
def signedUnreducedMirrorPair (v : UnreducedCube.State w → Int)
    (z : UnreducedCube.State (mirrorWord w) → Int) : Int :=
  ((UnreducedCube.states w).map fun s =>
    v s * (orientationGauge s.1.bits * z (unreducedMirrorState s))).sum

theorem signedUnreducedMirrorPair_differential (v : UnreducedCube.State w → Int)
    (z : UnreducedCube.State (mirrorWord w) → Int) :
    signedUnreducedMirrorPair (UnreducedCube.signedDifferential v) z =
      signedUnreducedMirrorPair v (UnreducedCube.signedDifferential z) := by
  simp only [signedUnreducedMirrorPair,UnreducedCube.signedDifferential,sum_map_mul,mul_sum_map]
  rw [sum_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← UnreducedCube.int_sum_perm _ (unreducedMirrorStates_perm w)]
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  calc
    v s * UnreducedCube.signedCoefficient s t *
        (orientationGauge t.1.bits * z (unreducedMirrorState t)) =
      v s * (orientationGauge t.1.bits * UnreducedCube.signedCoefficient s t) *
        z (unreducedMirrorState t) := by ac_rfl
    _ = _ := by rw [signedUnreduced_matrix_transpose s t]; ac_rfl

end Jones.Khovanov.MirrorCube
