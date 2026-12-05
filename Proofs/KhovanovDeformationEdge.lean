import Proofs.KhovanovDeformationAlgebra
import Proofs.KhovanovDeformationSector
import Proofs.KhovanovEuler

/-!
# The local idempotent saddle and the color-sector differential

For an uphill edge the two diagonalized resolutions have the same
vertex coloring exactly when that coloring survives both smoothings.
This is the free-coordinate test in the color-sector complex.
-/

namespace Jones.Khovanov.DeformationSector

open ComponentGraph ResolutionComponents SmoothingOrientation CutPermutation
open DeformationColoring DeformationAlgebra BraidSaddleConnectivity

private def directedRows (w : BraidWord n) (bits : Bits w) : List (SmoothRow n) :=
  List.ofFn fun r => (crossingIndex w r, capChoice w bits r)

private theorem directedRows_graph (w : BraidWord n) (bits : Bits w) :
    graph (directedRows w bits) = closedEdges (smoothingRows w (capChoice w bits)) := by
  unfold graph directedRows smoothingRows
  rw [List.map_ofFn]
  rfl

private theorem row_at (w : BraidWord n) (bits : Bits w) (i : Fin w.length) :
    (directedRows w bits)[i.val]? = some (crossingIndex w i, capChoice w bits i) := by
  rw [directedRows, List.getElem?_ofFn, dite_eq_left i.isLt]

private theorem cap_flip_up (w : BraidWord n) (bits : Bits w) (i : Fin w.length) (h : bits i = false) :
    capChoice w (BooleanCube.set bits i true) i = !(capChoice w bits i) := by
  cases b : orientedBits w i <;> simp [capChoice, h, b]

private theorem cap_flip_down (w : BraidWord n) (bits : Bits w) (i : Fin w.length) (h : bits i = true) :
    capChoice w (BooleanCube.set bits i false) i = !(capChoice w bits i) := by
  cases b : orientedBits w i <;> simp [capChoice, h, b]

private theorem directedRows_raise (w : BraidWord n) (bits : Bits w) (i : Fin w.length)
    (enabled : bits i = false) :
    directedRows w (BooleanCube.set bits i true) =
      (directedRows w bits).set i.val (crossingIndex w i, !(capChoice w bits i)) := by
  apply List.ext_getElem (by simp [directedRows])
  intro j hj hj'
  rw [List.getElem_set]
  simp only [directedRows, List.getElem_ofFn]
  split
  · rename_i h
    subst j
    rw [cap_flip_up w bits i enabled]
  · rename_i h
    have ne : (⟨j, by simpa [directedRows] using hj⟩ : Fin w.length) ≠ i := fun e => h (congrArg Fin.val e).symm
    simp [capChoice, BooleanCube.set_other _ _ ne]

/-- At a legal target the predecessor in a raised coordinate is legal
precisely when the coordinate is free for that coloring. -/
theorem predecessor_legal_iff (w : BraidWord n) {l : Color} {bits : Bits w}
    (target : Legal w l bits) (i : Fin w.length) (up : bits i = true) :
    Legal w l (BooleanCube.set bits i false) ↔ free w l i = true := by
  constructor
  · intro prior
    have hin := ((admissible_iff ..).mp prior.2.2).2 i
    have hout := ((admissible_iff ..).mp target.2.2).2 i
    rw [cap_flip_down w bits i up] at hin
    apply (free_iff w l i).mpr
    cases state : capChoice w bits i
    · exact ⟨state ▸ hout,by simpa [state] using hin⟩
    · exact ⟨by simpa [state] using hin,state ▸ hout⟩
  · intro hf
    obtain ⟨mark,pad,color⟩ := target
    obtain ⟨fixed,legal⟩ := (admissible_iff ..).mp color
    refine ⟨mark,pad,(admissible_iff ..).mpr ⟨fixed,?_⟩⟩
    intro r
    by_cases h : r = i
    · subst r
      obtain ⟨v,c⟩ := (free_iff w l i).mp hf
      cases capChoice w (BooleanCube.set bits i false) i
      · exact v
      · exact c
    · simpa only [capChoice, BooleanCube.set_other _ _ h] using legal r

/-- On each actual uphill smoothing edge the deformed local
coefficient in idempotent coordinates is nonzero exactly when
the source and target vertex colors are identical. -/
theorem uphill_diagonal_iff (w : BraidWord n) (bits : Bits w) (i : Fin w.length)
    (enabled : bits i = false) {input output : Color}
    (sourceColor : Legal w input bits)
    (targetColor : Legal w output (BooleanCube.set bits i true)) :
    DiagonalAllowed (closedEdges (smoothingRows w (capChoice w bits)))
      (source i.val (crossingIndex w i).val) (source i.val ((crossingIndex w i).val + 1)) input output ↔
      input = output := by
  have sourceOK : Coloring (graph (directedRows w bits)) input := by
    rw [directedRows_graph]
    exact sourceColor.2.2
  have targetOK : Coloring
      (graph ((directedRows w bits).set i.val (crossingIndex w i, !(capChoice w bits i)))) output := by
    rw [← directedRows_raise w bits i enabled, directedRows_graph]
    exact targetColor.2.2
  rw [← directedRows_graph]
  exact diagonal_allowed_iff (directedRows w bits) (row_at w bits i) sourceOK targetOK


/-- The incoming term of a geometric saddle at a fixed target color.
The local diagonal rule forces the source to have this same color. -/
noncomputable def geometricIncoming (w : BraidWord n) (u : Cochain w)
    (l : Color) (bits : Bits w) (i : Fin w.length) : Bool := by
  classical
  exact if bits i then
    let prior := BooleanCube.set bits i false
    if Legal w l prior ∧
        DiagonalAllowed (closedEdges (smoothingRows w (capChoice w prior)))
          (source i.val (crossingIndex w i).val) (source i.val ((crossingIndex w i).val + 1)) l l
    then u l prior else false
  else false

/-- At every legal target the sector differential sums precisely the
incoming geometric saddle terms. -/
theorem differential_at_legal (w : BraidWord n) (u : Cochain w)
    {l : Color} {bits : Bits w} (legal : Legal w l bits) :
    differential w u l bits =
      (List.finRange w.length).foldr (fun i acc => geometricIncoming w u l bits i ^^ acc) false := by
  classical
  rw [differential, BooleanCube.differential_apply]
  congr 1
  funext i acc
  have eq : ((bits i && free w l i) && u l (BooleanCube.set bits i false)) =
      geometricIncoming w u l bits i := by
    cases up : bits i
    · simp [geometricIncoming, up]
    · have hFree := predecessor_legal_iff w legal i up
      let prior := BooleanCube.set bits i false
      have reset : BooleanCube.set prior i true = bits := by
        change BooleanCube.set (BooleanCube.set bits i false) i true = bits
        rw [← up]
        exact BooleanCube.set_restore bits i false
      cases hf : free w l i
      · have illegal : ¬Legal w l prior := by
          intro h
          have bad := hFree.mp h
          rw [hf] at bad
          cases bad
        simp only [geometricIncoming, up, Bool.true_and, Bool.false_and, ite_true]
        rw [ite_eq_right (fun h => illegal h.1)]
      · have hPrior : Legal w l prior := hFree.mpr hf
        have hEdge := (uphill_diagonal_iff w prior i (BooleanCube.set_here _ _ _)
          hPrior (reset.symm ▸ legal)).mpr rfl
        simp only [geometricIncoming, up, Bool.true_and, ite_true]
        rw [ite_eq_left (And.intro hPrior hEdge)]
  rw [eq]

/-- The selected rigid state is in normalized homological degree zero. -/
theorem oriented_homological_degree (w : BraidWord n) :
    homologicalDegree w ((List.ofFn (orientedBits w)).countP id) = 0 := by
  have eqVec : List.ofFn (orientedBits w) = w.map (fun c => c.sign == .negative) := by
    calc
      _ = (List.ofFn (fun r : Fin w.length => w[r.val])).map
          (fun c => c.sign == .negative) := by
        rw [List.map_ofFn]
        rfl
      _ = _ := by rw [List.ofFn_getElem]
  rw [eqVec]
  simp [homologicalDegree, negativeCrossings, List.countP_eq_length_filter, Function.comp_def,
    List.filter_map]

end Jones.Khovanov.DeformationSector
