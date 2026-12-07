import Proofs.EKTClaspBraidWiring
import Proofs.BracketWireCompression
import Proofs.BracketSmoothingPresentation

/-! Compare the Gauss diagram and the two-box clasp drawing by their wire
components and the weighted resolutions at each crossing. -/

namespace Jones.EKT

open PortBracket GaussReidemeister BoundedMergeSort

set_option maxRecDepth 8192

private def drawing : Diagram := claspPortDiagram unitCandidateClaspWord

private def gauss : Diagram := portDiagram unitCandidateCode

private theorem gauss_valid : gauss.Valid := by
  apply portDiagram_valid_of_keyPerm unitCandidateCode 31
  rw [← unitCandidateBraidCode_ends.2]
  exact below_visitKeys_perm _ 249 31 (by decide) unitCandidateBraidCode_visitKeys

private def orderedVisits : Code :=
  sort (fun a b : Event => a.crossing ≤ b.crossing) 5 (unitCandidateCode.filter Event.over)

private def orderedGauss : Diagram :=
  let crossings := orderedVisits.map fun e => (overCrossing e).map (initialPort gauss.wires)
  {gauss.compressMatching with crossings := crossings}

private theorem orderedGauss_bracket : gauss.bracket = orderedGauss.bracket := by
  have cover := portDiagram_wireEndpoints unitCandidateCode
  rw [gauss.compressMatching_bracket gauss_valid cover]
  apply Diagram.bracket_congr (a := gauss.compressMatching) (b := orderedGauss)
    (gauss.compressMatching_nodup gauss_valid.nodup cover) (.refl _) (fun _ => Iff.rfl)
  simp only [orderedGauss, Diagram.compressMatching, gauss, portDiagram, List.map_map]
  exact ((sort_perm (fun a b : Event => a.crossing ≤ b.crossing) 5 _).map _).symm

private def drawingPort (v : Vertex) : Vertex :=
  let (a,b,sign) := unitCandidateCrossingStrands[v.1]?.getD (((0,0),(0,0)),((0,0),(0,0)),.positive)
  let firstOver := if v.1 < unitCandidateClaspWord.length then sign == .negative else sign == .positive
  let strand := if (v.2 < 2) == firstOver then a else b
  if unitCandidateCircuit.contains strand == (v.2 % 2 == 0) then strand.1 else strand.2

private def drawingLabel (v : Vertex) : Vertex :=
  drawing.wireLabel List.head! (drawingPort v)

private def namedGauss : Diagram := orderedGauss.relabelVertices drawingLabel

private def compressedDrawing : Diagram := drawing.compress List.head!

set_option maxHeartbeats 4000000 in
private theorem matching_checked : namedGauss.vertices.Perm compressedDrawing.vertices ∧
    namedGauss.crossings.map Crossing.smoothingSignature =
      compressedDrawing.crossings.map Crossing.smoothingSignature := by
  decide +kernel

private theorem drawing_valid : drawing.Valid :=
  drawing.valid_of_check (by decide +kernel)

private theorem orderedGauss_valid : orderedGauss.Valid :=
  orderedGauss.valid_of_check (by decide +kernel)

/-- The 31-crossing Gauss coefficient is the port bracket of the explicit
clasp and its two tangle diagrams. -/
theorem unitCandidateCode_bracket_eq_portDrawing :
    (portDiagram unitCandidateCode).bracket = (claspPortDiagram unitCandidateClaspWord).bracket := by
  have nd := matching_checked.1.nodup_iff.mpr (drawing.headLabels_nodup drawing_valid)
  calc
    _ = orderedGauss.bracket := orderedGauss_bracket
    _ = namedGauss.bracket := Diagram.relabelVertices_bracket _ _ orderedGauss_valid nd
    _ = compressedDrawing.bracket :=
      Diagram.bracket_congr_signatures nd matching_checked.1 (fun _ => Iff.rfl) matching_checked.2
    _ = _ := (drawing.compress_bracket _ drawing_valid (drawing.headLabels_nodup drawing_valid)).symm

end Jones.EKT
