import Proofs.EKTClaspBraidWiring
import Proofs.GaussAntiparallelBigon

/-! Apply the symbolic bracket identity to all Vogel insertions. The finite
check reads only the cyclic order and signs of the Gauss visits. -/

namespace Jones.EKT

open PortBracket GaussReidemeister

private def cut (g : Code) (i : Nat) : Code := g.drop i ++ g.take i

private theorem cut_perm (g : Code) (i : Nat) : (cut g i).Perm g :=
  List.perm_append_comm.trans (by rw [List.take_append_drop])

private theorem cut_bracket (g : Code) (i : Nat) (valid : (portDiagram g).Valid) :
    (portDiagram g).bracket = (portDiagram (cut g i)).bracket := by
  have h := List.take_append_drop i g
  have eq := GaussReidemeister.portDiagram_cycle (g.take i) (g.drop i) (h.symm ▸ valid.nodup)
  rw [h] at eq
  exact eq

private def stage (bound : Nat) : Code := below unitCandidateBraidCode bound

private def overCut (first : Nat) : Nat :=
  (stage (first+2)).findIdx fun e => e.crossing == first && e.over

private def reducedCut (first : Nat) : Nat :=
  (((stage (first+2)).take (overCut first)).filter fun e => e.crossing < first).length

private def insertions (first : Nat) : BigonExpansion :=
  let g := cut (stage (first+2)) (overCut first)
  let under := g.findIdx fun e => e.crossing == first+1 && !e.over
  let a := (g.drop 2).take (under-2)
  let b := g.drop (under+2)
  ⟨first,first+1,g.head!.positive,a.head!,a.tail,b.head!,b.tail⟩

private def checkInsertion (i : Nat) : Bool :=
  let first := 31+2*i
  let x := insertions first
  decide (x.expanded = cut (stage (first+2)) (overCut first) ∧
    x.reduced = cut (stage first) (reducedCut first))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem insertions_checked : (List.range 109).all checkInsertion = true := by
  decide +kernel

private theorem stage_keys (k : Nat) (bound : k ≤ 249) :
    ((stage k).map Event.visitKey).Perm (List.range (2*k)) :=
  below_visitKeys_perm _ _ _ bound unitCandidateBraidCode_visitKeys

private theorem stage_bracket_step (i : Nat) (bound : i < 109) :
    (portDiagram (stage (31+2*i+2))).bracket = (portDiagram (stage (31+2*i))).bracket := by
  let first := 31+2*i
  let x := insertions first
  have shapes : x.expanded = cut (stage (first+2)) (overCut first) ∧
      x.reduced = cut (stage first) (reducedCut first) :=
    of_decide_eq_true (List.all_eq_true.mp insertions_checked i (List.mem_range.mpr bound))
  have newKeys := stage_keys (first+2) (by dsimp [first]; omega)
  have oldKeys := stage_keys first (by dsimp [first]; omega)
  have validNew := portDiagram_valid_of_keyPerm _ _ newKeys
  have validOld := portDiagram_valid_of_keyPerm _ _ oldKeys
  have newRotated : (portDiagram x.expanded).Valid := by
    rw [shapes.1]
    exact portDiagram_valid_of_keyPerm _ _ (((cut_perm ..).map _).trans newKeys)
  have oldRotated : (portDiagram x.reduced).Valid := by
    rw [shapes.2]
    exact portDiagram_valid_of_keyPerm _ _ (((cut_perm ..).map _).trans oldKeys)
  have fresh : ∀ e ∈ x.reduced, e.crossing ≠ x.first ∧ e.crossing ≠ x.second := by
    intro e mem
    rw [shapes.2] at mem
    have old : e ∈ below unitCandidateBraidCode first := (cut_perm ..).mem_iff.mp mem
    have lt := of_decide_eq_true (List.mem_filter.mp old).2
    change e.crossing ≠ first ∧ e.crossing ≠ first+1
    omega
  have apart : x.first ≠ x.second := by
    change first ≠ first+1
    omega
  calc
    _ = (portDiagram x.expanded).bracket := by
      rw [shapes.1]
      exact cut_bracket _ _ validNew
    _ = (portDiagram x.reduced).bracket := x.bracket_eq apart fresh oldRotated newRotated
    _ = _ := by
      rw [shapes.2]
      exact (cut_bracket _ _ validOld).symm

/-- Every stage of the 109-pair Vogel sequence has the original clasp bracket. -/
theorem unitCandidate_bigonStage_bracket (count : Nat) (bound : count ≤ 109) :
    (portDiagram (below unitCandidateBraidCode (31+2*count))).bracket =
      (portDiagram unitCandidateCode).bracket := by
  induction count with
  | zero => rw [unitCandidateBraidCode_ends.2]
  | succ count ih =>
    rw [show 31+2*(count+1) = 31+2*count+2 by omega]
    exact (stage_bracket_step count (by omega)).trans (ih (by omega))

theorem unitCandidateBraid_bracket_eq_claspCode :
    (braidDiagram unitCandidateBraid).bracket = (portDiagram unitCandidateCode).bracket := by
  rw [unitCandidateBraid_bracket_eq_Gauss, ← unitCandidateBraidCode_ends.1]
  exact unitCandidate_bigonStage_bracket 109 (by decide)

end Jones.EKT
