import Proofs.LeftDestabilization

/-! Reversing row order and reflecting columns preserves the Markov
presentation. Right stabilization becomes left stabilization. -/

namespace Jones

open SignedArtin HorizontalReflection

/-- Rotate a braid diagram by half a turn in its projection plane. -/
def Braid.turn (b : Braid) : Braid := ⟨b.gaps,b.word.reverse.map reflectCrossing⟩

@[simp] theorem turn_turn (b : Braid) : b.turn.turn = b := by
  cases b
  simp [Braid.turn,List.map_map,Function.comp_def,reflectCrossing]

@[simp] theorem turn_unknot : unknot.turn = unknot := rfl

private theorem artin_turn {u v : BraidWord n} (move : BraidStep u v) :
    SignedArtin.Equivalent (u.reverse.map reflectCrossing) (v.reverse.map reflectCrossing) := by
  induction move with
  | cancel i s => cases s <;> exact .step (.cancel i.rev _)
  | commute i j sep =>
    have far : j.rev.val+1 < i.rev.val := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [Fin.val_rev]
      omega
    exact .step (.commute j.rev i.rev far)
  | braid i j adjacent =>
    have sep : j.rev.val+1 = i.rev.val := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [Fin.val_rev]
      omega
    exact braid_signed_right i.rev j.rev .positive .positive (.inr sep)
  | context front back _ ih =>
    simpa only [List.reverse_append,List.map_append,List.append_assoc] using
      ih.context (back.reverse.map reflectCrossing) (front.reverse.map reflectCrossing)

private theorem reflect_widen {n : Nat} (c : Crossing n) :
    reflectCrossing c.widen = LeftDestabilization.shiftCrossing (reflectCrossing c) := by
  obtain ⟨i,s⟩ := c
  have index : i.castSucc.rev = i.rev.succ := by
    apply Fin.ext
    have bound := i.isLt
    simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
    omega
  simp only [reflectCrossing,Crossing.widen,LeftDestabilization.shiftCrossing,index]

theorem MarkovEquivalent.turn {a b : Braid} (move : MarkovEquivalent a b) : MarkovEquivalent a.turn b.turn := by
  induction move with
  | step step =>
    cases step with
    | artin h => exact (artin_turn h).markov
    | cycle u v => simpa only [Braid.turn,List.reverse_append,List.map_append] using
        (MarkovEquivalent.step (.cycle (v.reverse.map reflectCrossing) (u.reverse.map reflectCrossing)))
    | @stabilize n w s =>
      let low := w.reverse.map reflectCrossing
      let shifted := low.map LeftDestabilization.shiftCrossing
      have left := (LeftDestabilization.left_stabilization low s).symm
      have rotate := MarkovEquivalent.step (.cycle shifted [⟨0,s⟩])
      have firstEq : reflectCrossing (⟨Fin.last n,s⟩ : Crossing (n+1)) = ⟨0,s⟩ := by
        simp [reflectCrossing]
      simpa only [Braid.turn,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.map_reverse,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
        low,shifted,reflect_widen,firstEq] using left.trans rotate
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem isUnknot_turn_iff (b : Braid) : IsUnknot b.turn ↔ IsUnknot b := by
  constructor
  · intro h
    simpa only [IsUnknot,turn_turn,turn_unknot] using h.turn
  · intro h
    simpa only [IsUnknot,turn_unknot] using h.turn

end Jones
