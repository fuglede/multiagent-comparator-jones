import Proofs.SignedArtinMoves

/-! Mirroring acts on the exact Markov presentation by flipping signs. -/

namespace Jones

def Crossing.mirror (c : Crossing n) : Crossing n := ⟨c.index,c.sign.flip⟩

def Braid.mirror (b : Braid) : Braid := ⟨b.gaps,b.word.map Crossing.mirror⟩

@[simp] theorem Crossing.mirror_mirror (c : Crossing n) : c.mirror.mirror = c := by
  obtain ⟨i,s⟩ := c
  cases s <;> rfl

@[simp] theorem Braid.mirror_mirror (b : Braid) : b.mirror.mirror = b := by
  cases b
  simp [Braid.mirror,List.map_map,Function.comp_def]

@[simp] theorem Braid.indices_mirror (b : Braid) :
    b.mirror.word.map Crossing.index = b.word.map Crossing.index := by
  cases b
  simp [Braid.mirror,Crossing.mirror,List.map_map,Function.comp_def]

@[simp] theorem mirror_unknot : unknot.mirror = unknot := rfl

private theorem artin_mirror {u v : BraidWord n} (move : BraidStep u v) :
    SignedArtin.Equivalent (u.map Crossing.mirror) (v.map Crossing.mirror) := by
  induction move with
  | cancel i s => cases s <;> exact .step (.cancel i _)
  | commute i j sep => exact SignedArtin.commute_signed i j .negative .negative (.inl sep)
  | braid i j adj => exact SignedArtin.braid_negative i j adj
  | context front back _ ih =>
    simpa only [List.map_append] using (ih.context (front.map Crossing.mirror) (back.map Crossing.mirror))

theorem MarkovEquivalent.mirror {a b : Braid} (move : MarkovEquivalent a b) :
    MarkovEquivalent a.mirror b.mirror := by
  induction move with
  | step step =>
    cases step with
    | artin h => exact (artin_mirror h).markov
    | cycle u v => simpa only [Braid.mirror,List.map_append] using
        (MarkovEquivalent.step (.cycle (u.map Crossing.mirror) (v.map Crossing.mirror)))
    | stabilize w s =>
      simpa only [Braid.mirror,List.map_append,List.map_map,List.map_cons,List.map_nil,
        Function.comp_def,Crossing.widen,Crossing.mirror] using
        (MarkovEquivalent.step (.stabilize (w.map Crossing.mirror) s.flip))
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem isUnknot_mirror_iff (b : Braid) : IsUnknot b.mirror ↔ IsUnknot b := by
  constructor
  · intro h
    simpa only [IsUnknot,Braid.mirror_mirror,mirror_unknot] using h.mirror
  · intro h
    simpa only [IsUnknot,mirror_unknot] using h.mirror

end Jones
