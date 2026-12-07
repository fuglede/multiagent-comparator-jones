import Proofs.ThirteenCrossingHintedProfiles.Profile33322Shortenings

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def pending33322 : List (BraidWord 5) :=
  [[p 0, p 0, m 1, m 4, p 3, p 2, m 4, p 3, p 2, m 1, p 0, m 1, m 2],
   [p 0, p 0, m 1, p 3, p 2, m 4, p 3, p 2, m 1, p 0, m 1, m 2, m 4],
   [p 0, p 0, m 1, p 2, m 4, p 3, p 2, m 1, p 0, m 1, m 2, m 4, p 3],
   [p 0, p 0, m 1, p 2, p 3, p 2, m 1, p 0, m 1, m 2, m 4, p 3, m 4],
   [p 0, p 0, m 1, p 0, m 2, m 1, m 4, p 3, p 2, m 4, p 3, p 2, m 1],
   [p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, m 4, p 3, p 2, m 1, m 4],
   [p 0, p 0, m 1, p 0, m 1, p 2, m 4, p 3, p 2, m 1, m 4, p 3, m 2],
   [p 0, p 0, m 1, p 0, m 1, p 2, p 3, p 2, m 1, m 4, p 3, m 2, m 4]]

def check33322 (r : List Nat) (w : BraidWord 5) : Bool :=
  finish33322AtOrder r w || (pending33322).contains w

theorem check33322_sound (r : List Nat) (w : BraidWord 5) (accepted : check33322 r w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) :
    IsUnknot ⟨5,w⟩ ∨ w ∈ pending33322 := by
  rcases Bool.or_eq_true_iff.mp accepted with replay | pending
  · exact .inl (finish33322_sound w (finish33322_of_order r w replay) knot unit)
  · exact .inr (List.contains_iff_mem.mp pending)

end Jones.ThirteenCrossing.HintedProfiles
