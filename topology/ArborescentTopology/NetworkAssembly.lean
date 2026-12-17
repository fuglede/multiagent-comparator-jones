import ArborescentTopology.OpenNetwork

/-!
# Joining pieces of a diagram and hiding internal names
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

namespace Part

variable {P Q R T : Part ι}

def join (P Q : Part ι) : Part ι :=
  ⟨P.hidden ⊕ Q.hidden,
    P.gates.map (Gate.map (Sum.map id inl)) ++ Q.gates.map (Gate.map (Sum.map id inr))⟩

def hide [Fintype κ] (P : Part (ι ⊕ κ)) : Part ι :=
  ⟨κ ⊕ P.hidden,P.gates.map (Gate.map (Equiv.sumAssoc _ _ _))⟩

theorem join_comm (P Q : Part ι) : Same (P.join Q) (Q.join P) := by
  unfold join
  apply Same.rename (Equiv.sumComm P.hidden Q.hidden)
  simp only [List.map_append,map_comp]
  have k : Sum.map (id : ι → ι) (Equiv.sumComm P.hidden Q.hidden) ∘ Sum.map id inl =
      Sum.map id inr := by funext a;cases a <;> rfl
  have l : Sum.map (id : ι → ι) (Equiv.sumComm P.hidden Q.hidden) ∘ Sum.map id inr =
      Sum.map id inl := by funext a;cases a <;> rfl
  rw [k,l]
  exact List.perm_append_comm

theorem join_assoc (P Q R : Part ι) : Same ((P.join Q).join R) (P.join (Q.join R)) := by
  unfold join
  apply Same.rename (Equiv.sumAssoc P.hidden Q.hidden R.hidden)
  simp only [List.map_append,map_comp,List.append_assoc]
  apply List.Perm.of_eq
  congr 1
  · congr 2
    funext y
    cases y <;> rfl
  congr 3 <;> funext a <;> cases a <;> rfl

theorem map_join (P Q : Part ι) (f : ι → κ) :
    (P.join Q).map f = (P.map f).join (Q.map f) := by
  simp only [map,join,List.map_append,map_comp]
  congr 4 <;> funext a <;> cases a <;> rfl

theorem enclose_join [Fintype κ] (f : ι → κ) (A : List (Gate κ)) (P Q : Part ι) :
    Move ((P.join Q).enclose f A)
      (Q.enclose (inl ∘ f) (P.gates.map (Gate.map (Sum.map f id)) ++ A.map (Gate.map inl))) := by
  unfold enclose join
  refine Move.rename (Equiv.sumAssoc κ P.hidden Q.hidden).symm ?_
  simp only [List.map_append,map_comp]
  have a : (Equiv.sumAssoc κ P.hidden Q.hidden).symm ∘ Sum.map f id ∘ Sum.map id inl =
      inl ∘ Sum.map f id := by funext y;cases y <;> rfl
  have b : (Equiv.sumAssoc κ P.hidden Q.hidden).symm ∘ Sum.map f id ∘ Sum.map id inr =
      Sum.map (inl ∘ f) id := by funext y;cases y <;> rfl
  simp only [a,b]
  rw [← List.append_assoc _ _ (A.map _)]
  exact List.perm_append_comm.append_right _

theorem Same.join_right (P : Part ι) (p : Same Q R) : Same (P.join Q) (P.join R) := by
  constructor
  intro κ _ f A
  exact Move.trans (enclose_join f A P Q)
    (Move.trans (p.run _ _) (Move.symm (enclose_join f A P R)))

theorem Same.join_left (p : Same P Q) (R : Part ι) : Same (P.join R) (Q.join R) :=
  (join_comm _ _).trans ((p.join_right R).trans (join_comm _ _))

theorem Same.join (p : Same P Q) (q : Same R T) : Same (P.join R) (Q.join T) :=
  (p.join_left _).trans (q.join_right _)

theorem enclose_hide [Fintype κ] [Fintype μ] (f : ι → μ) (A : List (Gate μ)) (P : Part (ι ⊕ κ)) :
    Move (P.hide.enclose f A) (P.enclose (Sum.map f id) (A.map (Gate.map inl))) := by
  unfold enclose hide
  refine Move.rename (Equiv.sumAssoc μ κ P.hidden).symm ?_
  simp only [List.map_append,map_comp]
  apply List.Perm.of_eq
  congr 3
  funext y
  rcases y with (y|y)|y <;> rfl

theorem Same.hide [Fintype κ] {L M : Part (ι ⊕ κ)} (p : Same L M) : Same L.hide M.hide := by
  constructor
  intro μ _ f A
  exact Move.trans (enclose_hide f A L) (Move.trans (p.run _ _) (Move.symm (enclose_hide f A M)))

end Part

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
