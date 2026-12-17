import ArborescentTopology.OpenMoves

/-!
# Using a boundary wire to eliminate a private name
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

def wire (a b : ι) := plain [.wire a b]

def bind (a : ι) := Sum.elim (id : ι → ι) (fun _ : Fin 1 => a)

theorem enclose_wire [Fintype κ] (f : ι → κ) (A : List (Gate κ)) (a b : ι) (P : Part ι) :
    Move (((wire a b).join P).enclose f A) (P.enclose f (.wire (f a) (f b) :: A)) := by
  refine Move.trans (enclose_join f A _ _) ?_
  unfold enclose wire plain
  refine Move.rename ((Equiv.sumEmpty κ Empty).sumCongr (Equiv.refl P.hidden)) ?_
  simp only [List.map_append,List.map_cons,List.map_nil,map_comp]
  have k : (Equiv.sumEmpty κ Empty).sumCongr (Equiv.refl P.hidden) ∘ Sum.map (inl ∘ f) id =
    Sum.map f id := by funext y;cases y <;> rfl
  rw [k]
  exact List.Perm.refl _

def separate (κ μ : Type) : (κ ⊕ Fin 1) ⊕ μ ≃ (κ ⊕ μ) ⊕ Fin 1 :=
  (Equiv.sumAssoc _ _ _).trans (((Equiv.refl κ).sumCongr (Equiv.sumComm (Fin 1) μ)).trans
    (Equiv.sumAssoc _ _ _).symm)

theorem contract [Fintype κ] (f : ι → κ) (A : List (Gate κ)) (a : ι)
    (L : Part (ι ⊕ Fin 1)) :
    Move (L.enclose (Sum.map f id) (.wire (inl (f a)) (inr (0:Fin 1)) :: A.map (Gate.map inl)))
      ((L.map (bind a)).enclose f A) := by
  let e := separate κ L.hidden
  let r := e ∘ Sum.map (Sum.map f (id : Fin 1 → Fin 1)) id
  let V := L.gates.map (Gate.map r) ++ A.map (Gate.map (inl ∘ inl))
  refine Move.trans ?_ (Move.trans (Move.tieEdge (inl (f a)) V) ?_)
  · unfold enclose
    refine Move.rename e ?_
    simp only [List.map_append,List.map_cons,map_comp]
    exact List.perm_middle
  rw [enclose_map]
  unfold enclose collapse V
  simp only [List.map_append,map_comp]
  have t : Sum.elim (id : κ ⊕ L.hidden → _) (fun _ : Fin 1 => inl (f a)) ∘ r =
      Sum.map (f ∘ bind a) id := by
    funext y
    rcases y with (y|y)|y <;> rfl
  rw [t]
  exact .refl _

theorem bind_wire (a : ι) (L : Part (ι ⊕ Fin 1)) :
    Same (hide ((wire (inl a) (inr (0:Fin 1))).join L)) (L.map (bind a)) := by
  constructor
  intro κ _ f A
  exact Move.trans (enclose_hide _ _ _) (Move.trans (enclose_wire (Sum.map f id) (A.map (Gate.map inl)) (inl a) (inr 0) L) (contract f A a L))

theorem tie_two (a b : ι) :
    Same (hide ((wire (inl a) (inr (0:Fin 1))).join (wire (inl b) (inr (0:Fin 1))))) (wire b a) := by
  refine (bind_wire _ _).trans ?_
  unfold wire
  rw [map_plain]
  exact .refl _

theorem wire_flip (a b : ι) : Same (wire a b) (wire b a) :=
  (tie_two b a).symm.trans ((join_comm _ _).hide.trans (tie_two a b))

theorem wire_both (a : ι) (L : Part (ι ⊕ Fin 1)) :
    Same (hide ((wire (inr (0:Fin 1)) (inl a)).join L)) (L.map (bind a)) :=
  ((wire_flip _ _).join_left _).hide.trans (bind_wire _ _)

end Part

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
