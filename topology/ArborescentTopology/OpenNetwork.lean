import ArborescentTopology.ColumnRule

/-!
# Comparing finite networks with named boundary edges in every exterior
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

theorem Gate.compose (f : ι → κ) (g : κ → μ) (w : Gate ι) :
    (w.map f).map g = w.map (g ∘ f) := by cases w <;> rfl

theorem Gate.map_id (w : Gate ι) : w.map id = w := by cases w <;> rfl

theorem map_comp (f : ι → κ) (g : κ → μ) (A : List (Gate ι)) :
    (A.map (Gate.map f)).map (Gate.map g) = A.map (Gate.map (g ∘ f)) := by
  rw [List.map_map]
  exact List.map_congr_left (fun _ _ => Gate.compose ..)

theorem Move.permute [Fintype ι] {A B : List (Gate ι)} (p : A.Perm B) :
    Move (network _ A) (network _ B) := Sampling.network_permute p

structure Part (ι : Type) where
  hidden : Type
  [finite : Fintype hidden]
  gates : List (Gate (ι ⊕ hidden))

attribute [instance] Part.finite

namespace Part

variable {P Q R : Part ι}

def patch (A : PatchList ι n) : Part ι := ⟨Fin n,A⟩

def plain (A : List (Gate ι)) : Part ι := ⟨Empty,A.map (Gate.map inl)⟩

def map (f : ι → κ) (P : Part ι) : Part κ :=
  ⟨P.hidden,P.gates.map (Gate.map (Sum.map f id))⟩

def enclose [Fintype κ] (f : ι → κ) (A : List (Gate κ)) (P : Part ι) :=
  network (κ ⊕ P.hidden) (P.gates.map (Gate.map (Sum.map f id)) ++ A.map (Gate.map inl))

structure Same (P Q : Part ι) : Prop where
  run : ∀ {κ : Type} [Fintype κ] (f : ι → κ) (A : List (Gate κ)), Move (P.enclose f A) (Q.enclose f A)

theorem Same.refl (P : Part ι) : Same P P := ⟨fun _ _ => .refl _⟩

theorem Same.symm (p : Same P Q) : Same Q P := ⟨fun f A => .symm (p.run f A)⟩

theorem Same.trans (p : Same P Q) (q : Same Q R) : Same P R :=
  ⟨fun f A => .trans (p.run f A) (q.run f A)⟩

theorem map_map (f : ι → κ) (g : κ → μ) (P : Part ι) : (P.map f).map g = P.map (g ∘ f) := by
  simp only [map,map_comp]
  congr 3
  funext y
  cases y <;> rfl

theorem map_id (P : Part ι) : P.map id = P := by
  have t : Sum.map (id : ι → ι) (id : P.hidden → P.hidden) = id := by
    funext y;cases y <;> rfl
  have e : Gate.map (id : ι ⊕ P.hidden → _) = id := funext Gate.map_id
  rw [map,t,e,List.map_id]

theorem enclose_map [Fintype μ] (f : ι → κ) (g : κ → μ) (A : List (Gate μ)) (P : Part ι) :
    (P.map f).enclose g A = P.enclose (g ∘ f) A := by
  unfold enclose
  simp only [map,map_comp]
  have h : Sum.map g (id : P.hidden → P.hidden) ∘ Sum.map f id = Sum.map (g ∘ f) id := by
    funext y;cases y <;> rfl
  rw [h]
  rfl

theorem Same.map (p : Same P Q) (f : ι → κ) : Same (P.map f) (Q.map f) := by
  constructor
  intro μ _ g A
  rw [enclose_map,enclose_map]
  exact p.run _ _

theorem enclose_plain [Fintype κ] (f : ι → κ) (A : List (Gate κ)) (L : List (Gate ι)) :
    Move ((plain L).enclose f A) (network κ (L.map (Gate.map f) ++ A)) := by
  unfold enclose plain
  refine Move.rename (Equiv.sumEmpty κ Empty) ?_
  simp only [List.map_append,map_comp]
  apply List.Perm.of_eq
  have t : Gate.map (id : κ → κ) = id := funext Gate.map_id
  change _ ++ A.map (Gate.map id) = _
  rw [t,List.map_id]
  rfl

theorem Same.rename (e : P.hidden ≃ Q.hidden)
    (t : (P.gates.map (Gate.map (Sum.map id e))).Perm Q.gates) : Same P Q := by
  constructor
  intro κ _ f A
  unfold enclose
  refine Move.rename ((Equiv.refl κ).sumCongr e) ?_
  simp only [List.map_append,map_comp]
  have k : ((Equiv.refl κ).sumCongr e) ∘ Sum.map f id = Sum.map f id ∘ Sum.map id e := by
    funext y;cases y <;> rfl
  have l := t.map (Gate.map (Sum.map f id))
  rw [map_comp] at l
  rw [k]
  exact l.append_right _

end Part

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
