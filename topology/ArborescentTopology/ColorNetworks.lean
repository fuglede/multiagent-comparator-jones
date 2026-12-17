import ArborescentTopology.TriangleTensor

/-!
# Finite diagrams of wires and signed crossings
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

variable {α : Type}

variable {ι κ : Type}

/-- Edge names may repeat, including across the boundary of a move. -/
inductive Gate (ι : Type)
  | wire : ι → ι → Gate ι
  | crossing : Bool → ι → ι → ι → ι → Gate ι

def Gate.oriented (s i j : Bool) (a b u v : ι) : Gate ι :=
  .crossing ((s ^^ i) ^^ j) (endAt i a u) (endAt j b v) (endAt i u a) (endAt j v b)

def Gate.map (r : ι → κ) : Gate ι → Gate κ
  | .wire a b => .wire (r a) (r b)
  | .crossing k a b u v => .crossing k (r a) (r b) (r u) (r v)

def Gate.cost (x : ℝ) (f : ι → α) : Gate ι → ℝ
  | .wire a b => same (f a) (f b)
  | .crossing k a b u v => box x k (f a) (f b) (f u) (f v)

theorem Gate.oriented_cost (x : ℝ) (f : ι → α) (s i j : Bool) (a b u v : ι) :
    Gate.cost x f (.oriented s i j a b u v) = directed x s i j (f a) (f b) (f u) (f v) := by
  cases i <;> cases j <;> rfl

theorem Gate.map_cost (x : ℝ) (r : ι → κ) (f : κ → α) (g : Gate ι) :
    Gate.cost x f (g.map r) = Gate.cost x (f ∘ r) g := by cases g <;> rfl

def weightList (x : ℝ) (f : ι → α) (L : List (Gate ι)) := (L.map (Gate.cost x f)).prod

theorem map_weight (x : ℝ) (r : ι → κ) (f : κ → α) (L : List (Gate ι)) :
    weightList x f (L.map (Gate.map r)) = weightList x (f ∘ r) L := by
  unfold weightList
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left (fun _ _ => Gate.map_cost ..))

structure Network where
  names : Type
  [finite : Fintype names]
  gates : List (Gate names)

attribute [instance] Network.finite

def network (ι : Type) [Fintype ι] (L : List (Gate ι)) : Network := ⟨ι,L⟩

def ofVisits (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) : Network :=
  if n = 0 then network Unit []
  else network (Visit n) (List.ofFn fun i => .crossing (c i)
    (π.symm (i,false)) (π.symm (i,true)) (i,false) (i,true))

variable [Fintype α]

def total (x : ℝ) (α : Type) [Fintype α] (N : Network) :=
  ∑ f : N.names → α, weightList x f N.gates

theorem total_network (x : ℝ) (α : Type) [Fintype α] [Fintype ι] (L : List (Gate ι)) :
    total x α (network ι L) = ∑ f : ι → α, weightList x f L := rfl

theorem total_visits (x : ℝ) (α : Type) [Fintype α] (π : Equiv.Perm (Visit n)) (c) :
    total x α (ofVisits π c) = closed π c x α := by
  unfold ofVisits closed
  split
  · rw [total_network]
    simp [weightList]
  rw [total_network,partitionSum]
  simp only [weightList,List.map_ofFn,List.prod_ofFn]
  have t : (fun a b : Visit n => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Visit n)) := Subsingleton.elim _ _
  rw [t]
  rfl

theorem total_change (x : ℝ) (α : Type) [Fintype α] [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    {A : List (Gate ι)} {B : List (Gate κ)} (p : (A.map (Gate.map e)).Perm B) :
    total x α (network ι A) = total x α (network κ B) := by
  rw [total_network,total_network,← Equiv.sum_comp (e.symm.arrowCongr (Equiv.refl α))]
  apply Finset.sum_congr rfl
  intro f _
  exact (map_weight x e f A).symm.trans (p.map (Gate.cost x f)).prod_eq

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
