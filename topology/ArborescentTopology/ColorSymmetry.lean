import ArborescentTopology.ColorBalance

/-!
# Color symmetry determines the tensor of a two-ended diagram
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

open Sum

theorem same_change (e : Equiv.Perm α) (a b : α) : same (e a) (e b) = same a b := by
  simp [same,e.injective.eq_iff]

theorem Gate.change (e : Equiv.Perm α) (x) (g : ι → α) (w : Gate ι) :
    Gate.cost x (e ∘ g) w = Gate.cost x g w := by
  cases w <;> simp only [Gate.cost,Function.comp_apply,box_eq,cross,same_change]

theorem weight_change (e : Equiv.Perm α) (x) (g : ι → α) (L : List (Gate ι)) :
    weightList x (e ∘ g) L = weightList x g L := by
  exact congrArg List.prod (List.map_congr_left (fun _ _ => Gate.change ..))

variable [Fintype α]

theorem internal_change (e : Equiv.Perm α) (x) (g : ι → α) (L : PatchList ι n) :
    internal x (e ∘ g) L = internal x g L := by
  rw [internal,internal,← Equiv.sum_comp ((Equiv.refl (Fin n)).arrowCongr e)]
  apply Finset.sum_congr rfl
  intro v _
  have j : Sum.elim (e ∘ g) (((Equiv.refl (Fin n)).arrowCongr e) v) =
      e ∘ Sum.elim g v := by funext t;cases t <;> rfl
  rw [j,weight_change]

def plugs (a b : ι) (L : PatchList Bool n) : PatchList ι n :=
  L.map (Gate.map (Sum.map (fun i => endAt i a b) id))

theorem plugs_weight (a b : ι) (g : ι → α) (x) (L : PatchList Bool n) :
    internal x g (plugs a b L) = internal x (fun i => endAt i (g a) (g b)) L := by
  rw [plugs,internal,internal]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_weight]
  congr 1
  funext z
  rcases z with (_|_)|z <;> rfl

def Single (L : PatchList Bool n) := Balanced L (inl false) (inl true)

variable {L : PatchList Bool n}

theorem Single.scalar (h : Single L) (x : ℝ) (a b z : α) :
    internal x (fun i => endAt i a b) L = same a b * internal x (fun _ => z) L := by
  by_cases p : a = b
  · subst b
    rw [same_self,one_mul,← internal_change (Equiv.swap z a) x (fun _ : Bool => z)]
    congr 1
    funext y
    cases y <;> simp [endAt]
  rw [same,ite_eq_right p,zero_mul,internal]
  apply Finset.sum_eq_zero
  intro v _
  by_contra q
  exact p (Balanced.color h q)

def cap (L : PatchList Bool n) := insert ([] : List (Gate Unit)) (plugs () () L)

theorem Single.capped (h : Single L) (z : α) (x : ℝ) :
    total x α (cap L) = (Fintype.card α:ℝ) * internal x (fun _ => z) L := by
  rw [cap,total_insert]
  have k (g : Unit → α) : internal x g (plugs () () L) = internal x (fun _ => z) L := by
    rw [plugs_weight,h.scalar x _ _ z,same_self,one_mul]
  simp [k,weightList]

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
