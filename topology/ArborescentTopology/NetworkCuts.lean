import ArborescentTopology.ColorNetworks

/-!
# Summing internal edges before the colors on the rest of the diagram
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

abbrev PatchList (ι : Type) (n : ℕ) := List (Gate (ι ⊕ Fin n))

def insert [Fintype ι] (A : List (Gate ι)) (L : PatchList ι n) : Network :=
  network (ι ⊕ Fin n) (L ++ A.map (Gate.map inl))

variable [Fintype α]

def internal (x : ℝ) (f : ι → α) (L : PatchList ι n) :=
  ∑ v : Fin n → α, weightList x (Sum.elim f v) L

theorem sum_cons (f : (Fin (n+1) → α) → ℝ) :
    ∑ y, f y = ∑ a, ∑ v : Fin n → α, f (Matrix.vecCons a v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)),Fintype.sum_prod_type]
  rfl

theorem sum_one (f : (Fin 1 → α) → ℝ) : ∑ y, f y = ∑ a, f ![a] := by
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_unique]
  exact congrArg f (congrArg (Matrix.vecCons i) (Subsingleton.elim _ _))

theorem sum_two (f : (Fin 2 → α) → ℝ) : ∑ y, f y = ∑ a, ∑ b, f ![a,b] := by
  rw [sum_cons]
  exact Finset.sum_congr rfl fun _ _ => sum_one _

theorem sum_three (f : (Fin 3 → α) → ℝ) :
    ∑ y, f y = ∑ a, ∑ b, ∑ c, f ![a,b,c] := by
  rw [sum_cons]
  exact Finset.sum_congr rfl fun _ _ => sum_two _

theorem total_split (x : ℝ) (α : Type) [Fintype α] [Fintype ι] (L : PatchList ι n) :
    total x α (network _ L) = ∑ f : ι → α, internal x f L := by
  rw [total_network]
  have h : (fun a b : ι ⊕ Fin n => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (ι ⊕ Fin n)) := Subsingleton.elim _ _
  rw [h,← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow ι (Fin n) α).symm,Fintype.sum_prod_type]
  rfl

theorem total_insert (x : ℝ) (α : Type) [Fintype α] [Fintype ι] (A : List (Gate ι))
    (L : PatchList ι n) : total x α (insert A L) =
      ∑ f : ι → α, internal x f L * weightList x f A := by
  rw [insert,total_split]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [internal,internal,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  have j := map_weight x inl (Sum.elim f v) A
  unfold weightList at *
  rw [List.map_append,List.prod_append,j]
  rfl

theorem replace [Fintype ι] (A : List (Gate ι)) {L : PatchList ι n} {B : List (Gate ι)}
    (p : ∀ f : ι → α, internal x f L = weightList x f B) :
    total x α (insert A L) = total x α (network ι (B ++ A)) := by
  rw [total_insert,total_network]
  apply Finset.sum_congr rfl
  intro f _
  rw [p,weightList,weightList,weightList,List.map_append,List.prod_append]

theorem exchange [Fintype ι] (A : List (Gate ι)) {L : PatchList ι n} {R : PatchList ι m}
    (p : ∀ f : ι → α, internal x f L = internal x f R) :
    total x α (insert A L) = total x α (insert A R) := by
  rw [total_insert,total_insert]
  simp only [p]

def tie (a : ι) (V : PatchList ι 1) :=
  Gate.wire (inl a) (inr 0) :: V

def collapse (a : ι) (V : PatchList ι 1) :=
  V.map (Gate.map (Sum.elim id fun _ => a))

theorem tied (x : ℝ) (f : ι → α) (a : ι) (V : PatchList ι 1) :
    internal x f (tie a V) = weightList x f (collapse a V) := by
  rw [internal,sum_one,collapse,map_weight]
  have q : ∀ b : α, weightList x (Sum.elim f ![b]) (tie a V) =
      same (f a) b * weightList x (Sum.elim f ![b]) V := fun b => by
    rw [tie,weightList,List.map_cons,List.prod_cons]
    rfl
  simp only [q]
  rw [contract]
  congr 1
  funext y
  rcases y with y|y
  · rfl
  have t : y = 0 := Subsingleton.elim _ _
  rw [t]
  rfl

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
