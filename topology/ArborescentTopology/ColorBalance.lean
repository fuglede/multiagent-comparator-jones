import ArborescentTopology.LinkDifferences

/-!
# A two-ended tangle conserves its boundary color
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

def Gate.enters : Gate ι → List ι
  | .wire a _ => [a]
  | .crossing _ a b _ _ => [a,b]

def Gate.exits : Gate ι → List ι
  | .wire _ b => [b]
  | .crossing _ _ _ a b => [a,b]

def Balanced (L : List (Gate ι)) (a b : ι) :=
  (b :: L.flatMap Gate.enters).Perm (a :: L.flatMap Gate.exits)

variable {g : ι → α}

def mark (z y : α) := spin (decide (z = y))

theorem mark_ne (z y : α) : mark z y ≠ 0 := by
  unfold mark spin
  split <;> norm_num

theorem mark_self (z y : α) : mark z y * mark z y = 1 := by
  unfold mark spin
  split <;> norm_num

theorem Gate.mark {w : Gate ι} (h : Gate.cost x g w ≠ 0) (z : α) :
    (w.enters.map (Model.mark z ∘ g)).prod = (w.exits.map (Model.mark z ∘ g)).prod := by
  cases w with
  | wire a b =>
    have e : g a = g b := by by_contra v;exact h (by simp [Gate.cost,same,v])
    simp [enters,exits,e]
  | crossing k a b u v =>
    have e : (g a = g v ∧ g b = g u) ∨ (g a = g b ∧ g u = g v) := by
      by_contra q
      simp only [not_or] at q
      exact h (by simp [Gate.cost,box,joins,q.1,q.2])
    simp only [enters,exits,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      Function.comp_apply]
    rcases e with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r,mul_comm]
    rw [l,r,mark_self,mark_self]

theorem marks {L : List (Gate ι)} (h : weightList x g L ≠ 0) (z : α) :
    ((L.flatMap Gate.enters).map (mark z ∘ g)).prod =
      ((L.flatMap Gate.exits).map (mark z ∘ g)).prod := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rw [weightList,List.map_cons,List.prod_cons] at h
    simp only [List.flatMap_cons,List.map_append,List.prod_append,Gate.mark (left_ne_zero_of_mul h) z,
      ih (right_ne_zero_of_mul h)]

theorem Balanced.color {L : List (Gate ι)} {a b : ι} (t : Balanced L a b)
    (h : weightList x g L ≠ 0) : g a = g b := by
  have q := (t.map (mark (g a) ∘ g)).prod_eq
  rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,marks h] at q
  have r : (((L.flatMap Gate.exits).map (mark (g a) ∘ g)).prod) ≠ 0 := by
    refine List.prod_ne_zero ?_
    intro e
    obtain ⟨y,_,z⟩ := List.mem_map.mp e
    exact mark_ne (g a) (g y) z
  have w := mul_right_cancel₀ r q
  by_contra u
  norm_num [mark,spin,u] at w

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
