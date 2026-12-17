import ArborescentTopology.OverGaps

/-!
# One generator sample for every other overcrossing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Patch
attribute [local irreducible] Ball.pt hem atHeight

variable {K : Set RoundThree} {n m : ℕ}

namespace Crossings.Circuit

variable {D : Crossings K n} (C : D.Circuit) {G : Set K}

theorem changes_le (g : D.Follows G) {β : Type} (f : β → Fin n)
    (b : Function.Injective f) (h : ∀ i, C.Changes G (f i)) :
    Nat.card β ≤ Nat.card (C.Bad G) := by
  choose v u a e using fun i => C.obstruction g (h i)
  apply Nat.card_le_card_of_injective v
  intro i j m
  apply b
  exact C.disjoint (a i) (a j) ((e i).trans (by rw [m,e j]))

/-- The selected overcrossings occupy positions 0, 2, 4, ... -/
def alternate (i : Fin ((n+1)/2)) := C.ix ⟨2*i.val,by omega⟩

theorem even (v : ∀ j, D.hi (C.alternate j) ∈ G) {i : ℕ} (a : i ≤ n)
    (z : 0 < n) (d : i % 2 = 0) : C.run (C.p i) ∈ G := by
  have k (j : ℕ) (u : 2*j < n) : C.run (C.p (2*j)) ∈ G := by
    have e := C.at_hi ⟨2*j,u⟩
    exact e.symm ▸ v ⟨j,by omega⟩
  rcases a.eq_or_lt with rfl|b
  · rw [C.close]
    exact k 0 z
  have t := k (i/2) (by omega)
  rwa [show 2*(i/2) = i by omega] at t

/-- Each missing overcrossing would need a different missing
overcrossing in each of its two neighboring gaps. -/
theorem none_missing (g : D.Follows G) (v : ∀ j, D.hi (C.alternate j) ∈ G) :
    IsEmpty (C.Bad G) := by
  have odd (i : C.Bad G) : i.val.val % 2 = 1 := by
    have r := i.val.prop
    have e : i.val.val % 2 ≠ 0 := fun h =>
      i.prop (C.even v r.le (by omega) h)
    omega
  let f (z : C.Bad G × Fin 2) : Fin n :=
    ⟨z.1.val.val + z.2.val - 1,by have := z.1.val.prop;omega⟩
  have a : Function.Injective f := by
    intro x y e
    have l := congrArg Fin.val e
    change x.1.val.val + x.2.val - 1 = y.1.val.val + y.2.val - 1 at l
    have := odd x.1
    have := odd y.1
    exact Prod.ext (Subtype.ext (Fin.ext (by omega))) (Fin.ext (by omega))
  have b (z) : C.Changes G (f z) := by
    have r := z.1.val.prop
    have o := odd z.1
    have l : (f z).val = z.1.val.val + z.2.val - 1 := rfl
    intro e
    by_cases h : z.2.val = 0
    · have k := e.mp (C.even v (by omega) (by omega) (by omega))
      rw [show (f z).val+1 = z.1.val.val by omega] at k
      exact z.1.prop k
    have k := e.mpr (C.even v (by omega) (by omega) (by omega))
    rw [show (f z).val = z.1.val.val by omega] at k
    exact z.1.prop k
  have d := C.changes_le g f a b
  rw [Nat.card_prod,Nat.card_fin] at d
  exact ⟨fun i => by have : Nonempty (C.Bad G) := ⟨i⟩;have := Nat.card_pos (α := ↥(C.Bad G));omega⟩

theorem forces [ConnectedSpace K] (z : 0 < n) : D.Forces C.alternate := by
  intro G g v
  have h := C.none_missing g v
  have u : IsClosed G := by
    apply closure_subset_iff_isClosed.mp
    intro y t
    by_contra b
    obtain ⟨i,_,e⟩ := g.2 y t b
    obtain ⟨j,rfl⟩ := C.ix.surjective i
    exact h.false ⟨j,show C.run (C.p j.val) ∉ G by rwa [C.at_hi]⟩
  exact IsClopen.eq_univ ⟨u,g.1⟩ ⟨_,v ⟨0,by omega⟩⟩

end Crossings.Circuit

end Jones.Arborescent.Pillow.Geometry.Screen
