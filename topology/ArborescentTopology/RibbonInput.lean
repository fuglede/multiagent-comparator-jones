import ArborescentTopology.RibbonTile

/-!
# A free input when all preceding outputs have been removed
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Function

variable [DecidableEq ι] {Q : ι → Block α} {z : Pair α}
    {o : ι × Bool → Option (ι × Bool)} {S : Set (ι × Bool)} {w : ι × Bool}
    {f : Option (ι × Bool) → Pair α}

def Ready (o : ι × Bool → Option (ι × Bool)) (S : Set (ι × Bool)) (w : ι × Bool) :=
  w ∉ S ∧ ∀ v, o v = some w → v ∈ S

omit [DecidableEq ι] in
theorem Ready.output (p : Ready o S w) : o w ≠ some w := fun h => p.1 (p.2 _ h)

theorem Ready.independent (p : Ready o S w) {U : Set (ι × Bool)} (l : S ⊆ U)
    (Q : ι → Block α) (z : Pair α) (f : Option (ι × Bool) → Pair α) (a i) :
    factor Q z o U (update f (some w) a) i =
      tile (Q i) z (decide ((i,false) ∈ U)) (decide ((i,true) ∈ U))
        (update f (some w) a (some (i,false))) (update f (some w) a (some (i,true)))
        (f (o (i,false))) (f (o (i,true))) := by
  apply tile_congr <;> intro t <;> exact update_of_ne (fun e =>
    (of_decide_eq_false t) (l (p.2 _ e))) _ _

theorem Ready.outside (p : Ready o S w) {i : ι} (h : i ≠ w.1)
    {U : Set (ι × Bool)} (l : S ⊆ U) (t : U ⊆ Insert.insert w S)
    (Q : ι → Block α) (z : Pair α) (f : Option (ι × Bool) → Pair α) (a) :
    factor Q z o U (update f (some w) a) i = factor Q z o S f i := by
  have n (b : Bool) : (i,b) ≠ w := fun e => h (congrArg Prod.fst e)
  have e (b : Bool) : (i,b) ∈ U ↔ (i,b) ∈ S :=
    ⟨fun u => (mem_insert_iff.mp (t u)).resolve_left (n b),fun u => l u⟩
  rw [p.independent l]
  simp only [factor,e,update_of_ne (mt Option.some.inj (n false)),
    update_of_ne (mt Option.some.inj (n true))]

theorem Ready.at_tile [Fintype α] (p : Ready o S w) (k : Sliding (Q w.1))
    (z : Pair α) (f : Option (ι × Bool) → Pair α) :
    ∑ a, cup a * factor Q z o S (update f (some w) a) w.1 =
      ∑ a, cup (f (o w)) * factor Q z o (Insert.insert w S) (update f (some w) a) w.1 := by
  have t := p.1
  simp_rw [p.independent (Subset.rfl : S ⊆ S),p.independent (subset_insert w S)]
  rcases w with ⟨i,_|_⟩
  · simp [t]
    exact left_step k _ _ _ _ _
  simp [t]
  exact right_step k _ _ _ _ _

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
