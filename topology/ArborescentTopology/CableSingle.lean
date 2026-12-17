import ArborescentTopology.CableWeights

/-!
# Reading one component with the positive order of crossing axes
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

open Sum Sampling

open CircuitOrder

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {s : Fin n → Bool}
    {f : Visit n → Source} {b : Bool}

def overCycle (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) :=
  ((Sampling.sides s).trans π).trans (Sampling.sides s).symm

def core (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) := ofVisits (overCycle π s) s

theorem single (t : ∀ i, (f i).1 = b) (p : Function.Injective f)
    (q : Next (Prod.snd ∘ f) π) (s : Fin n → Bool) :
    Move (gauss {b} f s) (core π s) := by
  have v : Sampling.Follows f π := fun i => ⟨(t _).trans (t _).symm,fun j _ => q i j⟩
  have a := (order_spec p).unique v p
  rw [core,ofVisits]
  split
  · rename_i h
    subst n
    exact gauss_empty _ _ _
  rename_i h
  have := no_free t (show Nonempty (Fin n) from ⟨⟨0,Nat.pos_of_ne_zero h⟩⟩)
  let e := (Equiv.sumEmpty (Visit n) (Free {b} f)).trans (Sampling.sides s).symm
  refine @Move.rename _ _ (edgeFintype {b} f) _ _ _ e ?_
  rw [List.map_ofFn]
  let g (i : Fin n) : Gate (Visit n) :=
    .crossing (s i) ((overCycle π s).symm (i,false)) ((overCycle π s).symm (i,true)) (i,false) (i,true)
  have w : (List.ofFn (g ∘ (Fintype.equivFin (Fin n)).symm)).Perm (List.ofFn g) := by
    suffices ∀ {m} (e : Fin m ≃ Fin n), (List.ofFn (g ∘ e)).Perm (List.ofFn g) from this _
    intro m k
    obtain rfl := Fin.equiv_iff_eq.mp ⟨k⟩
    exact Equiv.Perm.ofFn_comp_perm k g
  refine List.Perm.trans (List.Perm.of_eq ?_) w
  congr 1
  funext i
  suffices ∀ i, Gate.map e (gateAt (sites {b} f i) (s i)) = g i from this _
  intro j
  have l (k) : e (inl (j,k)) = (j,k ^^ !(s j)) := rfl
  have d (k) : Sampling.sides s (j,k) = (j,k ^^ !(s j)) := rfl
  simp only [gateAt,sites,g,overCycle,a,Equiv.symm_trans,Equiv.trans_apply,Equiv.symm_symm,d]
  cases z : s j <;> simp [Site.under,Site.over,Gate.map,l,z] <;> exact ⟨rfl,rfl⟩

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
