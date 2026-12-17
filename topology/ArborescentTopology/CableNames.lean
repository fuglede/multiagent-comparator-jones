import ArborescentTopology.CableProjection

/-!
# Reading a two-component coloring sum using arbitrary names on the edges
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

variable {f : ι × Bool → Source} {u v : ι × Bool → κ} {s r : ι → Bool}

def factorAt (x : ℝ) (g : κ → α) (u v : ι × Bool → κ) (s : ι → Bool) (i : ι) :=
  box x (s i) (g (u (i,false))) (g (u (i,true))) (g (v (i,false))) (g (v (i,true)))

theorem gate_cost (x : ℝ) (g : κ → α) (s r : ι → Bool) (i : ι) (u v : ι × Bool → κ) :
    let a := u ∘ sides r
    let b := v ∘ sides r
    Gate.cost x g (gateAt ⟨a (i,false),a (i,true),b (i,false),b (i,true)⟩ (s i)) =
      factorAt x g u v s i := by
  simp only [Function.comp_apply,Sampling.sides,Equiv.coe_fn_mk,factorAt]
  cases s i <;> cases r i <;> simp only [gateAt,Site.over,Site.under,Bool.false_eq_true,
    ite_true,ite_false,Gate.cost,box_eq] <;> first | rfl | exact swap ..

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem gate_costs (x : ℝ) (g : κ → α) (s r : ι → Bool) (u v : ι × Bool → κ) :
    weightList x g (gateList (u ∘ sides r) (v ∘ sides r) s) =
      ∏ i, factorAt x g u v s i := by
  rw [weightList,gateList,entries,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun _ => gate_cost ..

structure Trace (f : ι × Bool → Source) (u v : ι × Bool → κ) : Prop where
  injective : Function.Injective f
  covers : ∀ b, ∃ i, (f i).1 = b
  names : Function.Bijective u
  edges : ∀ i, u (order f i) = v i

theorem Trace.move (h : Trace f u v) (s : ι → Bool) :
    Move (gauss univ f s) (network κ (gateList u v s)) := by
  have : IsEmpty (Free univ f) := by
    refine ⟨fun i => ?_⟩
    obtain ⟨j,t⟩ := h.covers i.val
    exact i.prop.2 j t
  let e := (Equiv.sumEmpty (ι × Bool) (Free univ f)).trans
    ((order f).trans (Equiv.ofBijective u h.names))
  have a : e ∘ liftEdge univ f = v := funext h.edges
  have b : e ∘ (liftEdge univ f ∘ (order f).symm) = u := by
    funext j
    exact congrArg u ((order f).apply_symm_apply j)
  rw [gauss_gates]
  exact @Move.rename _ _ (edgeFintype univ f) _ _ _ e (List.Perm.of_eq (by rw [gateList_map,a,b]))

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
