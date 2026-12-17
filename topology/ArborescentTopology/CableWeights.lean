import ArborescentTopology.CableNames

/-!
# Evaluating a two-component drawing from its cyclic edge incidences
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

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem Trace.change (h : Trace f u v) (e : Equiv.Perm (ι × Bool)) :
    Trace (f ∘ e) (u ∘ e) (v ∘ e) := by
  have t := h.injective.comp e.injective
  refine ⟨t,fun b => ?_,h.names.comp e.bijective,?_⟩
  · obtain ⟨i,a⟩ := h.covers b
    exact ⟨e.symm i,by simp [a]⟩
  intro i
  rw [Follows.unique (order_spec t) ((order_spec h.injective).change e) t]
  simp [h.edges]

theorem Trace.total [Fintype α] (h : Trace f u v) (s r : ι → Bool) (p : Palette x α) :
    Model.total x α (gauss univ (f ∘ Sampling.sides r) s) =
      ∑ g : κ → α, ∏ i, factorAt x g u v s i := by
  rw [((h.change (Sampling.sides r)).move s).total p,total_network]
  exact Finset.sum_congr rfl fun _ _ => gate_costs ..

def allMarks (D : Sampling.Plan ι) : ι ≃ D.Retained univ :=
  ⟨fun i => ⟨i,trivial,trivial⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

omit [Fintype κ] in
theorem full_marks (D : Sampling.Plan ι) :
    Move D.pair.both (gauss univ (D.atMark ∘ Sampling.sides D.positive) D.signAt) := by
  let e := (allMarks D).symm
  have b : D.paired univ = (D.atMark ∘ Sampling.sides D.positive) ∘ label e := rfl
  have t : D.pair.both = gauss univ (D.paired univ) (fun a => D.signAt a.val) := by
    unfold Sampling.Plan.pair Sampling.Plan.networkAt
    dsimp only
    congr 1
    exact Subsingleton.elim _ _
  rw [t]
  refine gauss_move (e:=e) (c:=fun a => D.signAt a.val) (r:=D.signAt) univ ?_ (D.paired_inj _) (D.inj.comp (Sampling.sides D.positive).injective)
    (fun _ => rfl)
  rw [b]
  exact ⟨fun _ => rfl,fun _ _ _ _ _ => Iff.rfl⟩

theorem Trace.drawing [Fintype α] (D : Sampling.Plan ι) (h : Trace f u v)
    (k : ι → Bool) (e : D.atMark = f ∘ Sampling.sides k) (p : Palette x α) :
    Model.total x α D.pair.both =
      ∑ g : κ → α, ∏ i, factorAt x g u v D.signAt i := by
  have b : D.atMark ∘ Sampling.sides D.positive =
      f ∘ Sampling.sides (fun i => !(k i ^^ D.positive i)) := by
    rw [e]
    funext i
    simp only [Function.comp_apply,Sampling.sides,Equiv.coe_fn_mk]
    cases k i.1 <;> cases D.positive i.1 <;> simp
  rw [(full_marks D).total p,b,h.total _ _ p]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
