import ArborescentTopology.CableSingle

/-!
# Passing between the order of the axes and the order of the overpasses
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

open Patch CircuitOrder

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {s : Fin n → Bool}
    {f : Visit n → Source} {b : Bool}

def Runs (f : Visit n → Source) (b : Bool) (π : Equiv.Perm (Visit n)) :=
  (∀ i, (f i).1 = b) ∧ Next (fun v => turnBack b (f v).2) π

theorem Runs.single (h : Runs f b π) (p : Function.Injective f) (s : Fin n → Bool) :
    Move (gauss {b} f s) (core π s) := by
  cases b
  · exact Ribbon.single h.1 p h.2 s
  exact (gauss_reverse _ p s).trans (Ribbon.single (f:=rewind ∘ f)
    (fun i => h.1 i) (rewind_inj.comp p) h.2 s)

def positiveCycle (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) :=
  ((Sampling.sides s).symm.trans π).trans (Sampling.sides s)

theorem switch_cycle (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) :
    core (positiveCycle π s) s = ofVisits π s := by
  have t : overCycle (positiveCycle π s) s = π := by
    apply Equiv.ext
    intro v
    simp [overCycle,positiveCycle]
  exact congrArg (fun τ => ofVisits τ s) t

def Spells (g : Visit n → Angle) (π : Equiv.Perm (Visit n)) (s : Fin n → Bool) :=
  Next (g ∘ (Sampling.sides s).symm) π

theorem spells {g : Visit n → Angle} (p : Next g π) (s : Fin n → Bool) :
    Spells g (positiveCycle π s) s := by
  intro i j
  simp only [Function.comp_apply,positiveCycle,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact p _ _

variable {K : Set RoundThree}

theorem projection_core (P : Projection K n) (a : Diagram.IsCircle K)
    (D : Crossings K n) (u : Angle ≃ₜ K) :
    ∃ π : Equiv.Perm (Visit n), Cyclic π ∧ Spells (D.index u) π (Sense.signAt u D) ∧
      Move (P.diagram a) (core π (Sense.signAt u D)) := by
  obtain ⟨τ,h⟩ := Bracket.ordered D u
  let c := Sense.signAt u D
  refine ⟨positiveCycle τ c,fun _ => (spells h c : Next _ _).all
    ((D.index_injective u).comp (Sampling.sides c).symm.injective),spells h c,?_⟩
  rw [switch_cycle]
  exact P.read a h

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
